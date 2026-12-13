-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Set.Card
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.GroupTheory.Torsion
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.NumberTheory.Height.Basic
public import Mathlib.NumberTheory.Height.MvPolynomial
public import Mathlib.NumberTheory.Height.Northcott
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Core Definitions: Morton–Silverman on the Projective Plane and Uniform Dynamical Lang

Shared mathematical definitions for the formalization of:
  "The Morton--Silverman (1994) Conjecture Holds on the Projective Plane;
   Zariski-Dense Orbits Obey Dynamical Lang".

All concrete height, projective-space, polynomial, linear-algebraic, and elliptic-curve
objects are built directly over Mathlib's `NumberTheory.Height`, `Projectivization`,
`MvPolynomial`, `Matrix`, and `WeierstrassCurve` libraries. External analytic and
birational-geometry inputs (Ding-properness, bounded-degree Vojta, Hironaka resolution,
GIT moduli, curve normalization) are isolated in transparent interface structures.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace MortonSilvermanPlane

/-! ### 1. Projective Space, Absolute Logarithmic Weil Height, and Homogeneous Endomorphisms -/

/-- Projective `N`-space over a field `K`, realized via Mathlib's `Projectivization`. -/
abbrev ProjSpace (K : Type*) [Field K] (N : ℕ) :=
  Projectivization K (Fin (N + 1) → K)

/-- Absolute logarithmic Weil height of a finite tuple `x : ι → K`, normalized by
`Height.totalWeight K` (which equals `[K : ℚ]` for every `NumberField K`). -/
noncomputable def absLogHeightTuple {K : Type*} [Field K] [Height.AdmissibleAbsValues K]
    {ι : Type*} [Finite ι] (x : ι → K) : ℝ :=
  Height.logHeight x / (Height.totalWeight K : ℝ)

/-- Absolute logarithmic Weil height of a single scalar `x : K`. -/
noncomputable def absLogHeight₁ {K : Type*} [Field K] [Height.AdmissibleAbsValues K]
    (x : K) : ℝ :=
  Height.logHeight₁ x / (Height.totalWeight K : ℝ)

/-- Absolute logarithmic Weil height on projective space `ProjSpace K N`. -/
noncomputable def absLogHeight {K : Type*} [Field K] [Height.AdmissibleAbsValues K]
    {N : ℕ} (P : ProjSpace K N) : ℝ :=
  Projectivization.logHeight P / (Height.totalWeight K : ℝ)

/-- An `(N + 1)`-tuple of polynomials in `N + 1` variables over `R`. -/
abbrev HomogMap (R : Type*) [CommRing R] (N : ℕ) :=
  Fin (N + 1) → MvPolynomial (Fin (N + 1)) R

/-- Every component of `F` is homogeneous of degree `d`. -/
def HomogMap.IsHomogeneousOfDeg {R : Type*} [CommRing R] {N : ℕ}
    (F : HomogMap R N) (d : ℕ) : Prop :=
  ∀ i : Fin (N + 1), (F i).IsHomogeneous d

/-- Vector evaluation of a tuple of polynomials. -/
def HomogMap.evalVec {R : Type*} [CommRing R] {N : ℕ}
    (F : HomogMap R N) (v : Fin (N + 1) → R) : Fin (N + 1) → R :=
  fun i => MvPolynomial.eval v (F i)

/-- A homogeneous tuple has no common nontrivial zero over `K`. -/
def HomogMap.NoCommonZero {K : Type*} [Field K] {N : ℕ} (F : HomogMap K N) : Prop :=
  ∀ v : Fin (N + 1) → K, v ≠ 0 → F.evalVec v ≠ 0

/-- Helper: evaluating a homogeneous polynomial of degree `d` at `t • v` scales by `t ^ d`. -/
lemma eval_smul_of_isHomogeneous {R : Type*} [CommRing R] {σ : Type*}
    {p : MvPolynomial σ R} {d : ℕ} (hp : p.IsHomogeneous d) (t : R) (v : σ → R) :
    MvPolynomial.eval (t • v) p = t ^ d * MvPolynomial.eval v p := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  have hdeg : ∑ i ∈ μ.support, μ i = d := by
    have h1 := hp (MvPolynomial.mem_support_iff.mp hμ)
    simpa [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, mul_one] using h1
  calc
    p.coeff μ * ∏ i ∈ μ.support, (t • v) i ^ μ i
        = p.coeff μ * ∏ i ∈ μ.support, (t ^ μ i * v i ^ μ i) := by
            congr 1
            refine Finset.prod_congr rfl fun i _ => ?_
            simp [Pi.smul_apply, smul_eq_mul, mul_pow]
    _ = p.coeff μ * ((∏ i ∈ μ.support, t ^ μ i) * (∏ i ∈ μ.support, v i ^ μ i)) := by
            rw [Finset.prod_mul_distrib]
    _ = (∏ i ∈ μ.support, t ^ μ i) * (p.coeff μ * ∏ i ∈ μ.support, v i ^ μ i) := by ring
    _ = t ^ d * (p.coeff μ * ∏ i ∈ μ.support, v i ^ μ i) := by
            rw [Finset.prod_pow_eq_pow_sum, hdeg]

/-- Zero locus `{P ∈ ℙ^N(K) : R(P) = 0}` of a homogeneous polynomial `R`. -/
def homogZeroLocus {K : Type*} [Field K] {N B : ℕ}
    (R : MvPolynomial (Fin (N + 1)) K) (hR : R.IsHomogeneous B) : Set (ProjSpace K N) :=
  {P | Projectivization.lift (fun v => MvPolynomial.eval v.1 R = 0)
    (by
      intro a b t ht
      have ht0 : t ≠ 0 := by intro h0; apply a.2; simpa [h0] using ht
      rw [ht, eval_smul_of_isHomogeneous hR t b.1]
      exact propext (mul_eq_zero_iff_left (pow_ne_zero B ht0))) P}

/-- A concrete degree-`d` homogeneous endomorphism of `ℙ^N` over a field `K`. -/
structure ProjectiveEndo (K : Type*) [Field K] (N d : ℕ) where
  forms : HomogMap K N
  homog : forms.IsHomogeneousOfDeg d
  noCommonZero : forms.NoCommonZero

/-- Induced map `ProjSpace K N → ProjSpace K N` of a `ProjectiveEndo`. -/
noncomputable def ProjectiveEndo.toFun {K : Type*} [Field K] {N d : ℕ}
    (f : ProjectiveEndo K N d) : ProjSpace K N → ProjSpace K N :=
  Projectivization.lift
    (fun v => Projectivization.mk K (f.forms.evalVec v.1) (f.noCommonZero v.1 v.2))
    (by
      intro a b t ht
      have ht0 : t ≠ 0 := by
        intro h0
        apply a.2
        simpa [h0] using ht
      have hvec : f.forms.evalVec a.1 = (t ^ d) • f.forms.evalVec b.1 := by
        funext i
        change MvPolynomial.eval a.1 (f.forms i) = t ^ d * MvPolynomial.eval b.1 (f.forms i)
        rw [ht]
        exact eval_smul_of_isHomogeneous (f.homog i) t b.1
      exact (Projectivization.mk_eq_mk_iff K _ _ _ _).2
        ⟨Units.mk0 (t ^ d) (pow_ne_zero d ht0), hvec.symm⟩)

@[simp]
lemma ProjectiveEndo.toFun_mk {K : Type*} [Field K] {N d : ℕ}
    (f : ProjectiveEndo K N d) {v : Fin (N + 1) → K} (hv : v ≠ 0) :
    f.toFun (Projectivization.mk K v hv) =
      Projectivization.mk K (f.forms.evalVec v) (f.noCommonZero v hv) :=
  rfl

/-- Forward orbit `𝒪_f(x) = {f^[m](x) : m ≥ 0}`. -/
def forwardOrbit {α : Type*} (f : α → α) (x : α) : Set α :=
  Set.range (fun m : ℕ => f^[m] x)

/-- Preperiodicity: finiteness of the forward orbit. -/
def IsPreperiodic {α : Type*} (f : α → α) (x : α) : Prop :=
  (forwardOrbit f x).Finite

/-- The set `PrePer(f)` of preperiodic points. -/
def PrePer {α : Type*} (f : α → α) : Set α :=
  {x | IsPreperiodic f x}

/-- Call–Silverman canonical height `ĥ_f(x) = lim_{m → ∞} d^{-m} h(f^[m](x))`. -/
noncomputable def canonicalHeight {α : Type*} (f : α → α) (h : α → ℝ) (d : ℕ) (x : α) : ℝ :=
  Filter.limUnder Filter.atTop (fun m : ℕ => h (f^[m] x) / (d : ℝ) ^ m)

/-- Linear action of `g : GL (Fin (N + 1)) K` on `ProjSpace K N`. -/
noncomputable def pglApply {K : Type*} [Field K] {N : ℕ}
    (g : GL (Fin (N + 1)) K) : ProjSpace K N → ProjSpace K N :=
  Projectivization.lift
    (fun v => Projectivization.mk K (g.1 *ᵥ v.1) (by
      intro h0
      apply v.2
      have h1 : g.2 *ᵥ (g.1 *ᵥ v.1) = 0 := by rw [h0, Matrix.mulVec_zero]
      rwa [Matrix.mulVec_mulVec, g.inv_val, Matrix.one_mulVec] at h1))
    (by
      intro a b t ht
      have ht0 : t ≠ 0 := by
        intro h0
        apply a.2
        simpa [h0] using ht
      have hvec : g.1 *ᵥ a.1 = t • (g.1 *ᵥ b.1) := by
        rw [ht, Matrix.mulVec_smul]
      exact (Projectivization.mk_eq_mk_iff K _ _ _ _).2
        ⟨Units.mk0 t ht0, hvec.symm⟩)

/-! ### 2. Combinatorial Parameters, Monomial Indexing, and Coefficient Height (§2 & §5) -/

/-- Dimension `h_d = C(N + d, N)` of homogeneous degree-`d` forms in `N + 1` variables. -/
def homogDim (N d : ℕ) : ℕ :=
  (N + d).choose N

/-- Coefficient-space dimension `q = (N + 1) * h_d`. -/
def coeffSpaceDim (N d : ℕ) : ℕ :=
  (N + 1) * homogDim N d

/-- Total degree `R_{n,d} = (N + 1) * d^N` of the Macaulay resultant. -/
def resultantDeg (N d : ℕ) : ℕ :=
  (N + 1) * d ^ N

/-- Balanced multidegree `r(n) = n + (n - 2) * C(n + 1, 2)` of the `SL_n`-invariant tuple `I`. -/
def balancedDeg (n : ℕ) : ℕ :=
  n + (n - 2) * (n + 1).choose 2

/-- Interpolation height ratio `η = n / (2 (q - 1) (d + 1))`. -/
def interpEta (N d : ℕ) : ℚ :=
  ((N + 1 : ℕ) : ℚ) / (2 * ((coeffSpaceDim N d - 1 : ℕ) : ℚ) * ((d + 1 : ℕ) : ℚ))

/-- Explicit interpolation threshold `M_interp = 2 + 2 ⌈log((q - 1)!)⌉`. -/
noncomputable def interpM (N d : ℕ) : ℕ :=
  2 + 2 * Nat.ceil (Real.log ((coeffSpaceDim N d - 1).factorial : ℝ))

/-- Explicit density threshold `b'(b)` of Section 5.2. -/
def interpBPrime (N d b : ℕ) : ℕ :=
  max (b + (N + 1) * (N + 2)) ((d + 1) * (b + (N + 2).choose 2) + 2 * d)

/-- Finite type of exponent tuples of total degree `d` in `n` variables. -/
abbrev HomogExp (n d : ℕ) :=
  {α : Fin n → Fin (d + 1) // ∑ i : Fin n, (α i).1 = d}

/-- Convert a `HomogExp n d` to a `Finsupp` exponent for `MvPolynomial (Fin n) R`. -/
noncomputable def HomogExp.toFinsupp {n d : ℕ} (α : HomogExp n d) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (α.1 i).1)

/-- Coefficient vector of a degree-`d` homogeneous tuple `F : HomogMap R N`. -/
noncomputable def HomogMap.coeffVec {R : Type*} [CommRing R] {N : ℕ} (d : ℕ) (F : HomogMap R N) :
    Fin (N + 1) × HomogExp (N + 1) d → R :=
  fun p => (F p.1).coeff p.2.toFinsupp

/-- Projective coefficient height `h_coeff(F)` of a degree-`d` homogeneous tuple. -/
noncomputable def coeffHeight {K : Type*} [Field K] [Height.AdmissibleAbsValues K]
    {N : ℕ} (d : ℕ) (F : HomogMap K N) : ℝ :=
  absLogHeightTuple (F.coeffVec d)

/-- Evaluation of a linear change of variables `M : Matrix (Fin n) (Fin n) R` on a polynomial. -/
noncomputable def polyLinearSubst {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (p : MvPolynomial (Fin n) R) : MvPolynomial (Fin n) R :=
  MvPolynomial.aeval (fun i : Fin n => ∑ j : Fin n, MvPolynomial.C (M i j) * MvPolynomial.X j) p

/-- Conjugation of a homogeneous polynomial map `F` by `g : GL (Fin (N + 1)) K`:
`g ∘ F ∘ g⁻¹` on column vectors. -/
noncomputable def HomogMap.conj {K : Type*} [Field K] {N : ℕ}
    (g : GL (Fin (N + 1)) K) (F : HomogMap K N) : HomogMap K N :=
  fun i => ∑ j : Fin (N + 1), MvPolynomial.C (g.1 i j) * polyLinearSubst g.2 (F j)

/-- Minimal `K`-conjugate coefficient height `M(f, K) = 1 + inf_{g ∈ GL_n(K)} h_coeff(g f g⁻¹)`. -/
noncomputable def minimalModelHeight {K : Type*} [Field K] [Height.AdmissibleAbsValues K]
    {N d : ℕ} (f : ProjectiveEndo K N d) : ℝ :=
  1 + sInf {r : ℝ | ∃ g : GL (Fin (N + 1)) K, r = coeffHeight d (f.forms.conj g)}

/-! ### 3. Balanced `SL_n`-Invariant Projective Frame Coordinates (§5, Lemma 5.1) -/

/-- Column determinant `det(v_0, ..., v_{n-1})` of `n` vectors in `R^n`. -/
def colDet {R : Type*} [CommRing R] {n : ℕ} (V : Fin n → Fin n → R) : R :=
  Matrix.det (Matrix.of (fun r c => V c r))

/-- Replacement bracket `[i : y] = det(v_0, ..., y, ..., v_{n-1})`. -/
def bracketReplace {R : Type*} [CommRing R] {n : ℕ}
    (V : Fin n → Fin n → R) (i : Fin n) (y : Fin n → R) : R :=
  colDet (Function.update V i y)

/-- Projective frame coordinate `C_i(V, w, x) = [i : x] * ∏_{j ≠ i} [j : w]`. -/
def frameCoord {R : Type*} [CommRing R] {n : ℕ}
    (V : Fin n → Fin n → R) (w x : Fin n → R) (i : Fin n) : R :=
  bracketReplace V i x * ∏ j ∈ Finset.univ.erase i, bracketReplace V j w

/-- All 2-element subsets of `Fin (n + 1)` (`card = C(n + 1, 2)`). -/
def pairs2 (n : ℕ) : Finset (Finset (Fin (n + 1))) :=
  (Finset.univ : Finset (Fin (n + 1))).powersetCard 2

/-- For `n ≥ 2` and a 2-element subset `p ⊂ Fin (n + 1)`, the `n × n` balancing determinant
`D_p(V, w, x)` formed by the `n - 1` vectors of `(V, w)` outside `p` (in increasing order)
followed by `x` in the last column. -/
def balDet {R : Type*} [CommRing R] {n : ℕ}
    (V : Fin n → Fin n → R) (w x : Fin n → R) (p : Finset (Fin (n + 1))) : R :=
  if h : p.card = 2 ∧ 1 ≤ n then
    let s : Finset (Fin (n + 1)) := Finset.univ \ p
    have hs : s.card = n - 1 := by
      have hsub : p ⊆ Finset.univ := Finset.subset_univ p
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_fin, h.1]
      omega
    let emb : Fin (n - 1) ↪o Fin (n + 1) := s.orderEmbOfFin hs
    let u : Fin (n + 1) → Fin n → R := Fin.snoc V w
    colDet (fun c : Fin n =>
      if hc : c.1 < n - 1 then u (emb ⟨c.1, hc⟩) else x)
  else 1

/-- Balancing scalar factor `E_bal(V, w, x) = (∏_{p ∈ P_2} D_p(V, w, x))^(n - 2)`. -/
def Ebal {R : Type*} [CommRing R] {n : ℕ}
    (V : Fin n → Fin n → R) (w x : Fin n → R) : R :=
  (∏ p ∈ pairs2 n, balDet V w x p) ^ (n - 2)

/-- Balanced `SL_n`-invariant `n`-tuple `I(V, w, x) = (C_1^n E_bal, ..., C_n^n E_bal)`. -/
def balancedTuple {R : Type*} [CommRing R] {n : ℕ}
    (V : Fin n → Fin n → R) (w x : Fin n → R) : Fin n → R :=
  fun i => (frameCoord V w x i) ^ n * Ebal V w x

/-- Valid projective frame `(v_0, ..., v_{n-1}, w)` in `K^n`: general linear position. -/
def IsValidProjectiveFrame {K : Type*} [Field K] {n : ℕ}
    (V : Fin n → Fin n → K) (w : Fin n → K) : Prop :=
  colDet V ≠ 0 ∧ ∀ j : Fin n, bracketReplace V j w ≠ 0

/-- Explicit matrix `γ ∈ Mat_n(K)` sending a valid projective frame `(V, w)` to the standard
frame (`v_i ↦ [e_i]`, `w ↦ [1 : ... : 1]`), constructed via Cramer's rule. -/
noncomputable def frameMatrix {K : Type*} [Field K] {n : ℕ}
    (V : Fin n → Fin n → K) (w : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  let M : Matrix (Fin n) (Fin n) K := Matrix.of (fun r c => V c r)
  Matrix.diagonal (fun i => colDet V / bracketReplace V i w) * M⁻¹

/-! ### 4. Density, Multihomogeneous Polynomials, and Linear Interpolation (§5.2 & §6) -/

/-- `T ⊆ K^{N+1}` is `b`-dense over an extension `L/K` if no nonzero homogeneous polynomial
over `L` of degree `≤ b` vanishes identically on `T`. -/
def IsBDenseOver (K L : Type*) [Field K] [Field L] [Algebra K L] {N : ℕ}
    (b : ℕ) (T : Set (Fin (N + 1) → K)) : Prop :=
  ∀ P : MvPolynomial (Fin (N + 1)) L,
    P ≠ 0 → (∃ d ≤ b, P.IsHomogeneous d) →
      ∃ v ∈ T, MvPolynomial.eval (fun i => algebraMap K L (v i)) P ≠ 0

/-- A polynomial in `k` vector blocks of `n` variables is multihomogeneous with partial
degrees bounded by `b`. -/
def HasPartialHomogDegLe {R : Type*} [CommRing R] {k n : ℕ}
    (P : MvPolynomial (Fin k × Fin n) R) (b : ℕ) : Prop :=
  ∃ degs : Fin k → ℕ, (∀ j, degs j ≤ b) ∧
    ∀ μ ∈ P.support, ∀ j : Fin k, ∑ r : Fin n, μ (j, r) = degs j

/-- Evaluate a `k`-block polynomial on `k` vectors in `K^n` via `algebraMap K L`. -/
noncomputable def evalBlocks {K L : Type*} [CommRing K] [CommRing L] [Algebra K L] {k n : ℕ}
    (P : MvPolynomial (Fin k × Fin n) L) (xs : Fin k → Fin n → K) : L :=
  MvPolynomial.eval (fun p : Fin k × Fin n => algebraMap K L (xs p.1 p.2)) P

/-- Flatten `m` blocks of `s` items into a single `Fin (m * s)`-indexed family. -/
def blockFlatten {α : Type*} {m s : ℕ} (xs : Fin m → Fin s → α) : Fin (m * s) → α :=
  fun idx =>
    xs ⟨idx.1 / s, by
          rcases Nat.eq_zero_or_pos s with rfl | hs
          · exact absurd idx.2 (by simp)
          · exact Nat.div_lt_of_lt_mul (by have := idx.2; nlinarith)⟩
       ⟨idx.1 % s, by
          rcases Nat.eq_zero_or_pos s with rfl | hs
          · exact absurd idx.2 (by simp)
          · exact Nat.mod_lt _ hs⟩

/-- Apply `balancedTuple` to a packed `(N + 3)`-tuple of vectors in `R^{N + 1}`:
first `N + 1` form `V`, index `N + 1` is `w`, index `N + 2` is `x`. -/
def tupleToBalanced {R : Type*} [CommRing R] {N : ℕ}
    (x : Fin (N + 3) → Fin (N + 1) → R) : Fin (N + 1) → R :=
  balancedTuple (fun i : Fin (N + 1) => x ⟨i.1, by omega⟩)
    (x ⟨N + 1, by omega⟩) (x ⟨N + 2, by omega⟩)

/-- Homogeneous `K`-linear interpolation equations `y_i H_j(u) - y_j H_i(u) = 0`. -/
def SolvesInterpSystem {K : Type*} [Field K] {N d : ℕ}
    (T' : Set (Fin (N + 1) → K))
    (u y : (Fin (N + 1) → K) → (Fin (N + 1) → K))
    (H : HomogMap K N) : Prop :=
  H.IsHomogeneousOfDeg d ∧
  ∀ P ∈ T', ∀ i j : Fin (N + 1),
    y P i * MvPolynomial.eval (u P) (H j) - y P j * MvPolynomial.eval (u P) (H i) = 0

/-- Signed `(q - 1) × (q - 1)` maximal minor vector (generalized cross product) of a
`(q - 1) × q` matrix `A`. -/
def maximalMinors {R : Type*} [CommRing R] {q : ℕ}
    (A : Matrix (Fin (q - 1)) (Fin q) R) : Fin q → R :=
  if hq : 1 ≤ q then
    fun ℓ =>
      (-1 : R) ^ ℓ.1 *
        Matrix.det (Matrix.of fun (r : Fin (q - 1)) (c : Fin (q - 1)) =>
          A r (Fin.succAbove (ℓ.cast (by omega)) c |>.cast (by omega)))
  else 0

/-! ### 5. Analytic Cancellation, Vertical Log-Discrepancy, and Stratum Vojta Interfaces (§3–§6) -/

/-- Pure algebraic divisor-effectiveness inequality (4.1) and resulting height-presentation
identity (4.2) in Proposition 4.1. -/
structure LogDiscHeightSystem (N d m s k : ℕ) where
  r : ℕ
  eps : ℚ
  lam : ℚ
  a : ℚ
  ha : a = (N + 1 : ℚ) + eps * r
  hKY_Delta : ℝ
  hKS : ℝ
  hI : Fin m → ℝ
  hFk : Fin (s * m) → ℝ
  hT : Fin (s * m) → ℝ
  hF : ℝ
  C0 : ℝ
  hEffective :
    (hKY_Delta - hKS + ((N + 1 : ℚ) : ℝ) * ∑ i : Fin (s * m), hT i)
      + (eps : ℝ) * ∑ j : Fin m, ((r : ℝ) * ∑ t : Fin s, hT ⟨j.1 * s + t.1, by
          have := j.2; have := t.2; nlinarith⟩ - hI j)
      - (a : ℝ) * ((d : ℝ) ^ k)⁻¹ * ∑ i : Fin (s * m), ((d : ℝ) ^ k * hT i - hFk i)
      + (lam : ℝ) * hF
      ≥ -C0

/-- Certificate parameters `(m, k, ε, λ)` satisfying the two explicit rational certificate
inequalities (4.4) of Theorem 4.3. -/
structure CertificateFeasibility (N d : ℕ) (C_S C_F C_2 η : ℚ) where
  m : ℕ
  k : ℕ
  eps : ℚ
  lam : ℚ
  hm : 1 ≤ m
  hk : 1 ≤ k
  heps : 0 < eps
  hlam : 0 < lam
  hIneq1 : C_S < eps * m * η / 4
  hIneq2 :
    C_F * lam + ((N + 1 : ℚ) + eps * balancedDeg (N + 1)) * C_2 * (N + 3) * m * ((d : ℚ) ^ k)⁻¹
      < eps * m * η / 4

/-- Explicit single-stratum Vojta + Northcott interface (packaging the paper's per-stratum
consequences of Theorems 4.2, 4.3, and Appendix Lemma A.2 derived from `[DR17]` and
`[OAI-V, Thm. A]` on a fixed working stratum). -/
structure StratumVojtaData (K : Type*) [Field K] [Height.AdmissibleAbsValues K]
    (N d : ℕ) (f : ProjectiveEndo K N d) where
  M : ℝ
  hM_le : ∀ g : GL (Fin (N + 1)) K, M - 1 ≤ coeffHeight d (f.forms.conj g)
  hM_pos : 1 ≤ M
  m : ℕ
  k : ℕ
  hm : 1 ≤ m
  hk : 1 ≤ k
  eps : ℚ
  lam : ℚ
  heps : 0 < eps
  hlam : 0 < lam
  C_S : ℚ
  C_F : ℚ
  C_2 : ℚ
  C_add : ℚ
  hCadd : 0 ≤ C_add
  c_B : ℚ
  hcB_pos : 0 < c_B
  hdcB_le : (d : ℚ) * c_B ≤ 1
  hcB_budget :
    ((N + 1 : ℚ) + eps * balancedDeg (N + 1)) * (N + 3) * d * c_B < eps * interpEta N d / 4
  hParam1 : C_S < eps * m * interpEta N d / 4
  hParam2 :
    C_F * lam +
      ((N + 1 : ℚ) + eps * balancedDeg (N + 1)) * C_2 * (N + 3) * m * ((d : ℚ) ^ k)⁻¹
      < eps * m * interpEta N d / 4
  b_B : ℕ
  hbB : 1 ≤ b_B
  B_north : ℕ
  hBnorth : 1 ≤ B_north
  E_F : MvPolynomial (Fin (m * (N + 3)) × Fin (N + 1)) K
  hEF_ne : E_F ≠ 0
  hEF_deg : HasPartialHomogDegLe E_F b_B
  hVojta :
    ∀ (xs : Fin m → Fin (N + 3) → (Fin (N + 1) → K))
      (hxs : ∀ j t, xs j t ≠ 0),
      (∀ j t, canonicalHeight f.toFun absLogHeight d
          (Projectivization.mk K (xs j t) (hxs j t)) ≤ (d : ℝ) * (c_B : ℝ) * M) →
      evalBlocks E_F (blockFlatten xs) ≠ 0 →
      (eps : ℝ) * ∑ j : Fin m, absLogHeightTuple (tupleToBalanced (xs j))
        ≤ (C_S : ℝ) * M
          + (((N + 1 : ℚ) + eps * balancedDeg (N + 1) : ℚ) : ℝ) *
              ∑ j : Fin m, ∑ t : Fin (N + 3),
                canonicalHeight f.toFun absLogHeight d
                  (Projectivization.mk K (xs j t) (hxs j t))
          + ((C_F * lam +
              ((N + 1 : ℚ) + eps * balancedDeg (N + 1)) * C_2 * (N + 3) * m * ((d : ℚ) ^ k)⁻¹ : ℚ) : ℝ) * M
          + (C_add : ℝ)
  hNorthcott :
    M ≤ max (interpM N d : ℝ) (4 * (C_add : ℝ) / ((eps : ℝ) * m * (interpEta N d : ℝ))) →
      {P : ProjSpace K N | canonicalHeight f.toFun absLogHeight d P ≤ (c_B : ℝ) * M}.Finite ∧
      Set.ncard {P : ProjSpace K N | canonicalHeight f.toFun absLogHeight d P ≤ (c_B : ℝ) * M}
        ≤ B_north

/-! ### 6. Stabilization, Bézout Potential, Elliptic Lattès Map, and Sharpness Family (§7) -/

/-- Descending orbit-intersection chain `W_l = ⋂_{i=0}^l f^{-i}(Z)`. -/
def orbitIntersect {α : Type*} (f : α → α) (Z : Set α) (l : ℕ) : Set α :=
  {x | ∀ i ≤ l, f^[i] x ∈ Z}

/-- Bézout weighted degree-dimension potential `Φ(L, C) = ∑_{(dim, deg) ∈ C} deg * L^dim`. -/
def bezoutPotential (L : ℕ) (comps : List (ℕ × ℕ)) : ℕ :=
  (comps.map (fun c => c.2 * L ^ c.1)).sum

/-- One step of proper/improper hypersurface intersection on a component list in `ℙ^N`
(Section 7.1): each occurrence `c = (dim, deg)` in `before` produces its own list `ch` of
child components such that either `ch = [c]` (contained in the hypersurface), or
`ch = []` (empty intersection, e.g. a `0`-dimensional component missing the hypersurface),
or `1 ≤ c.1` and every `c' ∈ ch` has `c'.1 = c.1 - 1` with `∑ deg(c') ≤ c.2 * L`. -/
def IsBezoutStep (L : ℕ) (before after : List (ℕ × ℕ)) : Prop :=
  ∃ childLists : List (List (ℕ × ℕ)),
    after = childLists.flatten ∧
    List.Forall₂ (fun c ch =>
      ch = [c] ∨
      ch = [] ∨
      (1 ≤ c.1 ∧
        (∀ c' ∈ ch, c'.1 = c.1 - 1) ∧
        (ch.map Prod.snd).sum ≤ c.2 * L)) before childLists

/-- Degree-4 Lattès homogeneous binary forms `(F₀, F₁)` attached to a Weierstrass curve `W`:
`F₀(X, Z) = X⁴ - b₄ X² Z² - 2 b₆ X Z³ - b₈ Z⁴`,
`F₁(X, Z) = 4 X³ Z + b₂ X² Z² + 2 b₄ X Z³ + b₆ Z⁴`. -/
noncomputable def lattesForms {R : Type*} [CommRing R] (W : WeierstrassCurve R) : HomogMap R 1 :=
  ![MvPolynomial.X 0 ^ 4
      - MvPolynomial.C W.b₄ * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2
      - MvPolynomial.C (2 * W.b₆) * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 3
      - MvPolynomial.C W.b₈ * MvPolynomial.X 1 ^ 4,
    MvPolynomial.C 4 * MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1
      + MvPolynomial.C W.b₂ * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2
      + MvPolynomial.C (2 * W.b₄) * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 3
      + MvPolynomial.C W.b₆ * MvPolynomial.X 1 ^ 4]

/-- Canonical 2-to-1 Weierstrass `x`-coordinate quotient `ϖ : E(K) → ℙ¹(K)`. -/
noncomputable def weierstrassXQuot {K : Type*} [Field K] (W : WeierstrassCurve.Affine K)
    (P : W.Point) : ProjSpace K 1 :=
  Projectivization.mk K P.xRep P.xRep_ne_zero

/-- Explicit preperiodic bound formula `B_pre(N, d, D)` of Theorem 1.3 (§7.2). -/
def B_pre (N d D bStar : ℕ) (B1 : ℕ → ℕ → ℕ) : ℕ :=
  bStar * d ^ (N * bStar) *
    (bStar ^ 2 + max 1 (max ((Finset.Icc 1 bStar).sup (fun ℓ => B1 (d ^ ℓ) D)) (2 * B1 4 D)))

/-- Explicit projective-plane Morton–Silverman bound `B_plane(d, D) := B_pre(2, d, D)`
of Theorem 1.4. -/
def B_plane (d D bStar : ℕ) (B1 : ℕ → ℕ → ℕ) : ℕ :=
  B_pre 2 d D bStar B1

/-- Sharpness family of Remark 7.1: `f_A([X : Y : Z]) = [X^d : A Y (Y - Z)^{d-1} : Z^d]`
over `ℚ`. -/
noncomputable def sharpFamilyForms (d : ℕ) (A : ℚ) : HomogMap ℚ 2 :=
  ![MvPolynomial.X 0 ^ d,
    MvPolynomial.C A * MvPolynomial.X 1 * (MvPolynomial.X 1 - MvPolynomial.X 2) ^ (d - 1),
    MvPolynomial.X 2 ^ d]

/-- The rational point `P_x = [x : 1 : 1] ∈ ℙ²(ℚ)` on the strictly preperiodic line `{Y = Z}`. -/
noncomputable def sharpPoint (x : ℕ) : ProjSpace ℚ 2 :=
  Projectivization.mk ℚ ![(x : ℚ), 1, 1] (by
    intro h
    have h1 := congrFun h 1
    simp at h1)

/-- The point `[x : 0 : 1] ∈ ℙ²(ℚ)` on the invariant line `{Y = 0}`. -/
noncomputable def invLinePoint (x : ℕ) : ProjSpace ℚ 2 :=
  Projectivization.mk ℚ ![(x : ℚ), 0, 1] (by
    intro h
    have h2 := congrFun h 2
    simp at h2)

/-- The fixed point `[0 : 0 : 1] ∈ ℙ²(ℚ)` of `f_A`. -/
noncomputable def originProj : ProjSpace ℚ 2 :=
  Projectivization.mk ℚ ![0, 0, 1] (by
    intro h
    have h2 := congrFun h 2
    simp at h2)

/-- Affine chart `{Z = 1}` representation of `f_A` on `ℝ²`:
`(u, v) ↦ (u^d, A * v * (v - 1)^(d - 1))`. -/
def sharpAffineMap (d : ℕ) (A : ℝ) (p : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![p 0 ^ d, A * p 1 * (p 1 - 1) ^ (d - 1)]

/-- Affine Jacobian matrix of `f_A` in the chart `{Z = 1}` at `(0, 0)`:
`diag(0, (-1)^(d - 1) * A)` for `d ≥ 2`. -/
def sharpOriginJacobian (d : ℕ) (A : ℚ) : Matrix (Fin 2) (Fin 2) ℚ :=
  !![0, 0; 0, (-1 : ℚ) ^ (d - 1) * A]

/-- Geometric irreducible-component decomposition of a proper `f`-forward-invariant
subscheme `W ⊂neq ℙ^N` with total degree sum `≤ b_*` (Section 7.2, Proof of Theorems 1.3–1.4).
Allows empty `W` (`t = 0`). Packages the paper's geometric component decomposition, Bézout
fiber finiteness/count (`≤ d^(N b_*)`), `dim 0` count (`≤ 1`), and `dim 1` cyclic curve point
count (`hDim1_periodic_card`), leaving functional-graph cycle peeling, `B_pre` assembly, and
`N = 2` elimination of `ℰ` proved in Lean. -/
structure ComponentDecompositionData {α : Type*} (f : α → α) (N d D bStar : ℕ)
    (B1 : ℕ → ℕ → ℕ) where
  t : ℕ
  ht_le : t ≤ bStar
  comp : Fin t → Set α
  dim : Fin t → ℕ
  hdim_lt : ∀ a, dim a < N
  step : Fin t → Fin t
  hstep_maps : ∀ a x, x ∈ comp a → f x ∈ comp (step a)
  hstep_dim : ∀ a, dim a ≤ dim (step a)
  hPrePer_subset : PrePer f ⊆ ⋃ a : Fin t, comp a
  hFiber_card : ∀ q : α, ((f^[bStar]) ⁻¹' {q}).Finite ∧
    Set.ncard ((f^[bStar]) ⁻¹' {q}) ≤ d ^ (N * bStar)
  hDim0_card : ∀ a, dim a = 0 → (comp a).Finite ∧ Set.ncard (PrePer f ∩ comp a) ≤ 1
  hDim1_periodic_card :
    ∀ a ℓ, dim a = 1 → 1 ≤ ℓ → ℓ ≤ bStar → step^[ℓ] a = a →
      (PrePer f ∩ comp a).Finite ∧
      Set.ncard (PrePer f ∩ comp a) ≤ bStar ^ 2 + max (B1 (d ^ ℓ) D) (2 * B1 4 D)

end MortonSilvermanPlane
