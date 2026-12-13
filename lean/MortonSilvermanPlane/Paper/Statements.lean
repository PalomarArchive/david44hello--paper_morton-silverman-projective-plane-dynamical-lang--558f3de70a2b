-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MortonSilvermanPlane.Defs.Basic
import MortonSilvermanPlane.Proofs.CanonicalHeight
import MortonSilvermanPlane.Proofs.BalancedFrames
import MortonSilvermanPlane.Proofs.LinearInterpolation
import MortonSilvermanPlane.Proofs.AnalyticCertificate
import MortonSilvermanPlane.Proofs.SubfieldDiscriminant
import MortonSilvermanPlane.Proofs.Stabilization
import MortonSilvermanPlane.Proofs.LattesPlane
import MortonSilvermanPlane.Proofs.SharpnessFamily

/-!
# Formalized Statements: Morton–Silverman on the Projective Plane and Uniform Dynamical Lang

Target theorem statements for:
  "The Morton--Silverman (1994) Conjecture Holds on the Projective Plane;
   Zariski-Dense Orbits Obey Dynamical Lang".

All 26 mapped declarations are listed here with exact frozen signatures matching the section
and theorem numbering of the manuscript. Unconditional theorems take
no external-input bundles; conditional deductions explicitly isolate the per-stratum and
geometric-component assumptions outside Mathlib.
-/

@[expose] public section

open scoped BigOperators Matrix
open MortonSilvermanPlane

namespace MortonSilvermanPlane.Statements

/-! ### Section 1.1 & Section 2 — Call–Silverman Canonical Height and Arithmetic Normalizations -/

/-- **Call–Silverman Canonical Height Engine (§1.1, §2, Lemma 2.3, §6).**
For any dynamical system `f : α → α` with height `h : α → ℝ` and degree `d ≥ 2` satisfying
`|h (f x) - d * h x| ≤ C` (`C ≥ 0`):
(1) `d^{-m} h(f^[m] x)` converges to `canonicalHeight f h d x`;
(2) `|canonicalHeight f h d x - h x| ≤ C / (d - 1)`;
(3) functional equation `ĥ(f x) = d * ĥ(x)` and iterate scaling `ĥ(f^[m] x) = d^m * ĥ(x)`;
(4) nonnegativity preservation;
(5) preperiodic points have canonical height `0`, and under `Northcott` (`{x | h x ≤ B}` finite)
    `ĥ(x) = 0 ↔ IsPreperiodic f x`;
(6) conjugacy invariance for any bijection `e : α ≃ α` with bounded height distortion. -/
theorem call_silverman_canonical_height
    {α : Type*} (f : α → α) (h : α → ℝ) (d : ℕ) (C : ℝ)
    (hd : 2 ≤ d) (hC : 0 ≤ C)
    (hdist : ∀ x, |h (f x) - (d : ℝ) * h x| ≤ C) :
    (∀ x, Filter.Tendsto (fun m : ℕ => h (f^[m] x) / (d : ℝ) ^ m)
      Filter.atTop (nhds (canonicalHeight f h d x))) ∧
    (∀ x, |canonicalHeight f h d x - h x| ≤ C / ((d : ℝ) - 1)) ∧
    (∀ x, canonicalHeight f h d (f x) = (d : ℝ) * canonicalHeight f h d x) ∧
    (∀ x m, canonicalHeight f h d (f^[m] x) = (d : ℝ) ^ m * canonicalHeight f h d x) ∧
    ((∀ x, 0 ≤ h x) → ∀ x, 0 ≤ canonicalHeight f h d x) ∧
    (∀ x, IsPreperiodic f x → canonicalHeight f h d x = 0) ∧
    ((∀ x, 0 ≤ h x) → (∀ B : ℝ, {x | h x ≤ B}.Finite) →
      ∀ x, canonicalHeight f h d x = 0 ↔ IsPreperiodic f x) ∧
    (∀ (e : α ≃ α) (Ce : ℝ), 0 ≤ Ce → (∀ x, |h (e x) - h x| ≤ Ce) →
      ∀ x, canonicalHeight (e ∘ f ∘ e.symm) h d (e x) = canonicalHeight f h d x) :=
  MortonSilvermanPlane.Proofs.call_silverman_canonical_height_proved f h d C hd hC hdist

/-- **Lemma 2.1 (Moduli height comparison, eq. (2.1)).**
For any finite tuple `J` of homogeneous degree-`e` polynomials in `q` variables over a field `K`
with admissible absolute values (`0 < totalWeight K`), there exists `C_mod ≥ 1` (depending on
`J` and `K`) such that `h([J(F₀)]) ≤ C_mod * (1 + h([F₀]))` for every `F₀ : Fin q → K`. -/
theorem lem_2_1_moduli_height_comparison
    {K : Type*} [Field K] [Height.AdmissibleAbsValues K]
    (hw : 0 < Height.totalWeight K)
    {q t e : ℕ} (J : Fin (t + 1) → MvPolynomial (Fin q) K)
    (hJ : ∀ α, (J α).IsHomogeneous e) :
    ∃ C_mod : ℝ, 1 ≤ C_mod ∧
      ∀ F0 : Fin q → K,
        absLogHeightTuple (fun α => MvPolynomial.eval F0 (J α)) ≤
          C_mod * (1 + absLogHeightTuple F0) :=
  MortonSilvermanPlane.Proofs.lem_2_1_moduli_height_comparison_proved hw J hJ

/-- **Lemma 2.2 (Resultant-one scaling, eq. (2.2)).**
Given a homogeneous polynomial `Res` of degree `R ≥ 1` in `q` variables over `K`, there exists
`C_F ≥ 1` (depending on `Res` and `K`) such that for any normalized tuple `F₀` (having some
coordinate equal to `1`) with `Res(F₀) ≠ 0` and any `α ∈ K` satisfying `α^R = Res(F₀)⁻¹`, the
affine height of `α • F₀` satisfies `h([1 : α F₀]) ≤ C_F * (1 + h([F₀]))`. -/
theorem lem_2_2_resultant_one_scaling
    {K : Type*} [Field K] [Height.AdmissibleAbsValues K]
    (hw : 0 < Height.totalWeight K)
    {q R : ℕ} (hR : 1 ≤ R) (Res : MvPolynomial (Fin q) K) (hRes : Res.IsHomogeneous R) :
    ∃ C_F : ℝ, 1 ≤ C_F ∧
      ∀ (F0 : Fin q → K) (α : K),
        (∃ i0 : Fin q, F0 i0 = 1) →
        MvPolynomial.eval F0 Res ≠ 0 →
        α ^ R = (MvPolynomial.eval F0 Res)⁻¹ →
        absLogHeightTuple (Fin.cons (1 : K) (fun i => α * F0 i)) ≤
          C_F * (1 + absLogHeightTuple F0) :=
  MortonSilvermanPlane.Proofs.lem_2_2_resultant_one_scaling_proved hw hR Res hRes

/-- **Lemma 2.3 (Macaulay resultant height comparison for a fixed model, eq. (2.3) & Appendix A.1).**
Given a degree-`d` (`d ≥ 2`) homogeneous endomorphism `f` of `ℙ^N` over `K` with a homogeneous
Nullstellensatz identity `∑ j, A_{k,j}(v) F_j(v) = v_k^{L₀}` (`deg A_{k,j} = L₀ - d`),
there exists `C₂ ≥ 1` (depending on `f`, `A`, and `K`) such that every `P ∈ ℙ^N(K)` satisfies
both `|h(f(P)) - d h(P)| ≤ (d - 1) C₂` and `|h(P) - ĥ_f(P)| ≤ C₂`. -/
theorem lem_2_3_macaulay_height_comparison
    {K : Type*} [Field K] [Height.AdmissibleAbsValues K]
    (hw : 0 < Height.totalWeight K)
    {N d L0 : ℕ} (hd : 2 ≤ d) (hL0 : d ≤ L0)
    (f : ProjectiveEndo K N d)
    (A : Fin (N + 1) × Fin (N + 1) → MvPolynomial (Fin (N + 1)) K)
    (hA : ∀ p, (A p).IsHomogeneous (L0 - d))
    (hId : ∀ (k : Fin (N + 1)) (v : Fin (N + 1) → K),
      ∑ j : Fin (N + 1), MvPolynomial.eval v (A (k, j)) * MvPolynomial.eval v (f.forms j) =
        v k ^ L0) :
    ∃ C2 : ℝ, 1 ≤ C2 ∧
      (∀ P : ProjSpace K N,
        |absLogHeight (f.toFun P) - (d : ℝ) * absLogHeight P| ≤ ((d : ℝ) - 1) * C2) ∧
      (∀ P : ProjSpace K N,
        |absLogHeight P - canonicalHeight f.toFun absLogHeight d P| ≤ C2) :=
  MortonSilvermanPlane.Proofs.lem_2_3_macaulay_height_comparison_proved hw hd hL0 f A hA hId

/-- **Appendix A.1 (Universal Macaulay shift Nullstellensatz identity, eq. (A.1)).**
Over any commutative ring `R`, if a homogeneous polynomial `P` of degree `Deg` in variables `σ`
vanishes on the shifted tuple `j ↦ c j * x^d - s j`, then `x^(d * Deg) * P(c)` lies in the
ideal generated by `Set.range s`. -/
theorem lem_2_3_macaulay_shift_identity
    {R : Type*} [CommRing R] {σ : Type*}
    {Deg d : ℕ} (P : MvPolynomial σ R) (hP : P.IsHomogeneous Deg)
    (c s : σ → R) (x : R)
    (hvan : MvPolynomial.eval (fun j => c j * x ^ d - s j) P = 0) :
    x ^ (d * Deg) * MvPolynomial.eval c P ∈ Ideal.span (Set.range s) :=
  MortonSilvermanPlane.Proofs.lem_2_3_macaulay_shift_identity_proved P hP c s x hvan

/-! ### Section 5 — Balanced `SL_n`-Invariant Projective Frames (Lemma 5.1, Fig. 3(a)–(b)) -/

/-- **Lemma 5.1(1) (Balanced `SL_n`-invariant multidegree and invariance, §5.1 & Fig. 3(a)).**
For every commutative ring `R` and every `n ≥ 2`:
(1) exact degree-balancing identity `n(n - 1) + (n - 2)(C(n + 1, 2) - n) = r(n)` with
    `r(2) = 2, r(3) = 9, r(4) = 24, r(5) = 50`;
(2) exact multihomogeneity of degree `r(n)` in each of the `n + 2` vectors `v_1, ..., v_n, w, x`;
(3) exact `SL_n`-invariance `I(g v_1, ..., g v_n, g w, g x) = I(v_1, ..., v_n, w, x)` for all
    `g` with `det g = 1`;
(4) nonvanishing on `ℚ^n` (each component `I_i` is a nonzero polynomial). -/
theorem lem_5_1_1_balanced_tuple_multidegree_and_sl_invariance
    (n : ℕ) (hn : 2 ≤ n) :
    (n * (n - 1) + (n - 2) * ((n + 1).choose 2 - n) = balancedDeg n ∧
      balancedDeg 2 = 2 ∧ balancedDeg 3 = 9 ∧ balancedDeg 4 = 24 ∧ balancedDeg 5 = 50) ∧
    (∀ {R : Type*} [CommRing R] (V : Fin n → Fin n → R) (w x : Fin n → R) (c : R),
      (∀ k : Fin n,
        balancedTuple (Function.update V k (c • V k)) w x =
          (c ^ balancedDeg n) • balancedTuple V w x) ∧
      balancedTuple V (c • w) x = (c ^ balancedDeg n) • balancedTuple V w x ∧
      balancedTuple V w (c • x) = (c ^ balancedDeg n) • balancedTuple V w x) ∧
    (∀ {R : Type*} [CommRing R] (g : Matrix (Fin n) (Fin n) R), g.det = 1 →
      ∀ (V : Fin n → Fin n → R) (w x : Fin n → R),
        balancedTuple (fun i => g *ᵥ V i) (g *ᵥ w) (g *ᵥ x) = balancedTuple V w x) ∧
    (∃ (V : Fin n → Fin n → ℚ) (w x : Fin n → ℚ), ∀ i : Fin n, balancedTuple V w x i ≠ 0) :=
  MortonSilvermanPlane.Proofs.lem_5_1_1_balanced_tuple_multidegree_and_sl_invariance_proved n hn

/-- **Lemma 5.1(2) (Projective frame transformation and exact height identity, eq. (5.3)).**
For any valid projective frame `(V, w)` in `K^n` (`n ≥ 2`), the matrix `γ := frameMatrix V w`
is invertible, maps `V i` to a nonzero scalar multiple of `e_i`, maps `w` to `[1 : ... : 1]`,
and for every `x` with `E_bal(V, w, x) ≠ 0`:
(1) `I(V, w, x) = c • (i ↦ (γ x)_i ^ n)` for an explicit nonzero scalar `c ∈ K^\times`;
(2) `x ≠ 0 → I(V, w, x) ≠ 0`;
(3) exact Mathlib Weil height identity `h([I(V, w, x)]) = n * h([γ x])`. -/
theorem lem_5_1_2_frame_projectivity_and_height
    {K : Type*} [Field K] [Height.AdmissibleAbsValues K]
    {n : ℕ} (hn : 2 ≤ n)
    (V : Fin n → Fin n → K) (w : Fin n → K)
    (hframe : IsValidProjectiveFrame V w) :
    let γ := frameMatrix V w
    IsUnit γ.det ∧
    (∀ i : Fin n, ∃ μ : K, μ ≠ 0 ∧ γ *ᵥ V i = μ • Pi.single i (1 : K)) ∧
    (γ *ᵥ w = fun _ => (1 : K)) ∧
    (∀ x : Fin n → K, Ebal V w x ≠ 0 →
      (∃ c : K, c ≠ 0 ∧ balancedTuple V w x = c • (fun i => (γ *ᵥ x) i ^ n)) ∧
      (x ≠ 0 → balancedTuple V w x ≠ 0) ∧
      absLogHeightTuple (balancedTuple V w x) = (n : ℝ) * absLogHeightTuple (γ *ᵥ x)) :=
  MortonSilvermanPlane.Proofs.lem_5_1_2_frame_projectivity_and_height_proved hn V w hframe

set_option linter.unusedVariables false in
/-- **Lemma 5.1 & §5.2 (Frame nondegeneracy and balancing hyperplane locus).**
When `n = 2`, `E_bal ≡ 1`; for every `n ≥ 3`, `E_bal(V, w, x) ≠ 0` iff every balancing
determinant `D_p(V, w, x)` (`p ∈ pairs2 n`, `card = C(n + 1, 2)`) is nonzero. -/
theorem lem_5_1_frame_nondegeneracy_deg
    {K : Type*} [Field K] :
    (∀ (V : Fin 2 → Fin 2 → K) (w x : Fin 2 → K), Ebal V w x = 1) ∧
    (∀ {n : ℕ} (hn : 3 ≤ n) (V : Fin n → Fin n → K) (w x : Fin n → K),
      Ebal V w x ≠ 0 ↔ ∀ p ∈ pairs2 n, balDet V w x p ≠ 0) ∧
    (∀ n : ℕ, (pairs2 n).card = (n + 1).choose 2) :=
  MortonSilvermanPlane.Proofs.lem_5_1_frame_nondegeneracy_deg_proved

/-! ### Section 5.2 — Degree-`2d` Linear Interpolation & Cramer Minor Bound (Proposition 5.2) -/

/-- **Proposition 5.2, Step 1 (Uniqueness / rank-`(q - 1)` of the degree-`2d` linear system,
eq. (5.7)).**
If `G = (G_0, ..., G_N)` is a tuple of nonzero jointly coprime homogeneous degree-`d` forms
over `K` and `S ⊆ K^{N+1}` is `2d`-dense over `K`, then every homogeneous degree-`d` tuple
`H` solving `G_i(u) H_j(u) - G_j(u) H_i(u) = 0` on `S` is a constant scalar multiple of `G`. -/
theorem prop_5_2_interp_system_uniqueness
    {K : Type*} [Field K] {N d : ℕ} (hN : 1 ≤ N) (hd : 1 ≤ d)
    (G : HomogMap K N) (hG_deg : G.IsHomogeneousOfDeg d)
    (hG_ne : ∀ i, G i ≠ 0)
    (hG_coprime : ∀ p : MvPolynomial (Fin (N + 1)) K, (∀ i, p ∣ G i) → IsUnit p)
    (S : Set (Fin (N + 1) → K)) (hS : IsBDenseOver K K (2 * d) S)
    (H : HomogMap K N) (hH_deg : H.IsHomogeneousOfDeg d)
    (hSys : ∀ u ∈ S, ∀ i j : Fin (N + 1),
      MvPolynomial.eval u (G i) * MvPolynomial.eval u (H j) -
        MvPolynomial.eval u (G j) * MvPolynomial.eval u (H i) = 0) :
    ∃ c : K, ∀ i : Fin (N + 1), H i = MvPolynomial.C c * G i :=
  MortonSilvermanPlane.Proofs.prop_5_2_interp_system_uniqueness_proved hN hd G hG_deg hG_ne hG_coprime S hS H hH_deg hSys

/-- **Proposition 5.2, Step 2 (Cramer maximal-minor kernel and Weil height bound, §5.2).**
For any `(q - 1) × q` matrix `A` over `K` (`q ≥ 2`, `0 < totalWeight K`):
(1) the signed maximal-minor vector `Δ := maximalMinors A` satisfies `A *ᵥ Δ = 0`;
(2) if each row `t` satisfies `⨆ j, v (A t j) ≤ (⨆ i, v (y t i)) * (⨆ i, v (u t i))^d` at
    every archimedean and nonarchimedean absolute value `v` of `K`, then
    `h([Δ]) ≤ ∑_t (h([y_t]) + d h([u_t])) + log((q - 1)!)`. -/
theorem prop_5_2_cramer_minor_height_bound
    {K : Type*} [Field K] [Height.AdmissibleAbsValues K]
    (hw : 0 < Height.totalWeight K)
    {N d q : ℕ} (hq : 2 ≤ q)
    (A : Matrix (Fin (q - 1)) (Fin q) K)
    (u y : Fin (q - 1) → (Fin (N + 1) → K))
    (hu : ∀ t, u t ≠ 0) (hy : ∀ t, y t ≠ 0)
    (hArch : ∀ v ∈ Height.AdmissibleAbsValues.archAbsVal (K := K), ∀ t : Fin (q - 1),
      (⨆ j : Fin q, v (A t j)) ≤ (⨆ i : Fin (N + 1), v (y t i)) * (⨆ i : Fin (N + 1), v (u t i)) ^ d)
    (hNonarch : ∀ v ∈ Height.AdmissibleAbsValues.nonarchAbsVal (K := K), ∀ t : Fin (q - 1),
      (⨆ j : Fin q, v (A t j)) ≤ (⨆ i : Fin (N + 1), v (y t i)) * (⨆ i : Fin (N + 1), v (u t i)) ^ d) :
    (∀ t : Fin (q - 1), ∑ j : Fin q, A t j * maximalMinors A j = 0) ∧
    absLogHeightTuple (maximalMinors A) ≤
      (∑ t : Fin (q - 1), (absLogHeightTuple (y t) + (d : ℝ) * absLogHeightTuple (u t))) +
        Real.log ((q - 1).factorial : ℝ) :=
  MortonSilvermanPlane.Proofs.prop_5_2_cramer_minor_height_bound_proved hw hq A u y hu hy hArch hNonarch

/-- **Proposition 5.2, Height Contradiction Step (High invariant block extraction, §5.2).**
For `N ≥ 1`, `d ≥ 2`, `M > M_interp(N, d)`, a valid projective frame `(V, w)` with
`γUnit : GL (Fin (N + 1)) K` (`γUnit.1 = frameMatrix V w`), `M - 1 ≤ coeffHeight d (f.conj γUnit)`,
and `q - 1` interpolation points `P_t` with `E_bal(V, w, P_t) ≠ 0`,
`E_bal(V, w, f(P_t)) ≠ 0`, and maximal-minor vector `Δ` proportional (up to column indexing)
to `coeffVec d (f.conj γUnit)`: some `t` and `x ∈ {P_t, f(P_t)}` satisfy
`h([I(V, w, x)]) ≥ η(N, d) * M`. -/
theorem prop_5_2_high_invariant_block
    {K : Type*} [Field K] [Height.AdmissibleAbsValues K]
    (hw : 0 < Height.totalWeight K)
    {N d : ℕ} (hN : 1 ≤ N) (hd : 2 ≤ d)
    (f : ProjectiveEndo K N d) (M : ℝ)
    (hM_gt : (interpM N d : ℝ) < M)
    (V : Fin (N + 1) → Fin (N + 1) → K) (w : Fin (N + 1) → K)
    (hframe : IsValidProjectiveFrame V w)
    (γUnit : GL (Fin (N + 1)) K) (hγ : γUnit.1 = frameMatrix V w)
    (hM_min : M - 1 ≤ coeffHeight d (f.forms.conj γUnit))
    (pts : Fin (coeffSpaceDim N d - 1) → (Fin (N + 1) → K))
    (hpts_ne : ∀ t, pts t ≠ 0)
    (hEbal_p : ∀ t, Ebal V w (pts t) ≠ 0)
    (hEbal_fp : ∀ t, Ebal V w (f.forms.evalVec (pts t)) ≠ 0)
    (A : Matrix (Fin (coeffSpaceDim N d - 1)) (Fin (coeffSpaceDim N d)) K)
    (hArch : ∀ v ∈ Height.AdmissibleAbsValues.archAbsVal (K := K),
      ∀ t : Fin (coeffSpaceDim N d - 1),
        (⨆ j : Fin (coeffSpaceDim N d), v (A t j)) ≤
          (⨆ i : Fin (N + 1), v ((γUnit.1 *ᵥ f.forms.evalVec (pts t)) i)) *
          (⨆ i : Fin (N + 1), v ((γUnit.1 *ᵥ pts t) i)) ^ d)
    (hNonarch : ∀ v ∈ Height.AdmissibleAbsValues.nonarchAbsVal (K := K),
      ∀ t : Fin (coeffSpaceDim N d - 1),
        (⨆ j : Fin (coeffSpaceDim N d), v (A t j)) ≤
          (⨆ i : Fin (N + 1), v ((γUnit.1 *ᵥ f.forms.evalVec (pts t)) i)) *
          (⨆ i : Fin (N + 1), v ((γUnit.1 *ᵥ pts t) i)) ^ d)
    (hMinor_prop : ∃ (c : K) (e : Fin (coeffSpaceDim N d) ≃ Fin (N + 1) × HomogExp (N + 1) d),
      c ≠ 0 ∧ ∀ j, maximalMinors A j = c * (f.forms.conj γUnit).coeffVec d (e j)) :
    ∃ (t : Fin (coeffSpaceDim N d - 1)) (x : Fin (N + 1) → K),
      (x = pts t ∨ x = f.forms.evalVec (pts t)) ∧
      (interpEta N d : ℝ) * M ≤ absLogHeightTuple (balancedTuple V w x) :=
  MortonSilvermanPlane.Proofs.prop_5_2_high_invariant_block_proved hw hN hd f M hM_gt V w hframe γUnit hγ hM_min pts hpts_ne hEbal_p hEbal_fp A hArch hNonarch hMinor_prop

/-! ### Sections 3, 4, and 6 — Cancellation, Certificate Feasibility, Amplification & Per-Stratum Theorem 1.1 -/

/-- **Sections 3–4 (Coercivity floor, invariant integral exponent cancellation, Proposition 4.1
exact `T_i`-cancellation, and Theorem 4.3 Step 1 rational certificate feasibility).**
(1) Coercivity floor (Thm. 3.3 proof): `2 ε r C < δ → ∀ J ≥ 0, 2 ε r C (1 + J) - δ J ≤ 2 ε r C`.
(2) Jacobian-bracket-potential cancellation (Thm. 3.3): `a = n + ε r → b > 0 → b^(-2n - 2εr + 2a) = 1`.
(3) Exact `T_i` cancellation (Prop. 4.1 eq. (4.2)): every `hT i` cancels identically in
    `LogDiscHeightSystem`.
(4) Unconditional numerical certificate existence (Thm. 4.3 Step 1 eq. (4.4)): for any positive
    rationals `C_S, C_F, C_2, C_1, η, ε₀` and `N ≥ 1, d ≥ 2`, there exist `m, k ≥ 1` and
    `0 < ε ≤ ε₀`, `λ ≥ C_1 (N + 3) m d^{-k}` satisfying both certificate inequalities. -/
theorem sec_3_4_analytic_cancellation_and_certificate_existence :
    (∀ (δ C r ε J : ℝ), 0 < δ → 1 ≤ C → 1 ≤ r → 0 < ε → 0 ≤ J →
      2 * ε * r * C < δ → 2 * ε * r * C * (1 + J) - δ * J ≤ 2 * ε * r * C) ∧
    (∀ (n r ε a b : ℝ), a = n + ε * r → 0 < b →
      b ^ (-2 * n - 2 * ε * r + 2 * a) = (1 : ℝ)) ∧
    (∀ {N d m s k : ℕ} (_hd : 1 ≤ d) (S : LogDiscHeightSystem N d m s k),
      S.hKY_Delta ≥ S.hKS
        + (S.eps : ℝ) * ∑ j : Fin m, S.hI j
        - (S.a : ℝ) * ((d : ℝ) ^ k)⁻¹ * ∑ i : Fin (s * m), S.hFk i
        - (S.lam : ℝ) * S.hF - S.C0) ∧
    (∀ (N d : ℕ) (C_S C_F C_2 C_1 η ε0 : ℚ),
      1 ≤ N → 2 ≤ d → 0 < C_S → 0 < C_F → 0 < C_2 → 0 < C_1 → 0 < η → 0 < ε0 →
      ∃ cert : CertificateFeasibility N d C_S C_F C_2 η,
        cert.eps ≤ ε0 ∧
        C_1 * (N + 3) * cert.m * ((d : ℚ) ^ cert.k)⁻¹ ≤ cert.lam) :=
  MortonSilvermanPlane.Proofs.sec_3_4_analytic_cancellation_and_certificate_existence_proved

/-- **Section 6 (Iterative `m`-block polynomial avoidance, `3/4` Vojta budget contradiction, and
`N = 1` binary-form root bound).**
(1) Inductive `m`-block avoidance for any nonzero multihomogeneous polynomial `E` of partial
    degrees `≤ b` given a single-block extractor.
(2) Exact `3/4` budget contradiction: `ε m η M < (3/4) ε m η M + C_add` contradicts
    `M > 4 C_add / (ε m η)`.
(3) `N = 1` root bound: a nonzero homogeneous binary form of degree `B` over `K` vanishes on
    at most `B` points of `ℙ¹(K)`. -/
theorem sec_6_block_avoidance_and_vojta_budget :
    (∀ {K : Type*} [Field K] {m s n b : ℕ}
      (E : MvPolynomial (Fin (m * s) × Fin n) K),
      E ≠ 0 → HasPartialHomogDegLe E b →
      ∀ (Good : (Fin s → Fin n → K) → Prop),
      (∀ P : MvPolynomial (Fin s × Fin n) K,
        P ≠ 0 → HasPartialHomogDegLe P b →
        ∃ x : Fin s → Fin n → K, Good x ∧ evalBlocks P x ≠ 0) →
      ∃ xs : Fin m → Fin s → Fin n → K,
        (∀ j, Good (xs j)) ∧
        evalBlocks E (blockFlatten xs) ≠ 0) ∧
    (∀ (ε η M C_add : ℝ) (m : ℕ), 0 < ε → 0 < η → 1 ≤ m →
      4 * C_add / (ε * m * η) < M →
      ¬ (ε * m * η * M < (3 / 4 : ℝ) * (ε * m * η * M) + C_add)) ∧
    (∀ {K : Type*} [Field K] {B : ℕ} (R : MvPolynomial (Fin 2) K)
      (_hRne : R ≠ 0) (hR : R.IsHomogeneous B),
      (homogZeroLocus R hR).Finite ∧ Set.ncard (homogZeroLocus R hR) ≤ B) :=
  MortonSilvermanPlane.Proofs.sec_6_block_avoidance_and_vojta_budget_proved

/-- **Theorem 1.1 (Per-stratum dynamical non-density deduction given `StratumVojtaData` +
single-block extractor, §6).**
For a fixed `f : ProjectiveEndo K N d` (`N ≥ 1, d ≥ 2`) and supplied single-stratum Vojta and
Northcott data `S : StratumVojtaData K N d f` (with supplied `S.M`), together with the
large-height block-extractor premise from Proposition 5.2, the small-height set
`{P ∈ ℙ^N(K) : ĥ_f(P) ≤ c_B M}` is contained in the zero locus of a nonzero nonconstant
homogeneous `K`-polynomial `R` of degree `1 ≤ degR ≤ max (b'(S.b_B)) S.B_north`.
(Uniformity of `(c, B)` across varying `(f, K)`, finite stratum covering, and computability
are outside this per-stratum deduction.) -/
theorem thm_1_1_per_stratum_nondensity
    {K : Type*} [Field K] [Height.AdmissibleAbsValues K]
    {N d : ℕ} (hN : 1 ≤ N) (hd : 2 ≤ d)
    (f : ProjectiveEndo K N d)
    (S : StratumVojtaData K N d f)
    (hBlock :
      max (interpM N d : ℝ) (4 * (S.C_add : ℝ) / ((S.eps : ℝ) * S.m * (interpEta N d : ℝ))) < S.M →
      IsBDenseOver K K (interpBPrime N d S.b_B)
        {v : Fin (N + 1) → K | ∃ hv : v ≠ 0,
          canonicalHeight f.toFun absLogHeight d (Projectivization.mk K v hv) ≤ (S.c_B : ℝ) * S.M} →
      ∀ P : MvPolynomial (Fin (N + 3) × Fin (N + 1)) K,
        P ≠ 0 → HasPartialHomogDegLe P S.b_B →
        ∃ (x : Fin (N + 3) → Fin (N + 1) → K) (hx : ∀ t, x t ≠ 0),
          (∀ t, canonicalHeight f.toFun absLogHeight d (Projectivization.mk K (x t) (hx t)) ≤
            (d : ℝ) * (S.c_B : ℝ) * S.M) ∧
          (interpEta N d : ℝ) * S.M ≤ absLogHeightTuple (tupleToBalanced x) ∧
          evalBlocks P x ≠ 0) :
    ∃ (R : MvPolynomial (Fin (N + 1)) K) (degR : ℕ),
      R ≠ 0 ∧ 1 ≤ degR ∧ degR ≤ max (interpBPrime N d S.b_B) S.B_north ∧ R.IsHomogeneous degR ∧
      ∀ (v : Fin (N + 1) → K) (hv : v ≠ 0),
        canonicalHeight f.toFun absLogHeight d (Projectivization.mk K v hv) ≤ (S.c_B : ℝ) * S.M →
        MvPolynomial.eval v R = 0 :=
  MortonSilvermanPlane.Proofs.thm_1_1_per_stratum_nondensity_proved hN hd f S hBlock

/-! ### Section 2 & Appendix A.2 — Degree-Bounded Subfield Discriminant Estimate (Lemma 2.4) -/

/-- **Lemma 2.4, Step 1 (Monomial basis stabilization in degree `≤ b - 1`, Appendix A.2).**
Let `E / ℚ` be a finite field extension of degree `b = [E : ℚ] ≥ 2` generated over `ℚ` as a
field by a subset `Γ ⊆ E`. Then:
(1) there exists a finite subset `{γ_1, ..., γ_t} ⊆ Γ` of size `1 ≤ t ≤ Nat.log 2 b`
    generating `E` over `ℚ` (via a strictly ascending tower doubling degree at each step);
(2) the `ℚ`-linear span of all monomials in `γ_1, ..., γ_t` of total degree `≤ b - 1` equals
    all of `E`. -/
theorem lem_2_4_1_monomial_basis_stabilization
    {E : Type*} [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E]
    (hb : 2 ≤ Module.finrank ℚ E)
    (Γ : Set E) (hΓ : IntermediateField.adjoin ℚ Γ = ⊤) :
    ∃ (t : ℕ) (γ : Fin t → E),
      1 ≤ t ∧ t ≤ Nat.log 2 (Module.finrank ℚ E) ∧
      (∀ j, γ j ∈ Γ) ∧
      IntermediateField.adjoin ℚ (Set.range γ) = ⊤ ∧
      Submodule.span ℚ
        {x : E | ∃ e : Fin t → ℕ, (∑ j, e j) ≤ Module.finrank ℚ E - 1 ∧
          x = ∏ j : Fin t, γ j ^ e j} = ⊤ :=
  MortonSilvermanPlane.Proofs.lem_2_4_1_monomial_basis_stabilization_proved hb Γ hΓ

/-- **Lemma 2.4, Step 2 (Complex Hadamard determinant inequality, Appendix A.2).**
For every `b : ℕ` and every complex matrix `A : Matrix (Fin b) (Fin b) ℂ`:
(1) `‖A.det‖ ^ 2 ≤ ∏ ℓ, ∑ i, ‖A ℓ i‖ ^ 2`;
(2) if `‖A ℓ i‖ ≤ M_ℓ ^ (b - 1)` (`0 ≤ M_ℓ`), then
    `‖A.det‖ ^ 2 ≤ (b : ℝ) ^ b * ∏ ℓ, M_ℓ ^ (2 * (b - 1))`. -/
theorem lem_2_4_2_hadamard_inequality
    {b : ℕ} (A : Matrix (Fin b) (Fin b) ℂ) :
    ‖A.det‖ ^ 2 ≤ ∏ ℓ : Fin b, ∑ i : Fin b, ‖A ℓ i‖ ^ 2 ∧
    ∀ (M : Fin b → ℝ), (∀ ℓ, 0 ≤ M ℓ) →
      (∀ ℓ i, ‖A ℓ i‖ ≤ M ℓ ^ (b - 1)) →
      ‖A.det‖ ^ 2 ≤ (b : ℝ) ^ b * ∏ ℓ : Fin b, M ℓ ^ (2 * (b - 1)) :=
  MortonSilvermanPlane.Proofs.lem_2_4_2_hadamard_inequality_proved A

/-- **Lemma 2.4, Step 3 (Subfield root-discriminant scalar inequality `eq. (2.4)` &
`m`-independence `eq. (2.5)`).**
(1) From the lattice-discriminant inequality `N_a^{-2(b-1)} * absDisc ≤ b^b * ∏_ℓ M_ℓ^{2(b-1)}`
    with `absDisc ≥ 1`, `N_a > 0`, `M_ℓ ≥ 1`, and `(∑_ℓ log M_ℓ + log N_a) / b ≤ H`, deduce
    `Real.log absDisc / b ≤ Real.log b + 2 * (b - 1) * H`.
(2) For any `b_max ≥ 1`, `C_0, C_F, C_2 ≥ 0`, `M ≥ 1`, if `1 ≤ b ≤ b_max` and
    `H ≤ C_0 + C_F * M + (b_max - 1) * (1 + C_2) * M`, then
    `Real.log b + 2 * (b - 1) * H ≤ C_disc * M` for an explicit constant `C_disc` independent
    of the point count `m`. -/
theorem lem_2_4_3_subfield_discriminant_bound :
    (∀ (b : ℕ) (absDisc Na H : ℝ) (M : Fin b → ℝ),
      1 ≤ b → 1 ≤ absDisc → 0 < Na → (∀ ℓ, 1 ≤ M ℓ) →
      Na ^ (-(2 * ((b - 1 : ℕ) : ℤ))) * absDisc ≤
        (b : ℝ) ^ b * ∏ ℓ : Fin b, M ℓ ^ (2 * (b - 1)) →
      ((∑ ℓ : Fin b, Real.log (M ℓ)) + Real.log Na) / (b : ℝ) ≤ H →
      Real.log absDisc / (b : ℝ) ≤ Real.log (b : ℝ) + 2 * ((b - 1 : ℕ) : ℝ) * H) ∧
    (∀ (b_max : ℕ) (C0 C_F C2 : ℝ), 1 ≤ b_max → 0 ≤ C0 → 0 ≤ C_F → 0 ≤ C2 →
      ∃ C_disc : ℝ, 0 ≤ C_disc ∧
        ∀ (b : ℕ) (H M : ℝ), 1 ≤ b → b ≤ b_max → 1 ≤ M →
          H ≤ C0 + C_F * M + ((b_max - 1 : ℕ) : ℝ) * (1 + C2) * M →
          Real.log (b : ℝ) + 2 * ((b - 1 : ℕ) : ℝ) * H ≤ C_disc * M) :=
  MortonSilvermanPlane.Proofs.lem_2_4_3_subfield_discriminant_bound_proved

/-! ### Section 7.1 — Universal Noetherian Stabilization & Uniform Dynamical Lang (Theorem 1.2) -/

/-- **Section 7.1, Step 1 (Orbit-intersection stabilization, Noetherian ascending chains, and
small-height containment).**
(1) `orbitIntersect f Z` is antitone;
(2) `orbitIntersect f Z (l + 1) = orbitIntersect f Z l` implies forward invariance
    `f '' (orbitIntersect f Z l) ⊆ orbitIntersect f Z l` AND persistence
    `∀ j ≥ l, orbitIntersect f Z j = orbitIntersect f Z l`;
(3) over any Noetherian ring `R`, every monotone sequence of ideals stabilizes;
(4) if `ĥ (f x) = d * ĥ x` (`d ≥ 1`) and `{x | ĥ x ≤ c * M} ⊆ Z`, then
    `{x | ĥ x ≤ (c / d^l) * M} ⊆ orbitIntersect f Z l`. -/
theorem sec_7_1_orbit_chain_stabilization :
    (∀ {α : Type*} (f : α → α) (Z : Set α) {l1 l2 : ℕ},
      l1 ≤ l2 → orbitIntersect f Z l2 ⊆ orbitIntersect f Z l1) ∧
    (∀ {α : Type*} (f : α → α) (Z : Set α) (l : ℕ),
      orbitIntersect f Z (l + 1) = orbitIntersect f Z l →
      (f '' orbitIntersect f Z l ⊆ orbitIntersect f Z l) ∧
      (∀ j ≥ l, orbitIntersect f Z j = orbitIntersect f Z l)) ∧
    (∀ {R : Type*} [CommRing R] [IsNoetherianRing R] (I : ℕ → Ideal R),
      Monotone I → ∃ l : ℕ, ∀ j ≥ l, I j = I l) ∧
    (∀ {α : Type*} (f : α → α) (hh : α → ℝ) (Z : Set α) (d l : ℕ) (c M : ℝ),
      1 ≤ d → 0 ≤ c → 0 ≤ M →
      (∀ x, hh (f x) = (d : ℝ) * hh x) →
      ({x | hh x ≤ c * M} ⊆ Z) →
      {x | hh x ≤ (c / (d : ℝ) ^ l) * M} ⊆ orbitIntersect f Z l) :=
  MortonSilvermanPlane.Proofs.sec_7_1_orbit_chain_stabilization_proved

/-- **Section 7.1, Step 2 (Bézout degree-dimension potential monotonicity, §7.1).**
For `N, B, d ≥ 1`, `lStar : ℕ`, `L := B * d ^ lStar`, and `bStar := B ^ N * d ^ (lStar * (N - 1))`:
(1) every per-occurrence `IsBezoutStep L before after` preserves or decreases `bezoutPotential L`;
(2) starting from hypersurface components of dimension `N - 1` and total degree `≤ B`,
    after any finite chain of `IsBezoutStep L` intersections the total degree sum is at most
    `bStar`. -/
theorem sec_7_1_bezout_potential_bound
    (N B d lStar : ℕ) (hN : 1 ≤ N) (hB : 1 ≤ B) (hd : 1 ≤ d) :
    let L := B * d ^ lStar
    let bStar := B ^ N * d ^ (lStar * (N - 1))
    (∀ before after, IsBezoutStep L before after →
      bezoutPotential L after ≤ bezoutPotential L before) ∧
    (∀ (k : ℕ) (chain : Fin (k + 1) → List (ℕ × ℕ)),
      (∀ c ∈ chain 0, c.1 = N - 1) →
      ((chain 0).map Prod.snd).sum ≤ B →
      (∀ i : Fin k, IsBezoutStep L (chain i.castSucc) (chain i.succ)) →
      ((chain (Fin.last k)).map Prod.snd).sum ≤ bStar) :=
  MortonSilvermanPlane.Proofs.sec_7_1_bezout_potential_bound_proved N B d lStar hN hB hd

/-- **Theorem 1.2(2) (Uniform Dynamical Lang chain from forward-invariant stabilization, §7.1).**
Given `f : α → α`, canonical height `ĥ`, moduli height `hMod ≤ C_mod * M` (`1 ≤ C_mod`, `1 ≤ M`),
and a forward-invariant set `W` containing `{P | ĥ P ≤ c' * M}` (`0 < c'`): every point `P`
whose forward orbit is NOT contained in `W` (in particular, any Zariski-dense orbit) satisfies
the exact printed chain `ĥ P > c' * M ≥ (c' / C_mod) * max 1 hMod`. -/
theorem thm_1_2_dynamical_lang_from_stabilization
    {α : Type*} (f : α → α) (hh : α → ℝ) (W : Set α)
    (c' C_mod M hMod : ℝ)
    (hc' : 0 < c') (hCmod : 1 ≤ C_mod) (hM : 1 ≤ M)
    (hMod_le : hMod ≤ C_mod * M)
    (hW_inv : f '' W ⊆ W)
    (hSmall : ∀ P, hh P ≤ c' * M → P ∈ W)
    (P : α) (hDense : ¬ forwardOrbit f P ⊆ W) :
    c' * M < hh P ∧ (c' / C_mod) * max 1 hMod ≤ c' * M :=
  MortonSilvermanPlane.Proofs.thm_1_2_dynamical_lang_from_stabilization_proved
    f hh W c' C_mod M hMod hc' hCmod hM hMod_le hW_inv hSmall P hDense

/-! ### Section 7.2 — Functional Graphs, Riemann–Hurwitz, Lattès Torsion & Theorems 1.3–1.4 -/

/-- **Section 7.2, Step 1 (Functional-graph cycle decomposition, Riemann–Hurwitz genus
obstruction, and genus-1 affine-endomorphism preperiodic-to-torsion reduction).**
(1) In any finite functional graph `step : Fin t → Fin t` (`1 ≤ t ≤ bStar`) with nondecreasing
    `dim`, every vertex reaches a cycle of period `1 ≤ ℓ ≤ t ≤ bStar` within `bStar` steps,
    and `dim` is constant along every cycle.
(2) Riemann–Hurwitz: `2g - 2 = d^ℓ (2g - 2) + degR` (`d ≥ 2, ℓ ≥ 1`) forces `g = 0 ∨ g = 1`
    (and `g = 1 → degR = 0`).
(3) On any abelian group `E`, for `f̃(x) = φ(x) + T₀` (`φ ∈ End(E)`), `f̃^[m](x) - f̃^[m](0) = φ^[m](x)`;
    if `0 ∈ PrePer f̃` and `ker(φ^[m₂] - φ^[m₁]) ⊆ torsion E` (`m₁ < m₂`), then
    `PrePer f̃ ⊆ torsion E`. -/
theorem sec_7_2_functional_graph_cycles_and_rh :
    (∀ {t bStar : ℕ} (_ht : 1 ≤ t) (_hb : t ≤ bStar)
      (step : Fin t → Fin t) (dim : Fin t → ℕ),
      (∀ a, dim a ≤ dim (step a)) →
      (∀ a : Fin t, ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ℓ ≤ t ∧ step^[ℓ] (step^[bStar] a) = step^[bStar] a) ∧
      (∀ a : Fin t, ∀ ℓ : ℕ, 1 ≤ ℓ → step^[ℓ] a = a → dim (step a) = dim a)) ∧
    (∀ (d ℓ g degR : ℕ), 2 ≤ d → 1 ≤ ℓ →
      2 * (g : ℤ) - 2 = ((d ^ ℓ : ℕ) : ℤ) * (2 * (g : ℤ) - 2) + (degR : ℤ) →
      (g = 0 ∨ g = 1) ∧ (g = 1 → degR = 0)) ∧
    (∀ {E : Type*} [AddCommGroup E] (φ : E →+ E) (T0 : E),
      let ft : E → E := fun x => φ x + T0
      (∀ m x, ft^[m] x - ft^[m] 0 = φ^[m] x) ∧
      (IsPreperiodic ft 0 →
        (∀ m1 m2 x, m1 < m2 → φ^[m2] x = φ^[m1] x → x ∈ AddCommGroup.torsion E) →
        PrePer ft ⊆ (AddCommGroup.torsion E : Set E))) :=
  MortonSilvermanPlane.Proofs.sec_7_2_functional_graph_cycles_and_rh_proved

/-- **Corollary 1.5, Step 1 (Geometric degree-4 Lattès morphism and exact Weierstrass
semiconjugacy on real Mathlib elliptic curves, §7.2).**
For EVERY field `K` and EVERY elliptic curve `W : WeierstrassCurve K` (`[W.IsElliptic]`):
(1) `lattesForms W` is homogeneous of degree `4` and has no common nontrivial zero over EVERY
    field extension `φ : K →+* L` (a genuine geometric morphism `ℙ¹ → ℙ¹`), inducing
    `ψ : ProjectiveEndo K 1 4`;
(2) every fiber of `ϖ := weierstrassXQuot W.toAffine` is finite of cardinality `≤ 2`;
(3) exact semiconjugacy `ϖ (2 • P) = ψ (ϖ P)` for every `P : W.toAffine.Point`;
(4) every torsion point `P ∈ AddCommGroup.torsion W.toAffine.Point` maps into `PrePer ψ`. -/
theorem cor_1_5_lattes_morphism_and_semiconjugacy
    {K : Type*} [Field K] [DecidableEq K] (W : WeierstrassCurve K) [W.IsElliptic] :
    ∃ ψ : ProjectiveEndo K 1 4,
      ψ.forms = lattesForms W ∧
      (∀ (L : Type*) [Field L] (φ : K →+* L), (lattesForms (W.map φ)).NoCommonZero) ∧
      (∀ q : ProjSpace K 1,
        (weierstrassXQuot W.toAffine ⁻¹' {q}).Finite ∧
        Set.ncard (weierstrassXQuot W.toAffine ⁻¹' {q}) ≤ 2) ∧
      (∀ P : W.toAffine.Point,
        weierstrassXQuot W.toAffine (2 • P) = ψ.toFun (weierstrassXQuot W.toAffine P)) ∧
      (∀ P ∈ AddCommGroup.torsion W.toAffine.Point,
        IsPreperiodic ψ.toFun (weierstrassXQuot W.toAffine P)) :=
  MortonSilvermanPlane.Proofs.cor_1_5_lattes_morphism_and_semiconjugacy_proved W

/-- **Corollary 1.5 (Self-contained Merel-free elliptic torsion reduction via the degree-4
Lattès map, §7.2).**
For every field `K`, elliptic curve `W : WeierstrassCurve K` (`[W.IsElliptic]`), and `B : ℕ`,
if the degree-`4` Lattès morphism `ψ` attached to `W` (`ψ.forms = lattesForms W`) satisfies
`(PrePer ψ.toFun).Finite ∧ Set.ncard (PrePer ψ.toFun) ≤ B`, then
`(AddCommGroup.torsion W.toAffine.Point).Finite ∧ Set.ncard (AddCommGroup.torsion W.toAffine.Point) ≤ 2 * B`. -/
theorem cor_1_5_merel_free_elliptic_torsion
    {K : Type*} [Field K] [DecidableEq K] (W : WeierstrassCurve K) [W.IsElliptic] (B : ℕ)
    (hLattes : ∀ ψ : ProjectiveEndo K 1 4, ψ.forms = lattesForms W →
      (PrePer ψ.toFun).Finite ∧ Set.ncard (PrePer ψ.toFun) ≤ B) :
    (AddCommGroup.torsion W.toAffine.Point : Set W.toAffine.Point).Finite ∧
    Set.ncard (AddCommGroup.torsion W.toAffine.Point : Set W.toAffine.Point) ≤ 2 * B :=
  MortonSilvermanPlane.Proofs.cor_1_5_merel_free_elliptic_torsion_proved W B hLattes

/-- **Theorems 1.3 & 1.4 (Preperiodic boundedness off `f^{-b_*}(ℰ)` and `ℙ²` specialization,
deduced from `ComponentDecompositionData`, §7.2).**
Given `G : ComponentDecompositionData f N d D bStar B1` (`N ≥ 2, d ≥ 2, bStar ≥ 1`, allowing
empty `W` via `G.t = 0`):
(1) Defining `ℰ` as the union of periodic components of dimension `≥ 2`,
    `PrePer(f) \ f^{-b_*}(ℰ)` is finite with cardinality `≤ B_pre(N, d, D, bStar, B1)`.
(2) Specializing to `N = 2`, `ℰ = ∅` automatically and `PrePer(f)` is finite with
    `#PrePer(f) ≤ B_plane(d, D, bStar, B1)`. -/
theorem thm_1_3_and_1_4_preper_and_plane_bounds
    {α : Type*} (f : α → α) (N d D bStar : ℕ) (B1 : ℕ → ℕ → ℕ)
    (hN : 2 ≤ N) (hd : 2 ≤ d) (hb : 1 ≤ bStar)
    (G : ComponentDecompositionData f N d D bStar B1) :
    let Ehigh : Set α :=
      ⋃ (a : Fin G.t) (_ : 2 ≤ G.dim a ∧ ∃ ℓ, 1 ≤ ℓ ∧ ℓ ≤ bStar ∧ G.step^[ℓ] a = a),
        G.comp a
    ((PrePer f \ (f^[bStar] ⁻¹' Ehigh)).Finite ∧
      Set.ncard (PrePer f \ (f^[bStar] ⁻¹' Ehigh)) ≤ B_pre N d D bStar B1) ∧
    (N = 2 → Ehigh = ∅ ∧ (PrePer f).Finite ∧ Set.ncard (PrePer f) ≤ B_plane d D bStar B1) :=
  MortonSilvermanPlane.Proofs.thm_1_3_and_1_4_preper_and_plane_bounds_proved f N d D bStar B1 hN hd hb G

/-! ### Section 7 — Explicit Sharpness Family on `ℙ²` (Remark 7.1, Fig. 4(b)) -/

/-- **Remark 7.1, Part 1 (Sharpness family `f_A([X:Y:Z]) = [X^d : A Y (Y-Z)^{d-1} : Z^d]`
over `ℚ`: geometric morphism, orbit, exact Call–Silverman height, and true Fréchet derivative).**
For every `d ≥ 2` and every nonzero `A : ℚ`:
(1) `sharpFamilyForms d A` is homogeneous of degree `d` with no common nontrivial zero over
    ANY characteristic-zero field `L`, defining a genuine geometric morphism
    `f_A : ProjectiveEndo ℚ 2 d` with bounded height distortion `|h(f_A(P)) - d h(P)| ≤ C`;
(2) for every integer `x ≥ 2` and `m ≥ 1`, `f_A^[m]([x : 1 : 1]) = [x^(d^m) : 0 : 1]`;
(3) for every integer `x ≥ 2`, `ĥ_{f_A}([x : 1 : 1]) = Real.log x` (constant in `A`);
(4) `[0 : 0 : 1]` is fixed by `f_A`, the true Fréchet derivative of the affine chart map
    `sharpAffineMap d (A : ℝ)` at `0` equals `sharpOriginJacobian d A`, and `![0, 1]` is an
    eigenvector with eigenvalue `(-1)^(d - 1) * A`. -/
theorem rem_7_1_sharpness_morphism_and_height
    (d : ℕ) (hd : 2 ≤ d) (A : ℚ) (hA : A ≠ 0) :
    ∃ fA : ProjectiveEndo ℚ 2 d,
      fA.forms = sharpFamilyForms d A ∧
      (∀ (L : Type*) [Field L] [CharZero L],
        HomogMap.NoCommonZero (fun i => (sharpFamilyForms d A i).map (algebraMap ℚ L))) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ P : ProjSpace ℚ 2,
        |absLogHeight (fA.toFun P) - (d : ℝ) * absLogHeight P| ≤ C) ∧
      (∀ (x : ℕ), 2 ≤ x → ∀ (m : ℕ), 1 ≤ m →
        fA.toFun^[m] (sharpPoint x) = invLinePoint (x ^ (d ^ m))) ∧
      (∀ (x : ℕ), 2 ≤ x →
        canonicalHeight fA.toFun absLogHeight d (sharpPoint x) = Real.log (x : ℝ)) ∧
      fA.toFun originProj = originProj ∧
      HasFDerivAt (sharpAffineMap d (A : ℝ))
        (Matrix.toLin' ((sharpOriginJacobian d A).map (Rat.cast : ℚ → ℝ))).toContinuousLinearMap 0 ∧
      sharpOriginJacobian d A *ᵥ ![0, (1 : ℚ)] = ((-1 : ℚ) ^ (d - 1) * A) • ![0, (1 : ℚ)] :=
  MortonSilvermanPlane.Proofs.rem_7_1_sharpness_morphism_and_height_proved d hd A hA

/-- **Remark 7.1, Part 2 (No geometric irreducible periodic plane curve contains `P_x`, and
arbitrarily many wandering small `ℚ`-points as `M(f_A, ℚ) → ∞`).**
For every `d ≥ 2`:
(1) for every `A ≠ 0` and `fA` with `fA.forms = sharpFamilyForms d A`, every `sharpPoint x`
    (`x ≥ 2`) is wandering;
(2) over EVERY characteristic-zero field `L` (including `ℚbar` and `ℂ`), every `x ≥ 2`, every
    irreducible homogeneous polynomial `G ∈ L[X, Y, Z]`, and every period `ℓ ≥ 1`, if `G`
    vanishes on `{[x^(d^(mℓ)) : 0 : 1] | m ≥ 1}`, then `G(x, 1, 1) ≠ 0`;
(3) for any `c' > 0`, any `K_cnt : ℕ`, and any family `fFam A hA` realizing `sharpFamilyForms d A`
    whose minimal model height `M(f_A, ℚ)` is unbounded in `A`, there exists `A ≠ 0` and a
    `Finset` of `K_cnt` distinct wandering `ℚ`-points `P = sharpPoint x` (`x ≥ 2`) each
    satisfying `ĥ_{f_A}(P) ≤ c' * minimalModelHeight (fFam A hA)` (and off every geometric
    irreducible periodic plane curve by (2)). -/
theorem rem_7_1_no_periodic_curve_and_unbounded_small_points
    (d : ℕ) (hd : 2 ≤ d) :
    (∀ (A : ℚ) (_hA : A ≠ 0) (fA : ProjectiveEndo ℚ 2 d), fA.forms = sharpFamilyForms d A →
      ∀ x : ℕ, 2 ≤ x → ¬ IsPreperiodic fA.toFun (sharpPoint x)) ∧
    (∀ (L : Type*) [Field L] [CharZero L] (x : ℕ), 2 ≤ x →
      ∀ (G : MvPolynomial (Fin 3) L), Irreducible G →
      (∃ e : ℕ, G.IsHomogeneous e) →
      ∀ (ℓ : ℕ), 1 ≤ ℓ →
      (∀ m : ℕ, 1 ≤ m → MvPolynomial.eval ![(x ^ (d ^ (m * ℓ)) : L), 0, 1] G = 0) →
      MvPolynomial.eval ![(x : L), 1, 1] G ≠ 0) ∧
    (∀ (c' : ℝ), 0 < c' → ∀ (K_cnt : ℕ)
      (fFam : (A : ℚ) → A ≠ 0 → ProjectiveEndo ℚ 2 d),
      (∀ A hA, (fFam A hA).forms = sharpFamilyForms d A) →
      (∀ B : ℝ, ∃ (A : ℚ) (hA : A ≠ 0), B ≤ minimalModelHeight (fFam A hA)) →
      ∃ (A : ℚ) (hA : A ≠ 0) (S : Finset (ProjSpace ℚ 2)),
        S.card = K_cnt ∧
        ∀ P ∈ S,
          ¬ IsPreperiodic (fFam A hA).toFun P ∧
          canonicalHeight (fFam A hA).toFun absLogHeight d P ≤
            c' * minimalModelHeight (fFam A hA) ∧
          ∃ x : ℕ, 2 ≤ x ∧ P = sharpPoint x) :=
  MortonSilvermanPlane.Proofs.rem_7_1_no_periodic_curve_and_unbounded_small_points_proved d hd

end MortonSilvermanPlane.Statements
