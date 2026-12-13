-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MortonSilvermanPlane.Defs.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Torsion

/-!
# Functional Graphs, Riemann–Hurwitz, Degree-4 Lattès Torsion, and Theorems 1.3–1.4 (§7.2)

Results in this module (with `thm_1_3_and_1_4_preper_and_plane_bounds_proved` deduced from `ComponentDecompositionData`):
- `sec_7_2_functional_graph_cycles_and_rh_proved`
- `cor_1_5_lattes_morphism_and_semiconjugacy_proved`
- `cor_1_5_merel_free_elliptic_torsion_proved`
- `thm_1_3_and_1_4_preper_and_plane_bounds_proved`
-/

@[expose] public section

open scoped BigOperators
open MortonSilvermanPlane

namespace MortonSilvermanPlane.Proofs

/-! ### Part 1: Functional graphs, Riemann–Hurwitz, and affine-endomorphism torsion -/

private lemma step_dim_mono {t : ℕ} (step : Fin t → Fin t) (dim : Fin t → ℕ)
    (hmono : ∀ a, dim a ≤ dim (step a)) (m : ℕ) (a : Fin t) :
    dim a ≤ dim (step^[m] a) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact le_trans ih (hmono _)

/-- **Section 7.2, Step 1 (Functional-graph cycle decomposition, Riemann–Hurwitz genus
obstruction, and genus-1 affine-endomorphism preperiodic-to-torsion reduction).** -/
theorem sec_7_2_functional_graph_cycles_and_rh_proved :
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
        PrePer ft ⊆ (AddCommGroup.torsion E : Set E))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t bStar _ht hb step dim hmono
    constructor
    · intro a
      have hcard : Fintype.card (Fin t) < Fintype.card (Fin (t + 1)) := by simp
      obtain ⟨i, j, hij, heq⟩ :=
        Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (t + 1) => step^[k.1] a) hcard
      have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
      have hex : ∃ p q : ℕ, p < q ∧ q ≤ t ∧ step^[p] a = step^[q] a := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ⟨i.1, j.1, hlt, Nat.lt_succ_iff.mp j.2, heq⟩
        · exact ⟨j.1, i.1, hgt, Nat.lt_succ_iff.mp i.2, heq.symm⟩
      rcases hex with ⟨p, q, hpq, hqt, hpq_eq⟩
      refine ⟨q - p, by omega, by omega, ?_⟩
      have h1 : (q - p) + bStar = (bStar - p) + q := by omega
      have h2 : bStar = (bStar - p) + p := by omega
      calc
        step^[q - p] (step^[bStar] a)
            = step^[(q - p) + bStar] a := (Function.iterate_add_apply step (q - p) bStar a).symm
        _ = step^[(bStar - p) + q] a := by rw [h1]
        _ = step^[bStar - p] (step^[q] a) := Function.iterate_add_apply step (bStar - p) q a
        _ = step^[bStar - p] (step^[p] a) := by rw [hpq_eq]
        _ = step^[(bStar - p) + p] a := (Function.iterate_add_apply step (bStar - p) p a).symm
        _ = step^[bStar] a := by rw [← h2]
    · intro a ℓ hℓ hcyc
      have hle1 : dim a ≤ dim (step a) := hmono a
      have hle2 : dim (step a) ≤ dim a := by
        have hstep : step^[ℓ - 1] (step a) = a := by
          rw [← Function.iterate_succ_apply step (ℓ - 1) a, Nat.succ_eq_add_one,
            Nat.sub_add_cancel hℓ]
          exact hcyc
        have hm := step_dim_mono step dim hmono (ℓ - 1) (step a)
        rwa [hstep] at hm
      omega
  · intro d ℓ g degR hd hℓ hrh
    have hpow : 2 ≤ d ^ ℓ := by
      have h1 : d ≤ d ^ ℓ := Nat.le_self_pow (by omega) d
      omega
    have hpowZ : (2 : ℤ) ≤ ((d ^ ℓ : ℕ) : ℤ) := by exact_mod_cast hpow
    have hdegR : (0 : ℤ) ≤ (degR : ℤ) := Int.natCast_nonneg degR
    constructor
    · by_contra hnot
      push Not at hnot
      have hg2 : (2 : ℤ) ≤ (g : ℤ) := by
        have : 2 ≤ g := by omega
        exact_mod_cast this
      nlinarith
    · intro hg1
      subst hg1
      norm_num at hrh
      omega
  · intro E _ φ T0
    dsimp only
    let ft : E → E := fun x => φ x + T0
    have hdiff : ∀ m x, ft^[m] x - ft^[m] 0 = φ^[m] x := by
      intro m
      induction m with
      | zero => intro x; simp
      | succ m ih =>
        intro x
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          Function.iterate_succ_apply']
        change (φ (ft^[m] x) + T0) - (φ (ft^[m] 0) + T0) = φ (φ^[m] x)
        rw [add_sub_add_right_eq_sub, ← map_sub, ih x]
    refine ⟨hdiff, ?_⟩
    intro h0 hker x hx
    have hprod_fin : (forwardOrbit ft x ×ˢ forwardOrbit ft 0).Finite :=
      Set.Finite.prod hx h0
    let seq : ℕ → E × E := fun m => (ft^[m] x, ft^[m] 0)
    have hrange_sub : Set.range seq ⊆ forwardOrbit ft x ×ˢ forwardOrbit ft 0 := by
      rintro _ ⟨m, rfl⟩
      exact ⟨⟨m, rfl⟩, ⟨m, rfl⟩⟩
    have hrange_fin : (Set.range seq).Finite := hprod_fin.subset hrange_sub
    have hnot_inj : ¬ Function.Injective seq := by
      intro hinj
      exact Set.infinite_range_of_injective hinj hrange_fin
    unfold Function.Injective at hnot_inj
    push Not at hnot_inj
    rcases hnot_inj with ⟨m1, m2, heq, hne⟩
    have hpair : ∃ a b : ℕ, a < b ∧ ft^[a] x = ft^[b] x ∧ ft^[a] 0 = ft^[b] 0 := by
      have h1 : ft^[m1] x = ft^[m2] x := congrArg Prod.fst heq
      have h2 : ft^[m1] 0 = ft^[m2] 0 := congrArg Prod.snd heq
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨m1, m2, hlt, h1, h2⟩
      · exact ⟨m2, m1, hgt, h1.symm, h2.symm⟩
    rcases hpair with ⟨a, b, hab, hfx, hf0⟩
    have hφeq : φ^[b] x = φ^[a] x := by
      rw [← hdiff b x, ← hdiff a x, hfx, hf0]
    exact hker a b x hab hφeq

/-! ### Part 2: Universal Bézout identity & geometric degree-4 Lattès morphism (Corollary 1.5) -/

private lemma lattes_bezout_identity {R : Type*} [CommRing R] (W : WeierstrassCurve R) (x z : R) :
    z * (-48 * x ^ 2 - 8 * W.b₂ * x * z + (W.b₂ ^ 2 - 32 * W.b₄) * z ^ 2) *
        (x ^ 4 - W.b₄ * x ^ 2 * z ^ 2 - 2 * W.b₆ * x * z ^ 3 - W.b₈ * z ^ 4) +
      (12 * x ^ 3 - W.b₂ * x ^ 2 * z - 10 * W.b₄ * x * z ^ 2 +
          (W.b₂ * W.b₄ - 27 * W.b₆) * z ^ 3) *
        (4 * x ^ 3 * z + W.b₂ * x ^ 2 * z ^ 2 + 2 * W.b₄ * x * z ^ 3 + W.b₆ * z ^ 4) =
      W.Δ * z ^ 7 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

private lemma lattesForms_eval0 {R : Type*} [CommRing R] (W : WeierstrassCurve R)
    (v : Fin 2 → R) :
    (lattesForms W).evalVec v 0 =
      v 0 ^ 4 - W.b₄ * v 0 ^ 2 * v 1 ^ 2 - 2 * W.b₆ * v 0 * v 1 ^ 3 - W.b₈ * v 1 ^ 4 := by
  simp [HomogMap.evalVec, lattesForms]

private lemma lattesForms_eval1 {R : Type*} [CommRing R] (W : WeierstrassCurve R)
    (v : Fin 2 → R) :
    (lattesForms W).evalVec v 1 =
      4 * v 0 ^ 3 * v 1 + W.b₂ * v 0 ^ 2 * v 1 ^ 2 + 2 * W.b₄ * v 0 * v 1 ^ 3 +
        W.b₆ * v 1 ^ 4 := by
  simp [HomogMap.evalVec, lattesForms]

private lemma lattesForms_isHomogeneous {R : Type*} [CommRing R] (W : WeierstrassCurve R) :
    (lattesForms W).IsHomogeneousOfDeg 4 := by
  intro i
  have hX0 : (MvPolynomial.X (R := R) (0 : Fin 2)).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X R 0
  have hX1 : (MvPolynomial.X (R := R) (1 : Fin 2)).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X R 1
  fin_cases i
  · dsimp only [lattesForms, Matrix.cons_val_zero]
    have h0 : (MvPolynomial.X (R := R) (0 : Fin 2) ^ 4).IsHomogeneous 4 := by
      simpa only [mul_one] using hX0.pow 4
    have h1 : (MvPolynomial.C W.b₄ * MvPolynomial.X (R := R) (0 : Fin 2) ^ 2 *
        MvPolynomial.X (R := R) (1 : Fin 2) ^ 2).IsHomogeneous 4 := by
      have ha : (MvPolynomial.C W.b₄ * MvPolynomial.X (R := R) (0 : Fin 2) ^ 2).IsHomogeneous 2 := by
        simpa only [zero_add, mul_one] using (MvPolynomial.isHomogeneous_C (Fin 2) W.b₄).mul (hX0.pow 2)
      simpa only [mul_one] using ha.mul (hX1.pow 2)
    have h2 : (MvPolynomial.C (2 * W.b₆) * MvPolynomial.X (R := R) (0 : Fin 2) *
        MvPolynomial.X (R := R) (1 : Fin 2) ^ 3).IsHomogeneous 4 := by
      have ha : (MvPolynomial.C (2 * W.b₆) * MvPolynomial.X (R := R) (0 : Fin 2)).IsHomogeneous 1 := by
        simpa only [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 2) (2 * W.b₆)).mul hX0
      simpa only [mul_one] using ha.mul (hX1.pow 3)
    have h3 : (MvPolynomial.C W.b₈ * MvPolynomial.X (R := R) (1 : Fin 2) ^ 4).IsHomogeneous 4 := by
      simpa only [zero_add, mul_one] using (MvPolynomial.isHomogeneous_C (Fin 2) W.b₈).mul (hX1.pow 4)
    exact ((h0.sub h1).sub h2).sub h3
  · dsimp only [lattesForms, Matrix.cons_val_one, Matrix.cons_val_zero]
    have h0 : (MvPolynomial.C (4 : R) * MvPolynomial.X (R := R) (0 : Fin 2) ^ 3 *
        MvPolynomial.X (R := R) (1 : Fin 2)).IsHomogeneous 4 := by
      have ha : (MvPolynomial.C (4 : R) * MvPolynomial.X (R := R) (0 : Fin 2) ^ 3).IsHomogeneous 3 := by
        simpa only [zero_add, mul_one] using (MvPolynomial.isHomogeneous_C (Fin 2) (4 : R)).mul (hX0.pow 3)
      exact ha.mul hX1
    have h1 : (MvPolynomial.C W.b₂ * MvPolynomial.X (R := R) (0 : Fin 2) ^ 2 *
        MvPolynomial.X (R := R) (1 : Fin 2) ^ 2).IsHomogeneous 4 := by
      have ha : (MvPolynomial.C W.b₂ * MvPolynomial.X (R := R) (0 : Fin 2) ^ 2).IsHomogeneous 2 := by
        simpa only [zero_add, mul_one] using (MvPolynomial.isHomogeneous_C (Fin 2) W.b₂).mul (hX0.pow 2)
      simpa only [mul_one] using ha.mul (hX1.pow 2)
    have h2 : (MvPolynomial.C (2 * W.b₄) * MvPolynomial.X (R := R) (0 : Fin 2) *
        MvPolynomial.X (R := R) (1 : Fin 2) ^ 3).IsHomogeneous 4 := by
      have ha : (MvPolynomial.C (2 * W.b₄) * MvPolynomial.X (R := R) (0 : Fin 2)).IsHomogeneous 1 := by
        simpa only [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 2) (2 * W.b₄)).mul hX0
      simpa only [mul_one] using ha.mul (hX1.pow 3)
    have h3 : (MvPolynomial.C W.b₆ * MvPolynomial.X (R := R) (1 : Fin 2) ^ 4).IsHomogeneous 4 := by
      simpa only [zero_add, mul_one] using (MvPolynomial.isHomogeneous_C (Fin 2) W.b₆).mul (hX1.pow 4)
    exact ((h0.add h1).add h2).add h3

private lemma lattesForms_noCommonZero {L : Type*} [Field L] (W : WeierstrassCurve L)
    [W.IsElliptic] : (lattesForms W).NoCommonZero := by
  intro v hv hzero
  have h0 : (lattesForms W).evalVec v 0 = 0 := congrFun hzero 0
  have h1 : (lattesForms W).evalVec v 1 = 0 := congrFun hzero 1
  rw [lattesForms_eval0] at h0
  rw [lattesForms_eval1] at h1
  have hbez := lattes_bezout_identity W (v 0) (v 1)
  rw [h0, h1, mul_zero, mul_zero, add_zero] at hbez
  have hΔ : W.Δ ≠ 0 := W.isUnit_Δ.ne_zero
  have hz7 : v 1 ^ 7 = 0 := by
    rcases mul_eq_zero.mp hbez.symm with hΔ0 | hz
    · exact absurd hΔ0 hΔ
    · exact hz
  have hz : v 1 = 0 := eq_zero_of_pow_eq_zero hz7
  rw [hz] at h0
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero] at h0
  have hx : v 0 = 0 := eq_zero_of_pow_eq_zero h0
  apply hv
  ext i
  fin_cases i
  · exact hx
  · exact hz

private lemma weierstrassXQuot_eq_iff {K : Type*} [Field K] (W : WeierstrassCurve.Affine K)
    {P Q : W.Point} :
    weierstrassXQuot W P = weierstrassXQuot W Q ↔ P = Q ∨ P = -Q := by
  rw [weierstrassXQuot, weierstrassXQuot, Projectivization.mk_eq_mk_iff]
  constructor
  · rintro ⟨c, hc⟩
    have hrep : P.xRep = Q.xRep := by
      cases P with
      | zero =>
        cases Q with
        | zero => rfl
        | some xQ yQ hQ =>
          have h1 := congrFun hc 1
          simp [WeierstrassCurve.Affine.Point.xRep, Units.smul_def] at h1
      | some xP yP hP =>
        cases Q with
        | zero =>
          have h1 := congrFun hc 1
          simp [WeierstrassCurve.Affine.Point.xRep] at h1
        | some xQ yQ hQ =>
          have h1 : (c : K) = 1 := by
            have := congrFun hc 1
            simpa [WeierstrassCurve.Affine.Point.xRep, Units.smul_def] using this
          have h0 : xQ = xP := by
            have := congrFun hc 0
            simpa [WeierstrassCurve.Affine.Point.xRep, Units.smul_def, h1] using this
          simp [WeierstrassCurve.Affine.Point.xRep, h0]
    exact WeierstrassCurve.Affine.Point.xRep_eq_xRep_iff.mp hrep
  · intro h
    have hrep : P.xRep = Q.xRep := WeierstrassCurve.Affine.Point.xRep_eq_xRep_iff.mpr h
    exact ⟨1, by simp [hrep]⟩

private lemma lattes_denom_eq_sq {K : Type*} [Field K] (W : WeierstrassCurve K)
    {x y : K} (h : W.toAffine.Equation x y) :
    4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ = (2 * y + W.a₁ * x + W.a₃) ^ 2 := by
  rw [WeierstrassCurve.Affine.equation_iff] at h
  simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  linear_combination -4 * h

/-- **Corollary 1.5, Step 1 (Geometric degree-4 Lattès morphism and exact Weierstrass
semiconjugacy on real Mathlib elliptic curves, §7.2).** -/
theorem cor_1_5_lattes_morphism_and_semiconjugacy_proved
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
        IsPreperiodic ψ.toFun (weierstrassXQuot W.toAffine P)) := by
  let ψ : ProjectiveEndo K 1 4 :=
    { forms := lattesForms W
      homog := lattesForms_isHomogeneous W
      noCommonZero := lattesForms_noCommonZero W }
  have hfiber : ∀ q : ProjSpace K 1,
      (weierstrassXQuot W.toAffine ⁻¹' {q}).Finite ∧
      Set.ncard (weierstrassXQuot W.toAffine ⁻¹' {q}) ≤ 2 := by
    intro q
    rcases Set.eq_empty_or_nonempty (weierstrassXQuot W.toAffine ⁻¹' {q}) with hemp | ⟨P0, hP0⟩
    · rw [hemp]
      exact ⟨Set.finite_empty, by simp⟩
    · have hsub : weierstrassXQuot W.toAffine ⁻¹' {q} = {P0, -P0} := by
        ext P
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_insert_iff]
        have hq : q = weierstrassXQuot W.toAffine P0 := hP0.symm
        rw [hq]
        exact weierstrassXQuot_eq_iff W.toAffine
      rw [hsub]
      refine ⟨(Set.finite_singleton (-P0)).insert P0, ?_⟩
      calc
        Set.ncard ({P0, -P0} : Set W.toAffine.Point)
            ≤ Set.ncard ({-P0} : Set W.toAffine.Point) + 1 :=
              Set.ncard_insert_le P0 {-P0}
        _ = 2 := by simp
  have hsemi : ∀ P : W.toAffine.Point,
      weierstrassXQuot W.toAffine (2 • P) = ψ.toFun (weierstrassXQuot W.toAffine P) := by
    intro P
    rw [two_nsmul]
    simp only [weierstrassXQuot, ProjectiveEndo.toFun_mk]
    rw [Projectivization.mk_eq_mk_iff]
    cases P with
    | zero =>
      refine ⟨1, ?_⟩
      have h00 : (WeierstrassCurve.Affine.Point.zero (W' := W.toAffine)) +
          WeierstrassCurve.Affine.Point.zero = 0 := zero_add 0
      rw [h00, WeierstrassCurve.Affine.Point.xRep_zero]
      ext i
      fin_cases i
      · simp [ψ, lattesForms_eval0, WeierstrassCurve.Affine.Point.xRep]
      · simp [ψ, lattesForms_eval1, WeierstrassCurve.Affine.Point.xRep]
    | some x y h =>
      by_cases hn : y = W.toAffine.negY x y
      · have hden0 : 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ = 0 := by
          rw [lattes_denom_eq_sq W h.1]
          have hlin : 2 * y + W.a₁ * x + W.a₃ = 0 := by
            rw [WeierstrassCurve.Affine.negY] at hn
            linear_combination hn
          rw [hlin, zero_pow (by norm_num)]
        have hF1 : ψ.forms.evalVec ![x, 1] 1 = 0 := by
          change (lattesForms W).evalVec ![x, 1] 1 = 0
          rw [lattesForms_eval1]
          simpa using hden0
        have hF0_ne : ψ.forms.evalVec ![x, 1] 0 ≠ 0 := by
          intro hF0
          have hv0 : ψ.forms.evalVec ![x, 1] = 0 := by
            ext i; fin_cases i <;> assumption
          have hne : (![x, 1] : Fin 2 → K) ≠ 0 := by
            intro h0; have := congrFun h0 1; simp at this
          exact ψ.noCommonZero ![x, 1] hne hv0
        refine ⟨(Units.mk0 (ψ.forms.evalVec ![x, 1] 0) hF0_ne)⁻¹, ?_⟩
        rw [WeierstrassCurve.Affine.Point.xRep_add_self_of_Y_eq h hn]
        ext i
        fin_cases i
        · simp [WeierstrassCurve.Affine.Point.xRep, Units.smul_def, inv_mul_cancel₀ hF0_ne]
        · simp [WeierstrassCurve.Affine.Point.xRep, hF1]
      · have hlin_ne : 2 * y + W.a₁ * x + W.a₃ ≠ 0 := by
          intro hlin
          apply hn
          rw [WeierstrassCurve.Affine.negY]
          linear_combination hlin
        have hden_ne : 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ ≠ 0 := by
          rw [lattes_denom_eq_sq W h.1]
          exact pow_ne_zero 2 hlin_ne
        refine ⟨(Units.mk0 (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆) hden_ne)⁻¹, ?_⟩
        rw [WeierstrassCurve.Affine.Point.xRep_add_self_of_Y_ne h hn]
        ext i
        fin_cases i
        · simp only [WeierstrassCurve.Affine.Point.xRep, Pi.smul_apply, Units.smul_def,
            smul_eq_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
          change (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆)⁻¹ *
              (lattesForms W).evalVec ![x, 1] 0 =
            (x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) /
              (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆)
          rw [lattesForms_eval0]
          simp [div_eq_inv_mul]
        · simp only [WeierstrassCurve.Affine.Point.xRep, Pi.smul_apply, Units.smul_def,
            smul_eq_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
          change (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆)⁻¹ *
              (lattesForms W).evalVec ![x, 1] 1 = 1
          rw [lattesForms_eval1]
          simpa using inv_mul_cancel₀ hden_ne
  have htors : ∀ P ∈ AddCommGroup.torsion W.toAffine.Point,
      IsPreperiodic ψ.toFun (weierstrassXQuot W.toAffine P) := by
    intro P hP
    rw [AddCommGroup.mem_torsion, isOfFinAddOrder_iff_nsmul_eq_zero] at hP
    rcases hP with ⟨n, hn_pos, hnP⟩
    have hiter : ∀ m : ℕ, ψ.toFun^[m] (weierstrassXQuot W.toAffine P) =
        weierstrassXQuot W.toAffine ((2 ^ m) • P) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Function.iterate_succ_apply', ih, ← hsemi, ← mul_nsmul', pow_succ']
    have hsub : forwardOrbit ψ.toFun (weierstrassXQuot W.toAffine P) ⊆
        (fun r : Fin n => weierstrassXQuot W.toAffine (r.1 • P)) '' Set.univ := by
      rintro _ ⟨m, rfl⟩
      dsimp only
      rw [hiter m]
      refine ⟨⟨2 ^ m % n, Nat.mod_lt _ hn_pos⟩, trivial, ?_⟩
      dsimp only
      congr 1
      have hdiv := (Nat.div_add_mod (2 ^ m) n).symm
      calc
        (2 ^ m % n) • P
            = (n * (2 ^ m / n)) • P + (2 ^ m % n) • P := by
              rw [mul_comm n, mul_nsmul', hnP, smul_zero, zero_add]
        _ = (n * (2 ^ m / n) + 2 ^ m % n) • P := (add_nsmul _ _ _).symm
        _ = (2 ^ m) • P := by rw [← hdiv]
    exact (Set.finite_univ.image _).subset hsub
  exact ⟨ψ, rfl, fun L _ φ => lattesForms_noCommonZero (W.map φ), hfiber, hsemi, htors⟩

private lemma finite_ncard_preimage_le {α β : Type*} (g : α → β) (T : Set β) (K : ℕ)
    (hT : T.Finite) (hfib : ∀ q ∈ T, (g ⁻¹' {q}).Finite ∧ Set.ncard (g ⁻¹' {q}) ≤ K) :
    (g ⁻¹' T).Finite ∧ Set.ncard (g ⁻¹' T) ≤ T.ncard * K := by
  classical
  have heq : g ⁻¹' T = ⋃ q ∈ hT.toFinset, g ⁻¹' {q} := by
    ext x
    simp [Set.Finite.mem_toFinset]
  rw [heq]
  have hfin : (⋃ q ∈ hT.toFinset, g ⁻¹' {q}).Finite :=
    hT.toFinset.finite_toSet.biUnion fun q hq => (hfib q (hT.mem_toFinset.mp hq)).1
  refine ⟨hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card T hT]
  have haux : ∀ (u : Finset β), (∀ r ∈ u, r ∈ T) →
      Set.ncard (⋃ r ∈ u, g ⁻¹' {r}) ≤ u.card * K := by
    intro u
    induction u using Finset.induction_on with
    | empty => intro _; simp
    | @insert a v hav ihv =>
      intro hu
      have ha : a ∈ T := hu a (Finset.mem_insert_self a v)
      have hv : ∀ r ∈ v, r ∈ T := fun r hr => hu r (Finset.mem_insert_of_mem hr)
      have huEq : (⋃ r ∈ insert a v, g ⁻¹' {r}) = (g ⁻¹' {a}) ∪ (⋃ r ∈ v, g ⁻¹' {r}) := by
        ext x; simp
      rw [huEq, Finset.card_insert_of_notMem hav, Nat.add_mul, one_mul]
      have hu1 := Set.ncard_union_le (g ⁻¹' {a}) (⋃ r ∈ v, g ⁻¹' {r})
      have hu2 := (hfib a ha).2
      have hu3 := ihv hv
      omega
  exact haux hT.toFinset (fun r hr => hT.mem_toFinset.mp hr)

/-- **Corollary 1.5 (Self-contained Merel-free elliptic torsion reduction via the degree-4
Lattès map, §7.2).** -/
theorem cor_1_5_merel_free_elliptic_torsion_proved
    {K : Type*} [Field K] [DecidableEq K] (W : WeierstrassCurve K) [W.IsElliptic] (B : ℕ)
    (hLattes : ∀ ψ : ProjectiveEndo K 1 4, ψ.forms = lattesForms W →
      (PrePer ψ.toFun).Finite ∧ Set.ncard (PrePer ψ.toFun) ≤ B) :
    (AddCommGroup.torsion W.toAffine.Point : Set W.toAffine.Point).Finite ∧
    Set.ncard (AddCommGroup.torsion W.toAffine.Point : Set W.toAffine.Point) ≤ 2 * B := by
  rcases cor_1_5_lattes_morphism_and_semiconjugacy_proved.{_, 0} W with
    ⟨ψ, hforms, _, hfib, _, htors⟩
  rcases hLattes ψ hforms with ⟨hpre_fin, hpre_card⟩
  have hpreimg := finite_ncard_preimage_le (weierstrassXQuot W.toAffine) (PrePer ψ.toFun) 2
    hpre_fin (fun q _ => hfib q)
  have hsub : (AddCommGroup.torsion W.toAffine.Point : Set W.toAffine.Point) ⊆
      weierstrassXQuot W.toAffine ⁻¹' (PrePer ψ.toFun) := fun P hP => htors P hP
  refine ⟨hpreimg.1.subset hsub, ?_⟩
  have hle := Set.ncard_le_ncard hsub hpreimg.1
  calc
    Set.ncard (AddCommGroup.torsion W.toAffine.Point : Set W.toAffine.Point)
        ≤ Set.ncard (weierstrassXQuot W.toAffine ⁻¹' PrePer ψ.toFun) := hle
    _ ≤ (PrePer ψ.toFun).ncard * 2 := hpreimg.2
    _ ≤ B * 2 := Nat.mul_le_mul_right 2 hpre_card
    _ = 2 * B := Nat.mul_comm B 2

/-! ### Part 3: Theorems 1.3 & 1.4 (`B_pre` and `B_plane`) -/

private lemma preper_iterate {α : Type*} (f : α → α) (m : ℕ) {x : α} (hx : x ∈ PrePer f) :
    f^[m] x ∈ PrePer f := by
  have hsub : forwardOrbit f (f^[m] x) ⊆ forwardOrbit f x := by
    rintro _ ⟨k, rfl⟩
    exact ⟨k + m, Function.iterate_add_apply f k m x⟩
  exact hx.subset hsub

private lemma step_iter_maps {α : Type*} {t : ℕ} (f : α → α) (comp : Fin t → Set α)
    (step : Fin t → Fin t) (hstep : ∀ a x, x ∈ comp a → f x ∈ comp (step a))
    (m : ℕ) (a : Fin t) {x : α} (hx : x ∈ comp a) :
    f^[m] x ∈ comp (step^[m] a) := by
  induction m with
  | zero => simpa using hx
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact hstep _ _ ih

private lemma finite_ncard_biUnion_finset {α β : Type*} (s : Finset α) (F : α → Set β) (K : ℕ)
    (hF : ∀ a ∈ s, (F a).Finite ∧ Set.ncard (F a) ≤ K) :
    (⋃ a ∈ s, F a).Finite ∧ Set.ncard (⋃ a ∈ s, F a) ≤ s.card * K := by
  classical
  refine ⟨s.finite_toSet.biUnion fun a ha => (hF a ha).1, ?_⟩
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a u hau ih =>
    have hEq : (⋃ b ∈ insert a u, F b) = F a ∪ (⋃ b ∈ u, F b) := by
      ext x; simp
    rw [hEq, Finset.card_insert_of_notMem hau, Nat.add_mul, one_mul]
    have h1 := Set.ncard_union_le (F a) (⋃ b ∈ u, F b)
    have h2 := (hF a (Finset.mem_insert_self a u)).2
    have h3 := ih (fun b hb => hF b (Finset.mem_insert_of_mem hb))
    omega

/-- **Theorems 1.3 & 1.4 (Preperiodic boundedness off `f^{-b_*}(ℰ)` and `ℙ²` specialization,
deduced from `ComponentDecompositionData`, §7.2).** -/
theorem thm_1_3_and_1_4_preper_and_plane_bounds_proved
    {α : Type*} (f : α → α) (N d D bStar : ℕ) (B1 : ℕ → ℕ → ℕ)
    (_hN : 2 ≤ N) (_hd : 2 ≤ d) (_hb : 1 ≤ bStar)
    (G : ComponentDecompositionData f N d D bStar B1) :
    let Ehigh : Set α :=
      ⋃ (a : Fin G.t) (_ : 2 ≤ G.dim a ∧ ∃ ℓ, 1 ≤ ℓ ∧ ℓ ≤ bStar ∧ G.step^[ℓ] a = a),
        G.comp a
    ((PrePer f \ (f^[bStar] ⁻¹' Ehigh)).Finite ∧
      Set.ncard (PrePer f \ (f^[bStar] ⁻¹' Ehigh)) ≤ B_pre N d D bStar B1) ∧
    (N = 2 → Ehigh = ∅ ∧ (PrePer f).Finite ∧ Set.ncard (PrePer f) ≤ B_plane d D bStar B1) := by
  classical
  dsimp only
  set Ehigh : Set α :=
    ⋃ (a : Fin G.t) (_ : 2 ≤ G.dim a ∧ ∃ ℓ, 1 ≤ ℓ ∧ ℓ ≤ bStar ∧ G.step^[ℓ] a = a),
      G.comp a
  have hmain : (PrePer f \ (f^[bStar] ⁻¹' Ehigh)).Finite ∧
      Set.ncard (PrePer f \ (f^[bStar] ⁻¹' Ehigh)) ≤ B_pre N d D bStar B1 := by
    by_cases ht0 : G.t = 0
    · have hemp : PrePer f = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx
        have hx' := G.hPrePer_subset hx
        rw [Set.mem_iUnion] at hx'
        rcases hx' with ⟨a, _⟩
        exact absurd a.2 (by omega)
      rw [hemp, Set.empty_sdiff]
      exact ⟨Set.finite_empty, by simp⟩
    · have ht_pos : 1 ≤ G.t := by omega
      let Mbound : ℕ :=
        bStar ^ 2 + max 1 (max ((Finset.Icc 1 bStar).sup (fun ℓ => B1 (d ^ ℓ) D)) (2 * B1 4 D))
      let Slow : Finset (Fin G.t) :=
        Finset.univ.filter (fun a => G.dim a ≤ 1 ∧ ∃ ℓ, 1 ≤ ℓ ∧ ℓ ≤ bStar ∧ G.step^[ℓ] a = a)
      let T : Set α := ⋃ a ∈ Slow, (PrePer f ∩ G.comp a)
      have hSlow_bound : ∀ a ∈ Slow,
          (PrePer f ∩ G.comp a).Finite ∧ Set.ncard (PrePer f ∩ G.comp a) ≤ Mbound := by
        intro a ha
        simp only [Slow, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        rcases ha with ⟨hdim_le, ℓ, hℓ1, hℓb, hcyc⟩
        have hcases : G.dim a = 0 ∨ G.dim a = 1 := by omega
        rcases hcases with hd0 | hd1
        · rcases G.hDim0_card a hd0 with ⟨hfin0, hcard0⟩
          refine ⟨hfin0.subset Set.inter_subset_right, ?_⟩
          have h1 : 1 ≤ Mbound := by
            dsimp only [Mbound]
            have := le_max_left 1 (max ((Finset.Icc 1 bStar).sup (fun ℓ => B1 (d ^ ℓ) D)) (2 * B1 4 D))
            omega
          exact le_trans hcard0 h1
        · rcases G.hDim1_periodic_card a ℓ hd1 hℓ1 hℓb hcyc with ⟨hfin1, hcard1⟩
          refine ⟨hfin1, ?_⟩
          have hmem : ℓ ∈ Finset.Icc 1 bStar := Finset.mem_Icc.mpr ⟨hℓ1, hℓb⟩
          have hsup : B1 (d ^ ℓ) D ≤ (Finset.Icc 1 bStar).sup (fun ℓ => B1 (d ^ ℓ) D) :=
            Finset.le_sup (f := fun ℓ => B1 (d ^ ℓ) D) hmem
          have hmax : max (B1 (d ^ ℓ) D) (2 * B1 4 D) ≤
              max 1 (max ((Finset.Icc 1 bStar).sup (fun ℓ => B1 (d ^ ℓ) D)) (2 * B1 4 D)) := by
            refine le_trans ?_ (le_max_right 1 _)
            exact max_le_max hsup le_rfl
          dsimp only [Mbound]
          omega
      have hT := finite_ncard_biUnion_finset Slow (fun a => PrePer f ∩ G.comp a) Mbound hSlow_bound
      have hpreimg := finite_ncard_preimage_le (f^[bStar]) T (d ^ (N * bStar)) hT.1
        (fun q _ => G.hFiber_card q)
      have hsub : PrePer f \ (f^[bStar] ⁻¹' Ehigh) ⊆ f^[bStar] ⁻¹' T := by
        rintro x ⟨hx_pre, hx_not⟩
        have hx_mem := G.hPrePer_subset hx_pre
        rw [Set.mem_iUnion] at hx_mem
        rcases hx_mem with ⟨a0, ha0⟩
        have hfx_comp : f^[bStar] x ∈ G.comp (G.step^[bStar] a0) :=
          step_iter_maps f G.comp G.step G.hstep_maps bStar a0 ha0
        have hfx_pre : f^[bStar] x ∈ PrePer f := preper_iterate f bStar hx_pre
        set a : Fin G.t := G.step^[bStar] a0
        have hgraph := sec_7_2_functional_graph_cycles_and_rh_proved.{0}.1 ht_pos G.ht_le
          G.step G.dim G.hstep_dim
        rcases hgraph.1 a0 with ⟨ℓ, hℓ1, hℓt, hcyc⟩
        have hℓb : ℓ ≤ bStar := le_trans hℓt G.ht_le
        have hdim_le1 : G.dim a ≤ 1 := by
          by_contra hgt1
          have hge2 : 2 ≤ G.dim a := by omega
          apply hx_not
          change f^[bStar] x ∈ Ehigh
          rw [Set.mem_iUnion]
          refine ⟨a, ?_⟩
          rw [Set.mem_iUnion]
          exact ⟨⟨hge2, ℓ, hℓ1, hℓb, hcyc⟩, hfx_comp⟩
        have ha_slow : a ∈ Slow := by
          simp only [Slow, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hdim_le1, ℓ, hℓ1, hℓb, hcyc⟩
        change f^[bStar] x ∈ T
        exact Set.mem_biUnion ha_slow ⟨hfx_pre, hfx_comp⟩
      refine ⟨hpreimg.1.subset hsub, ?_⟩
      have hSlow_card : Slow.card ≤ bStar := by
        calc
          Slow.card ≤ (Finset.univ : Finset (Fin G.t)).card := Finset.card_filter_le _ _
          _ = G.t := Finset.card_fin G.t
          _ ≤ bStar := G.ht_le
      calc
        Set.ncard (PrePer f \ (f^[bStar] ⁻¹' Ehigh))
            ≤ Set.ncard (f^[bStar] ⁻¹' T) := Set.ncard_le_ncard hsub hpreimg.1
        _ ≤ T.ncard * d ^ (N * bStar) := hpreimg.2
        _ ≤ (Slow.card * Mbound) * d ^ (N * bStar) := Nat.mul_le_mul_right _ hT.2
        _ ≤ (bStar * Mbound) * d ^ (N * bStar) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hSlow_card)
        _ = bStar * d ^ (N * bStar) * Mbound := by ring
        _ = B_pre N d D bStar B1 := rfl
  refine ⟨hmain, fun hN2 => ?_⟩
  have hEempty : Ehigh = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    rw [Set.mem_iUnion] at hx
    rcases hx with ⟨a, hx⟩
    rw [Set.mem_iUnion] at hx
    rcases hx with ⟨⟨hge2, _⟩, _⟩
    have hlt := G.hdim_lt a
    omega
  refine ⟨hEempty, ?_⟩
  rw [hEempty, Set.preimage_empty, Set.sdiff_empty] at hmain
  rw [B_plane, ← hN2]
  exact hmain

end MortonSilvermanPlane.Proofs
