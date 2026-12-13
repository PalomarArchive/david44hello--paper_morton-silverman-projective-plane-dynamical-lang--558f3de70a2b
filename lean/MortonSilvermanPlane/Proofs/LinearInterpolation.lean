-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MortonSilvermanPlane.Defs.Basic
public import MortonSilvermanPlane.Proofs.BalancedFrames

import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Proofs: Degree-`2d` Linear Interpolation & Cramer Minor Bound (Proposition 5.2)

Proves:
* `prop_5_2_interp_system_uniqueness_proved`
* `prop_5_2_cramer_minor_height_bound_proved`
* `prop_5_2_high_invariant_block_proved`
-/

@[expose] public section

open scoped BigOperators Matrix
open MortonSilvermanPlane

namespace MortonSilvermanPlane.Proofs

/-! ### 1. Proposition 5.2, Step 1 — Interpolation System Uniqueness -/

private lemma finset_prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfgs : ∀ i ∈ s, f i ≤ g i := fun i hi => hfg i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hfga (ih hfs hfgs) (Finset.prod_nonneg hfs) (le_trans hfa hfga)

private lemma scale_hom_eval_homog {K : Type*} [Field K] {σ : Type*} {d : ℕ}
    (P : MvPolynomial σ K) (hP : P.IsHomogeneous d) :
    MvPolynomial.eval₂ (Polynomial.C.comp MvPolynomial.C)
      (fun i : σ => Polynomial.X * Polynomial.C (MvPolynomial.X i)) P =
      Polynomial.C P * Polynomial.X ^ d := by
  classical
  let φ : MvPolynomial σ K →+* Polynomial (MvPolynomial σ K) :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
      (fun i : σ => Polynomial.X * Polynomial.C (MvPolynomial.X i))
  change φ P = Polynomial.C P * Polynomial.X ^ d
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  have hdeg : ∑ i ∈ μ.support, μ i = d := by
    have h1 := hP (MvPolynomial.mem_support_iff.mp hμ)
    simpa [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, mul_one] using h1
  rw [MvPolynomial.monomial_eq, map_mul, map_mul, Finsupp.prod, map_prod, map_prod]
  simp only [φ, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, MvPolynomial.eval₂Hom_X',
    map_pow, mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  ring

private lemma homog_quotient_eq_C {K : Type*} [Field K] {σ : Type*} {d : ℕ}
    {q G H : MvPolynomial σ K} (hG : G.IsHomogeneous d) (hH : H.IsHomogeneous d)
    (hGne : G ≠ 0) (heq : H = q * G) :
    ∃ c : K, q = MvPolynomial.C c := by
  classical
  let φ : MvPolynomial σ K →+* Polynomial (MvPolynomial σ K) :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
      (fun i : σ => Polynomial.X * Polynomial.C (MvPolynomial.X i))
  have hφG : φ G = Polynomial.C G * Polynomial.X ^ d := scale_hom_eval_homog G hG
  have hφH : φ H = Polynomial.C H * Polynomial.X ^ d := scale_hom_eval_homog H hH
  have hmul : φ q * Polynomial.C G = Polynomial.C H := by
    have h1 : (φ q * Polynomial.C G) * Polynomial.X ^ d = Polynomial.C H * Polynomial.X ^ d := by
      calc
        (φ q * Polynomial.C G) * Polynomial.X ^ d = φ q * (Polynomial.C G * Polynomial.X ^ d) := by ring
        _ = φ q * φ G := by rw [hφG]
        _ = φ (q * G) := (map_mul φ q G).symm
        _ = φ H := by rw [← heq]
        _ = Polynomial.C H * Polynomial.X ^ d := hφH
    exact mul_right_cancel₀ (pow_ne_zero d Polynomial.X_ne_zero) h1
  -- Evaluate φ q at X = 0 to recover the constant term, and show every coeff of degree ≥ 1 is 0
  have hcoeff0 : ∀ k : ℕ, 1 ≤ k → (φ q).coeff k = 0 := by
    intro k hk
    have h1 := congrArg (fun p : Polynomial (MvPolynomial σ K) => p.coeff k) hmul
    rw [Polynomial.coeff_mul_C, Polynomial.coeff_C_of_ne_zero (by omega)] at h1
    exact (mul_eq_zero.mp h1).resolve_right hGne
  have hφq_eq : φ q = Polynomial.C ((φ q).coeff 0) := by
    ext k
    by_cases hk : k = 0
    · subst hk; simp
    · rw [hcoeff0 k (Nat.pos_of_ne_zero hk), Polynomial.coeff_C_of_ne_zero hk]
  have hEval1 : ∀ P : MvPolynomial σ K, (φ P).eval 1 = P := by
    intro P
    conv_lhs => rw [P.as_sum]
    conv_rhs => rw [P.as_sum]
    rw [map_sum, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [MvPolynomial.monomial_eq, map_mul, Polynomial.eval_mul, Finsupp.prod, map_prod]
    simp only [φ, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, Polynomial.eval_C,
      map_pow, MvPolynomial.eval₂Hom_X', Polynomial.eval_prod,
      Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_X, one_mul]
  have hEval0 : ∀ P : MvPolynomial σ K, (φ P).coeff 0 = MvPolynomial.C (P.coeff 0) := by
    intro P
    conv_lhs => rw [P.as_sum]
    rw [map_sum, Polynomial.finsetSum_coeff]
    have hsum : ∑ μ ∈ P.support, (φ (MvPolynomial.monomial μ (P.coeff μ))).coeff 0 =
        ∑ μ ∈ P.support, if μ = 0 then MvPolynomial.C (P.coeff μ) else 0 := by
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
      simp only [φ, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
        map_pow, MvPolynomial.eval₂Hom_X', mul_pow, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum]
      let Cpoly : MvPolynomial σ K →+* Polynomial (MvPolynomial σ K) := Polynomial.C
      have hprodC : (∏ i ∈ μ.support, Cpoly (MvPolynomial.X i) ^ μ i) =
          Cpoly (∏ i ∈ μ.support, MvPolynomial.X i ^ μ i) := by
        rw [map_prod Cpoly]
        exact Finset.prod_congr rfl fun i _ => (map_pow Cpoly _ _).symm
      have hrew : Cpoly (MvPolynomial.C (P.coeff μ)) *
          ((Polynomial.X (R := MvPolynomial σ K)) ^ (∑ i ∈ μ.support, μ i) * ∏ i ∈ μ.support, Cpoly (MvPolynomial.X i) ^ μ i) =
          Cpoly (MvPolynomial.C (P.coeff μ) * ∏ i ∈ μ.support, MvPolynomial.X i ^ μ i) *
            (Polynomial.X (R := MvPolynomial σ K)) ^ (∑ i ∈ μ.support, μ i) := by
        rw [hprodC, map_mul Cpoly]
        ring
      rw [hrew]
      by_cases hμ : μ = 0
      · subst hμ; simp [Cpoly]
      · have hpos : 0 < ∑ i ∈ μ.support, μ i := by
          obtain ⟨i, hi⟩ : ∃ i, μ i ≠ 0 := by
            by_contra hall
            apply hμ
            ext i
            by_contra hi
            exact hall ⟨i, hi⟩
          have hmem : i ∈ μ.support := Finsupp.mem_support_iff.mpr hi
          have hle := Finset.single_le_sum (f := fun j => μ j) (fun _ _ => Nat.zero_le _) hmem
          have : 0 < μ i := Nat.pos_of_ne_zero hi
          omega
        dsimp only [Cpoly]
        rw [ite_eq_right hμ, Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]
    rw [hsum, Finset.sum_ite_eq']
    split_ifs with h0
    · rfl
    · rw [MvPolynomial.notMem_support_iff.mp h0, map_zero]
  refine ⟨q.coeff 0, ?_⟩
  have h1 := hEval1 q
  rw [hφq_eq, Polynomial.eval_C, hEval0 q] at h1
  exact h1.symm

theorem prop_5_2_interp_system_uniqueness_proved
    {K : Type*} [Field K] {N d : ℕ} (_hN : 1 ≤ N) (_hd : 1 ≤ d)
    (G : HomogMap K N) (hG_deg : G.IsHomogeneousOfDeg d)
    (hG_ne : ∀ i, G i ≠ 0)
    (hG_coprime : ∀ p : MvPolynomial (Fin (N + 1)) K, (∀ i, p ∣ G i) → IsUnit p)
    (S : Set (Fin (N + 1) → K)) (hS : IsBDenseOver K K (2 * d) S)
    (H : HomogMap K N) (hH_deg : H.IsHomogeneousOfDeg d)
    (hSys : ∀ u ∈ S, ∀ i j : Fin (N + 1),
      MvPolynomial.eval u (G i) * MvPolynomial.eval u (H j) -
        MvPolynomial.eval u (G j) * MvPolynomial.eval u (H i) = 0) :
    ∃ c : K, ∀ i : Fin (N + 1), H i = MvPolynomial.C c * G i := by
  -- Step 1: Cross-products vanish identically by 2d-density of S
  have hcross : ∀ i j : Fin (N + 1), G i * H j = G j * H i := by
    intro i j
    by_contra hne
    have hPne : G i * H j - G j * H i ≠ 0 := sub_ne_zero.mpr hne
    have hPdeg : (G i * H j - G j * H i).IsHomogeneous (2 * d) := by
      have h1 : (G i * H j).IsHomogeneous (d + d) := (hG_deg i).mul (hH_deg j)
      have h2 : (G j * H i).IsHomogeneous (d + d) := (hG_deg j).mul (hH_deg i)
      rw [show 2 * d = d + d by omega]
      exact h1.sub h2
    rcases hS (G i * H j - G j * H i) hPne ⟨2 * d, le_rfl, hPdeg⟩ with ⟨u, huS, huNe⟩
    apply huNe
    simpa [map_sub, map_mul] using hSys u huS i j
  -- Step 2: Case split on H 0 = 0
  let i0 : Fin (N + 1) := 0
  by_cases hH0 : H i0 = 0
  · refine ⟨0, fun j => ?_⟩
    have h1 := hcross i0 j
    rw [hH0, mul_zero] at h1
    have hHj : H j = 0 := (mul_eq_zero.mp h1).resolve_left (hG_ne i0)
    simp [hHj]
  · -- Step 3: Pure WfDvdMonoid / UFD cancellation (no NormalizationMonoid needed)
    let R := MvPolynomial (Fin (N + 1)) K
    have hReduce : ∀ B : R, B ≠ 0 →
        ∀ A : R, (∀ j : Fin (N + 1), B * H j = A * G j) →
          ∃ B' A' : R, B' ≠ 0 ∧ (∀ j : Fin (N + 1), B' * H j = A' * G j) ∧
            ∀ p : R, Irreducible p → p ∣ B' → ¬ p ∣ A' := by
      intro B
      refine (wellFounded_dvdNotUnit (α := R)).induction
        (C := fun B : R => B ≠ 0 → ∀ A : R, (∀ j : Fin (N + 1), B * H j = A * G j) →
          ∃ B' A' : R, B' ≠ 0 ∧ (∀ j : Fin (N + 1), B' * H j = A' * G j) ∧
            ∀ p : R, Irreducible p → p ∣ B' → ¬ p ∣ A') B fun B ih => ?_
      intro hBne A hEq
      by_cases hcomm : ∃ p : R, Irreducible p ∧ p ∣ B ∧ p ∣ A
      · rcases hcomm with ⟨p, hpIrr, ⟨B', rfl⟩, ⟨A', rfl⟩⟩
        have hpne : p ≠ 0 := hpIrr.ne_zero
        have hB'ne : B' ≠ 0 := right_ne_zero_of_mul hBne
        have hlt : DvdNotUnit B' (p * B') := ⟨hB'ne, p, hpIrr.not_isUnit, mul_comm p B'⟩
        have hEq' : ∀ j : Fin (N + 1), B' * H j = A' * G j := fun j => by
          have h1 := hEq j
          have h2 : p * (B' * H j) = p * (A' * G j) := by
            calc
              p * (B' * H j) = (p * B') * H j := by ring
              _ = (p * A') * G j := h1
              _ = p * (A' * G j) := by ring
          exact mul_left_cancel₀ hpne h2
        exact ih B' hlt hB'ne A' hEq'
      · push Not at hcomm
        exact ⟨B, A, hBne, hEq, hcomm⟩
    rcases hReduce (G i0) (hG_ne i0) (H i0) (fun j => by rw [hcross i0 j, mul_comm]) with
      ⟨B, A, hBne, hBeq, hRelPrime⟩
    have hB_unit : IsUnit B := by
      by_contra hnot
      rcases WfDvdMonoid.exists_irreducible_factor hnot hBne with ⟨p, hpIrr, hpB⟩
      have hpPrime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hpIrr
      have hpNotA : ¬ p ∣ A := hRelPrime p hpIrr hpB
      have hpG : ∀ j : Fin (N + 1), p ∣ G j := by
        intro j
        have hdvd : p ∣ A * G j := by
          rw [← hBeq j]
          exact dvd_mul_of_dvd_left hpB (H j)
        exact (hpPrime.dvd_or_dvd hdvd).resolve_left hpNotA
      exact hpIrr.not_isUnit (hG_coprime p hpG)
    rcases hB_unit with ⟨uB, huB⟩
    let q : R := (↑uB⁻¹ : R) * A
    have hHq : ∀ j : Fin (N + 1), H j = q * G j := by
      intro j
      have h1 := hBeq j
      rw [← huB] at h1
      calc
        H j = (↑uB⁻¹ : R) * ((uB : R) * H j) := by simp [← mul_assoc]
        _ = (↑uB⁻¹ : R) * (A * G j) := by rw [h1]
        _ = q * G j := by dsimp [q]; ring
    rcases homog_quotient_eq_C (hG_deg i0) (hH_deg i0) (hG_ne i0) (hHq i0) with ⟨c, hc⟩
    exact ⟨c, fun j => by rw [hHq j, hc]⟩

/-! ### 2. Proposition 5.2, Step 2 — Cramer Maximal-Minor Kernel & Height Bound -/

private lemma maximalMinors_dot_eq_zero {R : Type*} [CommRing R] {q : ℕ} (hq : 2 ≤ q)
    (A : Matrix (Fin (q - 1)) (Fin q) R) (t : Fin (q - 1)) :
    ∑ j : Fin q, A t j * maximalMinors A j = 0 := by
  let q' := q - 1
  have hqq : q = q' + 1 := by omega
  let e : Fin (q' + 1) ≃ Fin q := finCongr hqq.symm
  let B : Matrix (Fin (q' + 1)) (Fin (q' + 1)) R :=
    Matrix.of fun r c => Fin.cases (A t (e c)) (fun r' => A r' (e c)) r
  have hBdet : B.det = 0 := by
    refine Matrix.det_zero_of_row_eq (Fin.succ_ne_zero t).symm ?_
    ext c
    simp [B]
  rw [Matrix.det_succ_row_zero B] at hBdet
  have hsum : ∑ ℓ : Fin (q' + 1),
      (-1 : R) ^ ℓ.1 * B 0 ℓ * (B.submatrix Fin.succ ℓ.succAbove).det =
      ∑ j : Fin q, A t j * maximalMinors A j := by
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    have hB0 : B 0 ℓ = A t (e ℓ) := by simp [B]
    have hM : maximalMinors A (e ℓ) =
        (-1 : R) ^ ℓ.1 * (B.submatrix Fin.succ ℓ.succAbove).det := by
      unfold maximalMinors
      rw [dite_eq_left (show 1 ≤ q by omega)]
      simp only [e, finCongr_apply, Fin.val_cast]
      congr 2
    rw [hB0, hM]
    ring
  rw [← hsum, hBdet]

private lemma nonarch_finset_sum_le {K : Type*} [Field K] {ι : Type*}
    {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    (s : Finset ι) (f : ι → K) (B : ℝ) (hB : 0 ≤ B) (hf : ∀ i ∈ s, v (f i) ≤ B) :
    v (∑ i ∈ s, f i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine le_trans (hv (f a) (∑ i ∈ s, f i)) (max_le ?_ ?_)
    · exact hf a (Finset.mem_insert_self a s)
    · exact ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma absVal_det_le_arch {K : Type*} [Field K] {m : ℕ}
    (v : AbsoluteValue K ℝ) (M : Matrix (Fin m) (Fin m) K) (bound : Fin m → ℝ)
    (hbound : ∀ r c, v (M r c) ≤ bound r) :
    v M.det ≤ (m.factorial : ℝ) * ∏ r : Fin m, bound r := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  calc
    v (∑ σ : Equiv.Perm (Fin m), Equiv.Perm.sign σ • ∏ r : Fin m, M.transpose (σ r) r)
        ≤ ∑ σ : Equiv.Perm (Fin m), v (Equiv.Perm.sign σ • ∏ r : Fin m, M.transpose (σ r) r) :=
          v.sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin m), ∏ r : Fin m, bound r := by
          refine Finset.sum_le_sum fun σ _ => ?_
          have hsign : v (Equiv.Perm.sign σ • ∏ r : Fin m, M.transpose (σ r) r) =
              v (∏ r : Fin m, M r (σ r)) := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hneg
            · simp [h1, Matrix.transpose_apply]
            · simp [hneg, Matrix.transpose_apply]
          rw [hsign, map_prod]
          exact finset_prod_le_prod_nonneg Finset.univ _ _ (fun r _ => apply_nonneg v _)
            (fun r _ => hbound r (σ r))
    _ = (m.factorial : ℝ) * ∏ r : Fin m, bound r := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

private lemma absVal_det_le_nonarch {K : Type*} [Field K] {m : ℕ}
    {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    (M : Matrix (Fin m) (Fin m) K) (bound : Fin m → ℝ)
    (hbound : ∀ r c, v (M r c) ≤ bound r) :
    v M.det ≤ ∏ r : Fin m, bound r := by
  have hBnn : 0 ≤ ∏ r : Fin m, bound r := by
    refine Finset.prod_nonneg fun r _ => ?_
    exact le_trans (apply_nonneg v (M r r)) (hbound r r)
  rw [← Matrix.det_transpose, Matrix.det_apply]
  refine nonarch_finset_sum_le hv Finset.univ _ (∏ r : Fin m, bound r) hBnn fun σ _ => ?_
  have hsign : v (Equiv.Perm.sign σ • ∏ r : Fin m, M.transpose (σ r) r) =
      v (∏ r : Fin m, M r (σ r)) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hneg
    · simp [h1, Matrix.transpose_apply]
    · simp [hneg, Matrix.transpose_apply]
  rw [hsign, map_prod]
  exact finset_prod_le_prod_nonneg Finset.univ _ _ (fun r _ => apply_nonneg v _)
    (fun r _ => hbound r (σ r))

theorem prop_5_2_cramer_minor_height_bound_proved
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
        Real.log ((q - 1).factorial : ℝ) := by
  refine ⟨maximalMinors_dot_eq_zero hq A, ?_⟩
  have hw_pos : (0 : ℝ) < (Height.totalWeight K : ℝ) := Nat.cast_pos.mpr hw
  have _ : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  by_cases hΔ : maximalMinors A = 0
  · rw [hΔ]
    unfold absLogHeightTuple
    rw [Height.logHeight_zero, zero_div]
    have hsum_nn : 0 ≤ ∑ t : Fin (q - 1),
        (Height.logHeight (y t) / (Height.totalWeight K : ℝ) +
          (d : ℝ) * (Height.logHeight (u t) / (Height.totalWeight K : ℝ))) := by
      refine Finset.sum_nonneg fun t _ => add_nonneg
        (div_nonneg (Height.logHeight_nonneg _) (le_of_lt hw_pos))
        (mul_nonneg (Nat.cast_nonneg d) (div_nonneg (Height.logHeight_nonneg _) (le_of_lt hw_pos)))
    have hfac_nn : 0 ≤ Real.log ((q - 1).factorial : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.factorial_pos (q - 1))
    linarith
  · let Bv : AbsoluteValue K ℝ → Fin (q - 1) → ℝ :=
      fun v t => (⨆ i : Fin (N + 1), v (y t i)) * (⨆ i : Fin (N + 1), v (u t i)) ^ d
    have hBv_nn : ∀ v t, 0 ≤ Bv v t := fun v t => by
      have hy0 : 0 ≤ ⨆ i : Fin (N + 1), v (y t i) :=
        le_trans (apply_nonneg v (y t 0)) (le_ciSup (Finite.bddAbove_range (fun i => v (y t i))) 0)
      have hu0 : 0 ≤ ⨆ i : Fin (N + 1), v (u t i) :=
        le_trans (apply_nonneg v (u t 0)) (le_ciSup (Finite.bddAbove_range (fun i => v (u t i))) 0)
      exact mul_nonneg hy0 (pow_nonneg hu0 d)
    have hArch_iSup : ∀ v ∈ Height.AdmissibleAbsValues.archAbsVal (K := K),
        (⨆ ℓ : Fin q, v (maximalMinors A ℓ)) ≤ ((q - 1).factorial : ℝ) * ∏ t : Fin (q - 1), Bv v t := by
      intro v hv
      refine ciSup_le fun ℓ => ?_
      unfold maximalMinors
      rw [dite_eq_left (show 1 ≤ q by omega), map_mul]
      have hsign : v ((-1 : K) ^ ℓ.1) = 1 := by simp [map_pow]
      rw [hsign, one_mul]
      refine absVal_det_le_arch v _ (Bv v) fun r c => ?_
      simp only [Matrix.of_apply]
      exact le_trans (le_ciSup (Finite.bddAbove_range (fun j : Fin q => v (A r j))) _) (hArch v hv r)
    have hNonarch_iSup : ∀ v ∈ Height.AdmissibleAbsValues.nonarchAbsVal (K := K),
        (⨆ ℓ : Fin q, v (maximalMinors A ℓ)) ≤ ∏ t : Fin (q - 1), Bv v t := by
      intro v hv
      have hna : IsNonarchimedean v := Height.AdmissibleAbsValues.isNonarchimedean v hv
      refine ciSup_le fun ℓ => ?_
      unfold maximalMinors
      rw [dite_eq_left (show 1 ≤ q by omega), map_mul]
      have hsign : v ((-1 : K) ^ ℓ.1) = 1 := by simp [map_pow]
      rw [hsign, one_mul]
      refine absVal_det_le_nonarch hna _ (Bv v) fun r c => ?_
      simp only [Matrix.of_apply]
      exact le_trans (le_ciSup (Finite.bddAbove_range (fun j : Fin q => v (A r j))) _) (hNonarch v hv r)
    have hsupp_iSup : ∀ {ι : Type} [Finite ι] {x : ι → K}, x ≠ 0 →
        (Function.mulSupport fun v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K) =>
          ⨆ i : ι, v.1 (x i)).Finite := by
      intro ι _ x hx
      have _ : Fintype ι := Fintype.ofFinite ι
      obtain ⟨j0, hj0⟩ : ∃ j, x j ≠ 0 := Function.ne_iff.mp hx
      have _ : Nonempty ι := ⟨j0⟩
      have hfin : (⋃ i : {j : ι // x j ≠ 0},
          Function.mulSupport fun v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K) => v.1 (x i.1)).Finite :=
        Set.finite_iUnion fun i => Height.AdmissibleAbsValues.hasFiniteMulSupport (K := K) i.2
      refine hfin.subset ?_
      intro v hv
      simp only [Function.mem_mulSupport] at hv
      by_contra hnot
      apply hv
      refine le_antisymm ?_ ?_
      · refine ciSup_le fun i => ?_
        by_cases hi : x i = 0
        · simp [hi]
        · have h1 : v.1 (x i) = 1 := by
            by_contra hne
            exact hnot (Set.mem_iUnion.mpr ⟨⟨i, hi⟩, hne⟩)
          exact le_of_eq h1
      · have h1 : v.1 (x j0) = 1 := by
          by_contra hne
          exact hnot (Set.mem_iUnion.mpr ⟨⟨j0, hj0⟩, hne⟩)
        rw [← h1]
        exact le_ciSup (Finite.bddAbove_range (fun i => v.1 (x i))) j0
    have hmul : Height.mulHeight (maximalMinors A) ≤
        ((q - 1).factorial : ℝ) ^ Height.totalWeight K *
          ∏ t : Fin (q - 1), (Height.mulHeight (y t) * Height.mulHeight (u t) ^ d) := by
      rw [Height.mulHeight_eq hΔ]
      have hsuppB : ∀ t : Fin (q - 1),
          (Function.mulSupport fun v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K) =>
            Bv v.1 t).Finite := by
        intro t
        have hsy := hsupp_iSup (hy t)
        have hsu := hsupp_iSup (hu t)
        refine (hsy.union hsu).subset ?_
        intro v hv
        simp only [Function.mem_mulSupport, Bv] at hv
        by_contra hnot
        simp only [Set.mem_union, Function.mem_mulSupport, not_or, not_not] at hnot
        exact hv (by simp [hnot.1, hnot.2])
      have hRHS_prod :
          ∏ t : Fin (q - 1), (Height.mulHeight (y t) * Height.mulHeight (u t) ^ d) =
            (Height.AdmissibleAbsValues.archAbsVal (K := K) |>.map (fun v => ∏ t : Fin (q - 1), Bv v t)).prod *
            ∏ᶠ v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K),
              ∏ t : Fin (q - 1), Bv v.1 t := by
        have hEach : ∀ t : Fin (q - 1),
            Height.mulHeight (y t) * Height.mulHeight (u t) ^ d =
              (Height.AdmissibleAbsValues.archAbsVal (K := K) |>.map (fun v => Bv v t)).prod *
              ∏ᶠ v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K), Bv v.1 t := by
          intro t
          rw [Height.mulHeight_eq (hy t), Height.mulHeight_eq (hu t), mul_pow, mul_mul_mul_comm]
          congr 1
          · rw [← Multiset.prod_map_pow, ← Multiset.prod_map_mul]
          · have hsu : (Function.mulSupport fun v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K) =>
                (⨆ i : Fin (N + 1), v.1 (u t i)) ^ d).Finite := by
              refine (hsupp_iSup (hu t)).subset ?_
              intro v hv
              simp only [Function.mem_mulSupport] at hv ⊢
              intro h1; apply hv; simp [h1]
            have hsy := hsupp_iSup (hy t)
            rw [finprod_pow (hsupp_iSup (hu t)), ← finprod_mul_distrib hsy hsu]
        simp_rw [hEach, Finset.prod_mul_distrib]
        congr 1
        · induction (Height.AdmissibleAbsValues.archAbsVal (K := K)) using Multiset.induction_on with
          | empty => simp
          | cons v s ih =>
            simp only [Multiset.map_cons, Multiset.prod_cons, Finset.prod_mul_distrib, ih]
        · exact (finprod_prod_comm _ _ (fun t _ => hsuppB t)).symm
      rw [hRHS_prod, ← mul_assoc]
      refine mul_le_mul ?_ ?_ ?_ ?_
      · have hconst : ((q - 1).factorial : ℝ) ^ Height.totalWeight K *
            (Height.AdmissibleAbsValues.archAbsVal (K := K) |>.map (fun v => ∏ t, Bv v t)).prod =
            (Height.AdmissibleAbsValues.archAbsVal (K := K) |>.map
              (fun v => ((q - 1).factorial : ℝ) * ∏ t, Bv v t)).prod := by
          rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, Height.totalWeight]
        rw [hconst]
        refine Multiset.prod_map_le_prod_map₀ _ _ (fun v _ => ?_) (fun v hv => hArch_iSup v hv)
        exact le_trans (apply_nonneg v (maximalMinors A ⟨0, by omega⟩))
          (le_ciSup (Finite.bddAbove_range (fun ℓ : Fin q => v (maximalMinors A ℓ))) ⟨0, by omega⟩)
      · have hsuppΔ := hsupp_iSup hΔ
        have hsuppRHS : (Function.mulSupport fun v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K) =>
            ∏ t : Fin (q - 1), Bv v.1 t).Finite := by
          have hall : (⋃ t : Fin (q - 1),
              Function.mulSupport fun v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K) =>
                Bv v.1 t).Finite := Set.finite_iUnion hsuppB
          refine hall.subset ?_
          intro v hv
          simp only [Function.mem_mulSupport] at hv
          by_contra hnot
          apply hv
          refine Finset.prod_eq_one fun t _ => ?_
          by_contra hne
          exact hnot (Set.mem_iUnion.mpr ⟨t, hne⟩)
        refine finprod_le_finprod₀ hsuppΔ (fun v => ?_) hsuppRHS (fun v => hNonarch_iSup v.1 v.2)
        exact le_trans (apply_nonneg v.1 (maximalMinors A ⟨0, by omega⟩))
          (le_ciSup (Finite.bddAbove_range (fun ℓ : Fin q => v.1 (maximalMinors A ℓ))) ⟨0, by omega⟩)
      · refine finprod_nonneg fun v => ?_
        exact le_trans (apply_nonneg v.1 (maximalMinors A ⟨0, by omega⟩))
          (le_ciSup (Finite.bddAbove_range (fun ℓ : Fin q => v.1 (maximalMinors A ℓ))) ⟨0, by omega⟩)
      · refine mul_nonneg (by positivity) ?_
        refine Multiset.prod_nonneg fun r hr => ?_
        rcases Multiset.mem_map.mp hr with ⟨v, _, rfl⟩
        exact Finset.prod_nonneg fun t _ => hBv_nn v t
    have hlog : Height.logHeight (maximalMinors A) ≤
        (Height.totalWeight K : ℝ) * Real.log ((q - 1).factorial : ℝ) +
          ∑ t : Fin (q - 1), (Height.logHeight (y t) + (d : ℝ) * Height.logHeight (u t)) := by
      have hpos1 : 0 < ((q - 1).factorial : ℝ) ^ Height.totalWeight K := by positivity
      have hpos2 : 0 < ∏ t : Fin (q - 1), (Height.mulHeight (y t) * Height.mulHeight (u t) ^ d) :=
        Finset.prod_pos fun t _ => mul_pos (Height.mulHeight_pos _) (pow_pos (Height.mulHeight_pos _) d)
      have hle := Real.log_le_log (Height.mulHeight_pos _) hmul
      rw [← Height.logHeight_eq_log_mulHeight, Real.log_mul (ne_of_gt hpos1) (ne_of_gt hpos2),
        Real.log_pow, Real.log_prod (fun t _ => ne_of_gt (mul_pos (Height.mulHeight_pos _)
          (pow_pos (Height.mulHeight_pos _) d)))] at hle
      have hsum : ∑ t : Fin (q - 1), Real.log (Height.mulHeight (y t) * Height.mulHeight (u t) ^ d) =
          ∑ t : Fin (q - 1), (Height.logHeight (y t) + (d : ℝ) * Height.logHeight (u t)) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Real.log_mul (Height.mulHeight_ne_zero _) (pow_ne_zero d (Height.mulHeight_ne_zero _)),
          Real.log_pow, Height.logHeight_eq_log_mulHeight, Height.logHeight_eq_log_mulHeight]
      linarith
    have hdiv := div_le_div_of_nonneg_right hlog (le_of_lt hw_pos)
    unfold absLogHeightTuple
    rw [add_div, mul_div_cancel_left₀ _ (ne_of_gt hw_pos), Finset.sum_div] at hdiv
    have hsum_div : ∑ t : Fin (q - 1),
        (Height.logHeight (y t) + (d : ℝ) * Height.logHeight (u t)) / (Height.totalWeight K : ℝ) =
        ∑ t : Fin (q - 1),
          (Height.logHeight (y t) / (Height.totalWeight K : ℝ) +
            (d : ℝ) * (Height.logHeight (u t) / (Height.totalWeight K : ℝ))) := by
      refine Finset.sum_congr rfl fun t _ => by ring
    linarith

/-! ### 3. Proposition 5.2, Full Height Contradiction Step -/

theorem prop_5_2_high_invariant_block_proved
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
      (interpEta N d : ℝ) * M ≤ absLogHeightTuple (balancedTuple V w x) := by
  by_contra hall
  push Not at hall
  have hlt_p : ∀ t, absLogHeightTuple (balancedTuple V w (pts t)) < (interpEta N d : ℝ) * M :=
    fun t => hall t (pts t) (Or.inl rfl)
  have hlt_fp : ∀ t, absLogHeightTuple (balancedTuple V w (f.forms.evalVec (pts t))) <
      (interpEta N d : ℝ) * M :=
    fun t => hall t (f.forms.evalVec (pts t)) (Or.inr rfl)
  have hq_ge2 : 2 ≤ coeffSpaceDim N d := by
    unfold coeffSpaceDim homogDim
    have hch : 1 ≤ (N + d).choose N := Nat.choose_pos (by omega)
    nlinarith
  have hq_sub_pos : (0 : ℝ) < ((coeffSpaceDim N d - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < coeffSpaceDim N d - 1 by omega)
  have hn_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hL51 := lem_5_1_2_frame_projectivity_and_height_proved (by omega : 2 ≤ N + 1) V w hframe
  have hγ_lt_p : ∀ t, absLogHeightTuple (γUnit.1 *ᵥ pts t) <
      (interpEta N d : ℝ) * M / ((N + 1 : ℕ) : ℝ) := by
    intro t
    have heq := (hL51.2.2.2 (pts t) (hEbal_p t)).2.2
    rw [← hγ] at heq
    have h1 := hlt_p t
    rw [heq] at h1
    exact (lt_div_iff₀ hn_pos).mpr (by linarith)
  have hγ_lt_fp : ∀ t, absLogHeightTuple (γUnit.1 *ᵥ f.forms.evalVec (pts t)) <
      (interpEta N d : ℝ) * M / ((N + 1 : ℕ) : ℝ) := by
    intro t
    have heq := (hL51.2.2.2 (f.forms.evalVec (pts t)) (hEbal_fp t)).2.2
    rw [← hγ] at heq
    have h1 := hlt_fp t
    rw [heq] at h1
    exact (lt_div_iff₀ hn_pos).mpr (by linarith)
  have hγ_ne : ∀ v : Fin (N + 1) → K, v ≠ 0 → γUnit.1 *ᵥ v ≠ 0 := by
    intro v hv h0
    apply hv
    have h1 := congrArg (fun u => γUnit.2 *ᵥ u) h0
    rwa [Matrix.mulVec_mulVec, γUnit.inv_val, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
  have hCramer := (prop_5_2_cramer_minor_height_bound_proved hw hq_ge2 A
      (fun t => γUnit.1 *ᵥ pts t) (fun t => γUnit.1 *ᵥ f.forms.evalVec (pts t))
      (fun t => hγ_ne _ (hpts_ne t))
      (fun t => hγ_ne _ (f.noCommonZero _ (hpts_ne t)))
      hArch hNonarch).2
  have hMinor_eq : absLogHeightTuple (maximalMinors A) = coeffHeight d (f.forms.conj γUnit) := by
    rcases hMinor_prop with ⟨c, e, hcne, hmeq⟩
    have hfun : maximalMinors A = c • (((f.forms.conj γUnit).coeffVec d) ∘ e) := by
      funext j; exact hmeq j
    unfold coeffHeight absLogHeightTuple
    rw [hfun, Height.logHeight_smul_eq_logHeight _ hcne, Height.logHeight_comp_equiv e]
  rw [hMinor_eq] at hCramer
  have hNonempty : (Finset.univ : Finset (Fin (coeffSpaceDim N d - 1))).Nonempty := by
    have : 0 < coeffSpaceDim N d - 1 := by omega
    exact ⟨⟨0, this⟩, Finset.mem_univ _⟩
  have hSum_lt :
      (∑ t : Fin (coeffSpaceDim N d - 1),
        (absLogHeightTuple (γUnit.1 *ᵥ f.forms.evalVec (pts t)) +
          (d : ℝ) * absLogHeightTuple (γUnit.1 *ᵥ pts t))) <
      ((coeffSpaceDim N d - 1 : ℕ) : ℝ) * ((d : ℝ) + 1) *
        ((interpEta N d : ℝ) * M / ((N + 1 : ℕ) : ℝ)) := by
    have hterm : ∀ t : Fin (coeffSpaceDim N d - 1),
        absLogHeightTuple (γUnit.1 *ᵥ f.forms.evalVec (pts t)) +
          (d : ℝ) * absLogHeightTuple (γUnit.1 *ᵥ pts t) <
        ((d : ℝ) + 1) * ((interpEta N d : ℝ) * M / ((N + 1 : ℕ) : ℝ)) := by
      intro t
      have h1 := hγ_lt_fp t
      have h2 := hγ_lt_p t
      have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
      nlinarith
    calc
      ∑ t : Fin (coeffSpaceDim N d - 1),
          (absLogHeightTuple (γUnit.1 *ᵥ f.forms.evalVec (pts t)) +
            (d : ℝ) * absLogHeightTuple (γUnit.1 *ᵥ pts t))
          < ∑ _t : Fin (coeffSpaceDim N d - 1),
              ((d : ℝ) + 1) * ((interpEta N d : ℝ) * M / ((N + 1 : ℕ) : ℝ)) :=
            Finset.sum_lt_sum_of_nonempty hNonempty (fun t _ => hterm t)
      _ = ((coeffSpaceDim N d - 1 : ℕ) : ℝ) * ((d : ℝ) + 1) *
            ((interpEta N d : ℝ) * M / ((N + 1 : ℕ) : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  have hHalf : ((coeffSpaceDim N d - 1 : ℕ) : ℝ) * ((d : ℝ) + 1) *
      ((interpEta N d : ℝ) * M / ((N + 1 : ℕ) : ℝ)) = M / 2 := by
    have hη : (interpEta N d : ℝ) =
        ((N + 1 : ℕ) : ℝ) / (2 * ((coeffSpaceDim N d - 1 : ℕ) : ℝ) * ((d : ℝ) + 1)) := by
      unfold interpEta
      push_cast
      ring
    rw [hη]
    have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
    have hq1 : ((coeffSpaceDim N d - 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hq_sub_pos
    have hn1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hn_pos
    field_simp [hd1, hq1, hn1]
  have hM_lt : M < 2 + 2 * Real.log ((coeffSpaceDim N d - 1).factorial : ℝ) := by linarith
  have hceil : Real.log ((coeffSpaceDim N d - 1).factorial : ℝ) ≤
      (Nat.ceil (Real.log ((coeffSpaceDim N d - 1).factorial : ℝ)) : ℝ) :=
    Nat.le_ceil _
  have hM_le_interp : 2 + 2 * Real.log ((coeffSpaceDim N d - 1).factorial : ℝ) ≤
      (interpM N d : ℝ) := by
    unfold interpM
    push_cast
    linarith
  linarith

end MortonSilvermanPlane.Proofs
