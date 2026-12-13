-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MortonSilvermanPlane.Defs.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Order.Basic

/-!
# Proofs: Call–Silverman Canonical Height & Section 2 Preliminaries (Lemmas 2.1–2.3)

Proves:
* `call_silverman_canonical_height_proved`
* `lem_2_1_moduli_height_comparison_proved`
* `lem_2_2_resultant_one_scaling_proved`
* `lem_2_3_macaulay_height_comparison_proved`
* `lem_2_3_macaulay_shift_identity_proved`
-/

@[expose] public section

open scoped BigOperators
open Filter Topology MortonSilvermanPlane

namespace MortonSilvermanPlane.Proofs

/-! ### 1. Call–Silverman Canonical Height Engine -/

private lemma geom_tail_bound {d : ℕ} (hd : 2 ≤ d) (m k : ℕ) :
    (∑ j ∈ Finset.range k, ((d : ℝ) ^ (m + 1 + j))⁻¹) ≤
      (((d : ℝ) - 1) * (d : ℝ) ^ m)⁻¹ := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have hd_gt1 : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hd_sub_pos : (0 : ℝ) < (d : ℝ) - 1 := sub_pos.mpr hd_gt1
  have hterm : ∀ j, ((d : ℝ) ^ (m + 1 + j))⁻¹ =
      ((d : ℝ) ^ (m + 1))⁻¹ * ((d : ℝ)⁻¹) ^ j := by
    intro j
    rw [pow_add, mul_inv, inv_pow]
  simp_rw [hterm, ← Finset.mul_sum]
  have hgeom : ∑ j ∈ Finset.range k, ((d : ℝ)⁻¹) ^ j ≤ (1 - (d : ℝ)⁻¹)⁻¹ := by
    have hr0 : (0 : ℝ) ≤ (d : ℝ)⁻¹ := by positivity
    have hr1 : (d : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hd_gt1
    rw [geom_sum_eq (ne_of_lt hr1)]
    have hnum : ((d : ℝ)⁻¹) ^ k - 1 ≥ -1 := by
      have : (0 : ℝ) ≤ ((d : ℝ)⁻¹) ^ k := pow_nonneg hr0 k
      linarith
    have hden_neg : (d : ℝ)⁻¹ - 1 < 0 := sub_neg.mpr hr1
    rw [← neg_div_neg_eq, neg_sub, neg_sub]
    have h1 : 1 - ((d : ℝ)⁻¹) ^ k ≤ 1 := by
      have : (0 : ℝ) ≤ ((d : ℝ)⁻¹) ^ k := pow_nonneg hr0 k
      linarith
    exact (div_le_iff₀ (sub_pos.mpr hr1)).mpr (by
      rw [inv_mul_cancel₀ (ne_of_gt (sub_pos.mpr hr1))]
      exact h1)
  calc
    ((d : ℝ) ^ (m + 1))⁻¹ * ∑ j ∈ Finset.range k, ((d : ℝ)⁻¹) ^ j
        ≤ ((d : ℝ) ^ (m + 1))⁻¹ * (1 - (d : ℝ)⁻¹)⁻¹ := by
          exact mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = (((d : ℝ) - 1) * (d : ℝ) ^ m)⁻¹ := by
          have hd0 : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
          have hd1 : (d : ℝ) - 1 ≠ 0 := ne_of_gt hd_sub_pos
          have hdm : (d : ℝ) ^ m ≠ 0 := pow_ne_zero m hd0
          rw [← mul_inv]
          congr 1
          rw [pow_succ]
          field_simp [hd0, hd1, hdm]

private lemma cs_step_diff
    {α : Type*} (f : α → α) (h : α → ℝ) (d : ℕ) (C : ℝ)
    (hd : 2 ≤ d) (hdist : ∀ x, |h (f x) - (d : ℝ) * h x| ≤ C)
    (x : α) (j : ℕ) :
    |h (f^[j + 1] x) / (d : ℝ) ^ (j + 1) - h (f^[j] x) / (d : ℝ) ^ j| ≤
      C * ((d : ℝ) ^ (j + 1))⁻¹ := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have hd0 : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
  have hdj : (d : ℝ) ^ j ≠ 0 := pow_ne_zero j hd0
  have hrew : h (f^[j + 1] x) / (d : ℝ) ^ (j + 1) - h (f^[j] x) / (d : ℝ) ^ j =
      (h (f (f^[j] x)) - (d : ℝ) * h (f^[j] x)) / (d : ℝ) ^ (j + 1) := by
    rw [Function.iterate_succ_apply', pow_succ]
    field_simp [hd0, hdj]
  rw [hrew, abs_div, abs_of_pos (pow_pos hd_pos (j + 1)), div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (hdist (f^[j] x)) (by positivity)

private lemma cs_telescope_diff
    {α : Type*} (f : α → α) (h : α → ℝ) (d : ℕ) (C : ℝ)
    (hd : 2 ≤ d) (hC : 0 ≤ C) (hdist : ∀ x, |h (f x) - (d : ℝ) * h x| ≤ C)
    (x : α) (m k : ℕ) :
    |h (f^[m + k] x) / (d : ℝ) ^ (m + k) - h (f^[m] x) / (d : ℝ) ^ m| ≤
      C / (((d : ℝ) - 1) * (d : ℝ) ^ m) := by
  let u : ℕ → ℝ := fun n => h (f^[n] x) / (d : ℝ) ^ n
  have htel : u (m + k) - u m = ∑ j ∈ Finset.range k, (u (m + j + 1) - u (m + j)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih]
      have h1 : m + (k + 1) = m + k + 1 := by omega
      rw [h1]
      ring
  calc
    |u (m + k) - u m|
        = |∑ j ∈ Finset.range k, (u (m + j + 1) - u (m + j))| := by rw [htel]
    _ ≤ ∑ j ∈ Finset.range k, |u (m + j + 1) - u (m + j)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range k, C * ((d : ℝ) ^ (m + 1 + j))⁻¹ := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hidx : m + j + 1 = m + 1 + j := by omega
          have hstep := cs_step_diff f h d C hd hdist x (m + j)
          simpa [u, hidx] using hstep
    _ = C * ∑ j ∈ Finset.range k, ((d : ℝ) ^ (m + 1 + j))⁻¹ := by
          rw [← Finset.mul_sum]
    _ ≤ C * (((d : ℝ) - 1) * (d : ℝ) ^ m)⁻¹ := by
          exact mul_le_mul_of_nonneg_left (geom_tail_bound hd m k) hC
    _ = C / (((d : ℝ) - 1) * (d : ℝ) ^ m) := by rw [div_eq_mul_inv]

theorem call_silverman_canonical_height_proved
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
      ∀ x, canonicalHeight (e ∘ f ∘ e.symm) h d (e x) = canonicalHeight f h d x) := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have hd_gt1 : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hd_sub_pos : (0 : ℝ) < (d : ℝ) - 1 := sub_pos.mpr hd_gt1
  have hInvTendsto : Tendsto (fun m : ℕ => ((d : ℝ)⁻¹) ^ m) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hd_gt1)
  -- (1) Convergence
  have hTendsto : ∀ x, Tendsto (fun m : ℕ => h (f^[m] x) / (d : ℝ) ^ m)
      atTop (nhds (canonicalHeight f h d x)) := by
    intro x
    have hCauchy : CauchySeq (fun m : ℕ => h (f^[m] x) / (d : ℝ) ^ m) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hscale : Tendsto (fun m : ℕ => (C / ((d : ℝ) - 1)) * ((d : ℝ)⁻¹) ^ m)
          atTop (nhds 0) := by
        simpa using hInvTendsto.const_mul (C / ((d : ℝ) - 1))
      have hev := (Metric.tendsto_atTop.mp hscale) (ε / 2) (half_pos hε)
      rcases hev with ⟨N, hN⟩
      refine ⟨N, fun m hm n hn => ?_⟩
      have hNm : dist (h (f^[m] x) / (d : ℝ) ^ m) (h (f^[N] x) / (d : ℝ) ^ N) < ε / 2 := by
        rw [Real.dist_eq]
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
        have h1 := cs_telescope_diff f h d C hd hC hdist x N k
        have h2 := hN N le_rfl
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
        have h3 : C / (((d : ℝ) - 1) * (d : ℝ) ^ N) =
            (C / ((d : ℝ) - 1)) * ((d : ℝ)⁻¹) ^ N := by
          rw [inv_pow, div_mul_eq_div_div, div_eq_mul_inv]
        linarith
      have hNn : dist (h (f^[n] x) / (d : ℝ) ^ n) (h (f^[N] x) / (d : ℝ) ^ N) < ε / 2 := by
        rw [Real.dist_eq]
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
        have h1 := cs_telescope_diff f h d C hd hC hdist x N k
        have h2 := hN N le_rfl
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
        have h3 : C / (((d : ℝ) - 1) * (d : ℝ) ^ N) =
            (C / ((d : ℝ) - 1)) * ((d : ℝ)⁻¹) ^ N := by
          rw [inv_pow, div_mul_eq_div_div, div_eq_mul_inv]
        linarith
      calc
        dist (h (f^[m] x) / (d : ℝ) ^ m) (h (f^[n] x) / (d : ℝ) ^ n)
            ≤ dist (h (f^[m] x) / (d : ℝ) ^ m) (h (f^[N] x) / (d : ℝ) ^ N) +
              dist (h (f^[n] x) / (d : ℝ) ^ n) (h (f^[N] x) / (d : ℝ) ^ N) :=
              dist_triangle_right _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add hNm hNn
        _ = ε := add_halves ε
    rcases cauchySeq_tendsto_of_complete hCauchy with ⟨L, hL⟩
    have hEq : canonicalHeight f h d x = L := hL.limUnder_eq
    simpa [hEq] using hL
  -- (2) Comparison bound
  have hComp : ∀ x, |canonicalHeight f h d x - h x| ≤ C / ((d : ℝ) - 1) := by
    intro x
    have hsub : Tendsto (fun m : ℕ => |h (f^[m] x) / (d : ℝ) ^ m - h x|)
        atTop (nhds |canonicalHeight f h d x - h x|) :=
      ((hTendsto x).sub tendsto_const_nhds).abs
    refine le_of_tendsto hsub (Eventually.of_forall fun m => ?_)
    have h0 := cs_telescope_diff f h d C hd hC hdist x 0 m
    simpa using h0
  -- (3) Functional equation
  have hFunc : ∀ x, canonicalHeight f h d (f x) = (d : ℝ) * canonicalHeight f h d x := by
    intro x
    have hshift : Tendsto (fun m : ℕ => h (f^[m + 1] x) / (d : ℝ) ^ (m + 1))
        atTop (nhds (canonicalHeight f h d x)) :=
      (hTendsto x).comp (tendsto_add_atTop_nat 1)
    have hmul : Tendsto (fun m : ℕ => (d : ℝ) * (h (f^[m + 1] x) / (d : ℝ) ^ (m + 1)))
        atTop (nhds ((d : ℝ) * canonicalHeight f h d x)) :=
      hshift.const_mul (d : ℝ)
    have hEqSeq : (fun m : ℕ => (d : ℝ) * (h (f^[m + 1] x) / (d : ℝ) ^ (m + 1))) =
        (fun m : ℕ => h (f^[m] (f x)) / (d : ℝ) ^ m) := by
      funext m
      rw [Function.iterate_succ_apply, pow_succ]
      have hd0 : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
      field_simp [hd0]
    rw [hEqSeq] at hmul
    exact hmul.limUnder_eq
  -- (4) Iterate scaling
  have hIter : ∀ x m, canonicalHeight f h d (f^[m] x) = (d : ℝ) ^ m * canonicalHeight f h d x := by
    intro x m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', hFunc, ih, pow_succ]
      ring
  -- (5) Nonnegativity
  have hNonneg : (∀ x, 0 ≤ h x) → ∀ x, 0 ≤ canonicalHeight f h d x := by
    intro h0 x
    exact ge_of_tendsto (hTendsto x) (Eventually.of_forall fun m => div_nonneg (h0 _) (by positivity))
  -- (6) Preperiodic -> 0
  have hPrePerZero : ∀ x, IsPreperiodic f x → canonicalHeight f h d x = 0 := by
    intro x hfin
    have hImgFin : (h '' forwardOrbit f x).Finite := hfin.image h
    have hBdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ m : ℕ, |h (f^[m] x)| ≤ B := by
      rcases (hImgFin.image (fun r : ℝ => |r|)).bddAbove with ⟨B, hB⟩
      refine ⟨max B 0, le_max_right _ _, fun m => le_trans ?_ (le_max_left _ _)⟩
      exact hB ⟨h (f^[m] x), ⟨f^[m] x, ⟨m, rfl⟩, rfl⟩, rfl⟩
    rcases hBdd with ⟨B, hB0, hBm⟩
    have hZero : Tendsto (fun m : ℕ => h (f^[m] x) / (d : ℝ) ^ m) atTop (nhds 0) := by
      refine squeeze_zero_norm (a := fun m => B * ((d : ℝ)⁻¹) ^ m) (fun m => ?_) ?_
      · rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hd_pos m), div_eq_mul_inv, inv_pow]
        exact mul_le_mul_of_nonneg_right (hBm m) (by positivity)
      · simpa using hInvTendsto.const_mul B
    exact hZero.limUnder_eq
  -- (7) Northcott converse
  have hNorth : (∀ x, 0 ≤ h x) → (∀ B : ℝ, {x | h x ≤ B}.Finite) →
      ∀ x, canonicalHeight f h d x = 0 ↔ IsPreperiodic f x := by
    intro h0 hFin x
    refine ⟨fun hcz => ?_, hPrePerZero x⟩
    refine (hFin (C / ((d : ℝ) - 1))).subset ?_
    rintro y ⟨m, rfl⟩
    show h (f^[m] x) ≤ C / ((d : ℝ) - 1)
    have h1 := hComp (f^[m] x)
    rw [hIter, hcz, mul_zero, zero_sub, abs_neg, abs_of_nonneg (h0 _)] at h1
    exact h1
  -- (8) Conjugacy invariance
  have hConj : ∀ (e : α ≃ α) (Ce : ℝ), 0 ≤ Ce → (∀ x, |h (e x) - h x| ≤ Ce) →
      ∀ x, canonicalHeight (e ∘ f ∘ e.symm) h d (e x) = canonicalHeight f h d x := by
    intro e Ce hCe he x
    have hIterConj : ∀ m : ℕ, (e ∘ f ∘ e.symm)^[m] (e x) = e (f^[m] x) := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
        simp
    have hDiffZero : Tendsto
        (fun m : ℕ => h ((e ∘ f ∘ e.symm)^[m] (e x)) / (d : ℝ) ^ m - h (f^[m] x) / (d : ℝ) ^ m)
        atTop (nhds 0) := by
      refine squeeze_zero_norm (a := fun m => Ce * ((d : ℝ)⁻¹) ^ m) (fun m => ?_) ?_
      · rw [hIterConj m, ← sub_div, Real.norm_eq_abs, abs_div,
          abs_of_pos (pow_pos hd_pos m), div_eq_mul_inv, inv_pow]
        exact mul_le_mul_of_nonneg_right (he (f^[m] x)) (by positivity)
      · simpa using hInvTendsto.const_mul Ce
    have hSum : Tendsto (fun m : ℕ => h ((e ∘ f ∘ e.symm)^[m] (e x)) / (d : ℝ) ^ m)
        atTop (nhds (canonicalHeight f h d x)) := by
      have htmp := hDiffZero.add (hTendsto x)
      simpa using htmp
    exact hSum.limUnder_eq
  exact ⟨hTendsto, hComp, hFunc, hIter, hNonneg, hPrePerZero, hNorth, hConj⟩

/-! ### 2. Lemma 2.1 — Moduli Height Comparison -/

theorem lem_2_1_moduli_height_comparison_proved
    {K : Type*} [Field K] [Height.AdmissibleAbsValues K]
    (hw : 0 < Height.totalWeight K)
    {q t e : ℕ} (J : Fin (t + 1) → MvPolynomial (Fin q) K)
    (hJ : ∀ α, (J α).IsHomogeneous e) :
    ∃ C_mod : ℝ, 1 ≤ C_mod ∧
      ∀ F0 : Fin q → K,
        absLogHeightTuple (fun α => MvPolynomial.eval F0 (J α)) ≤
          C_mod * (1 + absLogHeightTuple F0) := by
  have hw_pos : (0 : ℝ) < (Height.totalWeight K : ℝ) := Nat.cast_pos.mpr hw
  let B : ℝ := Real.log (max (Height.mulHeightBound J) 1) / (Height.totalWeight K : ℝ)
  refine ⟨max 1 (max (e : ℝ) B), le_max_left _ _, fun F0 => ?_⟩
  have hle := Height.logHeight_eval_le hJ F0
  have hdiv : absLogHeightTuple (fun α => MvPolynomial.eval F0 (J α)) ≤
      B + (e : ℝ) * absLogHeightTuple F0 := by
    unfold absLogHeightTuple
    rw [show B + (e : ℝ) * (Height.logHeight F0 / (Height.totalWeight K : ℝ)) =
        (Real.log (max (Height.mulHeightBound J) 1) + (e : ℝ) * Height.logHeight F0) /
          (Height.totalWeight K : ℝ) by
      dsimp [B]; ring]
    exact div_le_div_of_nonneg_right hle (le_of_lt hw_pos)
  have hF0_nonneg : 0 ≤ absLogHeightTuple F0 :=
    div_nonneg (Height.logHeight_nonneg F0) (le_of_lt hw_pos)
  have hB_le : B ≤ max 1 (max (e : ℝ) B) := le_trans (le_max_right _ _) (le_max_right _ _)
  have he_le : (e : ℝ) ≤ max 1 (max (e : ℝ) B) := le_trans (le_max_left _ _) (le_max_right _ _)
  calc
    absLogHeightTuple (fun α => MvPolynomial.eval F0 (J α))
        ≤ B + (e : ℝ) * absLogHeightTuple F0 := hdiv
    _ ≤ max 1 (max (e : ℝ) B) + max 1 (max (e : ℝ) B) * absLogHeightTuple F0 :=
          add_le_add hB_le (mul_le_mul_of_nonneg_right he_le hF0_nonneg)
    _ = max 1 (max (e : ℝ) B) * (1 + absLogHeightTuple F0) := by ring

/-! ### 3. Lemma 2.2 — Resultant-One Scaling -/

private lemma mulHeight_cons_one_smul_le
    {K : Type*} [Field K] [Height.AdmissibleAbsValues K]
    {q : ℕ} (F0 : Fin q → K) (α : K) (i0 : Fin q) (hi0 : F0 i0 = 1) :
    Height.mulHeight (Fin.cons (1 : K) (fun i => α * F0 i)) ≤
      Height.mulHeight₁ α * Height.mulHeight F0 := by
  let vec : Fin (q + 1) → K := Fin.cons (1 : K) (fun i => α * F0 i)
  change Height.mulHeight vec ≤ Height.mulHeight₁ α * Height.mulHeight F0
  have hF0_ne : F0 ≠ 0 := by
    intro h0
    have := congrFun h0 i0
    simp [hi0] at this
  have hcons_ne : vec ≠ 0 := by
    intro h0
    have := congrFun h0 0
    simp [vec] at this
  have hsup_ge_one : ∀ (v : AbsoluteValue K ℝ), 1 ≤ ⨆ i : Fin q, v (F0 i) := by
    intro v
    have h1 : (1 : ℝ) = v (F0 i0) := by simp [hi0]
    rw [h1]
    exact le_ciSup (Finite.bddAbove_range (fun i : Fin q => v (F0 i))) i0
  have hplace : ∀ (v : AbsoluteValue K ℝ),
      (⨆ j : Fin (q + 1), v (vec j)) ≤
        max (v α) 1 * (⨆ i : Fin q, v (F0 i)) := by
    intro v
    refine ciSup_le fun j => ?_
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
    · simp only [vec, Fin.cons_zero, map_one]
      calc
        (1 : ℝ) = 1 * 1 := by ring
        _ ≤ max (v α) 1 * (⨆ i : Fin q, v (F0 i)) :=
          mul_le_mul (le_max_right _ _) (hsup_ge_one v) zero_le_one (by positivity)
    · simp only [vec, Fin.cons_succ, map_mul]
      exact mul_le_mul (le_max_left _ _) (le_ciSup (Finite.bddAbove_range (fun i : Fin q => v (F0 i))) i)
        (apply_nonneg v _) (by positivity)
  rw [Height.mulHeight_eq hcons_ne, Height.mulHeight₁_eq, Height.mulHeight_eq hF0_ne]
  rw [mul_mul_mul_comm]
  refine mul_le_mul ?_ ?_ ?_ ?_
  · rw [← Multiset.prod_map_mul]
    refine Multiset.prod_map_le_prod_map₀ _ _ (fun v _ => ?_) (fun v _ => ?_)
    · exact le_trans zero_le_one (by
        have h0 : (1 : ℝ) = v (vec 0) := by simp [vec]
        rw [h0]
        exact le_ciSup (Finite.bddAbove_range (fun j : Fin (q + 1) => v (vec j))) 0)
    · exact hplace v
  · have hsupp_elem : ∀ {x : K}, x ≠ 0 →
        (Function.mulSupport fun v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K) => v.1 x).Finite :=
      fun hx => Height.AdmissibleAbsValues.hasFiniteMulSupport (K := K) hx
    have hsupp_iSup : ∀ {ι : Type} [Finite ι] {x : ι → K}, x ≠ 0 →
        (Function.mulSupport fun v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K) =>
          ⨆ i : ι, v.1 (x i)).Finite := by
      intro ι _ x hx
      have _ : Fintype ι := Fintype.ofFinite ι
      obtain ⟨j0, hj0⟩ : ∃ j, x j ≠ 0 := Function.ne_iff.mp hx
      have _ : Nonempty ι := ⟨j0⟩
      have hfin : (⋃ i : {j : ι // x j ≠ 0},
          Function.mulSupport fun v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K) => v.1 (x i.1)).Finite :=
        Set.finite_iUnion fun i => hsupp_elem i.2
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
    have hsupp_cons := hsupp_iSup hcons_ne
    have hsupp_F0 := hsupp_iSup hF0_ne
    have hsupp_α : (Function.mulSupport fun v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K) =>
        max (v.1 α) 1).Finite := by
      by_cases hα0 : α = 0
      · subst hα0; simp
      · refine (hsupp_elem hα0).subset ?_
        intro v hv
        simp only [Function.mem_mulSupport] at hv ⊢
        intro h1; apply hv; simp [h1]
    rw [← finprod_mul_distrib hsupp_α hsupp_F0]
    have hsupp_rhs : (Function.mulSupport fun v : Height.AdmissibleAbsValues.nonarchAbsVal (K := K) =>
        max (v.1 α) 1 * ⨆ i : Fin q, v.1 (F0 i)).Finite := by
      refine (hsupp_α.union hsupp_F0).subset ?_
      intro v hv
      simp only [Function.mem_mulSupport] at hv
      by_contra hnot
      simp only [Set.mem_union, Function.mem_mulSupport, not_or, not_not] at hnot
      exact hv (by simp [hnot.1, hnot.2])
    refine finprod_le_finprod₀ hsupp_cons (fun v => ?_) hsupp_rhs (fun v => hplace v.1)
    exact le_trans zero_le_one (by
      have h0 : (1 : ℝ) = v.1 (vec 0) := by simp [vec]
      rw [h0]
      exact le_ciSup (Finite.bddAbove_range (fun j : Fin (q + 1) => v.1 (vec j))) 0)
  · refine finprod_nonneg fun v => ?_
    exact le_trans zero_le_one (by
      have h0 : (1 : ℝ) = v.1 (vec 0) := by simp [vec]
      rw [h0]
      exact le_ciSup (Finite.bddAbove_range (fun j : Fin (q + 1) => v.1 (vec j))) 0)
  · refine mul_nonneg ?_ ?_
    · exact Multiset.prod_nonneg (by intro r hr; rcases Multiset.mem_map.mp hr with ⟨v, _, rfl⟩; positivity)
    · exact Multiset.prod_nonneg (by
        intro r hr; rcases Multiset.mem_map.mp hr with ⟨v, _, rfl⟩
        exact le_trans zero_le_one (hsup_ge_one v))

theorem lem_2_2_resultant_one_scaling_proved
    {K : Type*} [Field K] [Height.AdmissibleAbsValues K]
    (hw : 0 < Height.totalWeight K)
    {q R : ℕ} (hR : 1 ≤ R) (Res : MvPolynomial (Fin q) K) (hRes : Res.IsHomogeneous R) :
    ∃ C_F : ℝ, 1 ≤ C_F ∧
      ∀ (F0 : Fin q → K) (α : K),
        (∃ i0 : Fin q, F0 i0 = 1) →
        MvPolynomial.eval F0 Res ≠ 0 →
        α ^ R = (MvPolynomial.eval F0 Res)⁻¹ →
        absLogHeightTuple (Fin.cons (1 : K) (fun i => α * F0 i)) ≤
          C_F * (1 + absLogHeightTuple F0) := by
  have hw_pos : (0 : ℝ) < (Height.totalWeight K : ℝ) := Nat.cast_pos.mpr hw
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  let B : ℝ := ∑ i0 : Fin q,
    Real.log (max (Height.mulHeightBound (![Res, MvPolynomial.X i0 ^ R] : Fin 2 → MvPolynomial (Fin q) K)) 1)
  have hB_nonneg : 0 ≤ B := by
    refine Finset.sum_nonneg fun i0 _ => Real.log_nonneg (le_max_right _ _)
  let CF : ℝ := max 2 (B / (Height.totalWeight K : ℝ))
  refine ⟨CF, le_trans (by norm_num) (le_max_left _ _), fun F0 α ⟨i0, hi0⟩ _ hα => ?_⟩
  have h1 : Height.logHeight (Fin.cons (1 : K) (fun i => α * F0 i)) ≤
      Height.logHeight₁ α + Height.logHeight F0 := by
    rw [Height.logHeight_eq_log_mulHeight, Height.logHeight₁_eq_log_mulHeight₁,
      Height.logHeight_eq_log_mulHeight, ← Real.log_mul (Height.mulHeight₁_ne_zero α)
      (Height.mulHeight_ne_zero F0)]
    exact Real.log_le_log (Height.mulHeight_pos _) (mulHeight_cons_one_smul_le F0 α i0 hi0)
  have h2 : (R : ℝ) * Height.logHeight₁ α ≤ B + (R : ℝ) * Height.logHeight F0 := by
    have hpow : Height.logHeight₁ (α ^ R) = (R : ℝ) * Height.logHeight₁ α := by
      rw [Height.logHeight₁_pow]
    rw [← hpow, hα, Height.logHeight₁_inv, Height.logHeight₁_eq_logHeight]
    let p : Fin 2 → MvPolynomial (Fin q) K := ![Res, MvPolynomial.X i0 ^ R]
    have hp : ∀ j : Fin 2, (p j).IsHomogeneous R := by
      intro j
      fin_cases j
      · simpa [p] using hRes
      · simpa [p] using (MvPolynomial.isHomogeneous_X K i0).pow R
    have hev : (fun j : Fin 2 => MvPolynomial.eval F0 (p j)) = ![MvPolynomial.eval F0 Res, 1] := by
      funext j
      fin_cases j
      · simp [p]
      · simp [p, hi0]
    have hle := Height.logHeight_eval_le hp F0
    rw [hev] at hle
    have hterm_le : Real.log (max (Height.mulHeightBound p) 1) ≤ B := by
      dsimp only [B, p]
      exact Finset.single_le_sum
        (f := fun j : Fin q => Real.log (max (Height.mulHeightBound
          (![Res, MvPolynomial.X j ^ R] : Fin 2 → MvPolynomial (Fin q) K)) 1))
        (fun j _ => Real.log_nonneg (le_max_right _ _)) (Finset.mem_univ i0)
    linarith
  have hα_le : Height.logHeight₁ α ≤ B + Height.logHeight F0 := by
    have hdiv : Height.logHeight₁ α ≤ B / (R : ℝ) + Height.logHeight F0 := by
      have := div_le_div_of_nonneg_right h2 (le_of_lt hR_pos)
      rwa [mul_div_cancel_left₀ _ (ne_of_gt hR_pos), add_div,
        mul_div_cancel_left₀ _ (ne_of_gt hR_pos)] at this
    have hBR : B / (R : ℝ) ≤ B := div_le_self hB_nonneg (by exact_mod_cast hR)
    linarith
  have htot : Height.logHeight (Fin.cons (1 : K) (fun i => α * F0 i)) ≤
      B + 2 * Height.logHeight F0 := by linarith
  have hdiv : absLogHeightTuple (Fin.cons (1 : K) (fun i => α * F0 i)) ≤
      B / (Height.totalWeight K : ℝ) + 2 * absLogHeightTuple F0 := by
    unfold absLogHeightTuple
    rw [show B / (Height.totalWeight K : ℝ) + 2 * (Height.logHeight F0 / (Height.totalWeight K : ℝ)) =
        (B + 2 * Height.logHeight F0) / (Height.totalWeight K : ℝ) by ring]
    exact div_le_div_of_nonneg_right htot (le_of_lt hw_pos)
  have hF0_nn : 0 ≤ absLogHeightTuple F0 :=
    div_nonneg (Height.logHeight_nonneg F0) (le_of_lt hw_pos)
  have hCF1 : B / (Height.totalWeight K : ℝ) ≤ CF := le_max_right _ _
  have hCF2 : (2 : ℝ) ≤ CF := le_max_left _ _
  calc
    absLogHeightTuple (Fin.cons (1 : K) (fun i => α * F0 i))
        ≤ B / (Height.totalWeight K : ℝ) + 2 * absLogHeightTuple F0 := hdiv
    _ ≤ CF + CF * absLogHeightTuple F0 :=
          add_le_add hCF1 (mul_le_mul_of_nonneg_right hCF2 hF0_nn)
    _ = CF * (1 + absLogHeightTuple F0) := by ring

/-! ### 4. Lemma 2.3 — Macaulay Resultant Height Comparison & Shift Identity -/

theorem lem_2_3_macaulay_height_comparison_proved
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
        |absLogHeight P - canonicalHeight f.toFun absLogHeight d P| ≤ C2) := by
  have hw_pos : (0 : ℝ) < (Height.totalWeight K : ℝ) := Nat.cast_pos.mpr hw
  have hd_sub_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
    linarith
  let Cup : ℝ := Real.log (max (Height.mulHeightBound f.forms) 1) / (Height.totalWeight K : ℝ)
  let Clo : ℝ := Real.log ((Nat.card (Fin (N + 1)) : ℝ) ^ Height.totalWeight K *
      max (Height.mulHeightBound A) 1) / (Height.totalWeight K : ℝ)
  let C : ℝ := max (max Cup Clo) 0
  let C2 : ℝ := max 1 (C / ((d : ℝ) - 1))
  have hC2_ge1 : 1 ≤ C2 := le_max_left _ _
  have hC_le : C ≤ ((d : ℝ) - 1) * C2 := by
    have h1 : C / ((d : ℝ) - 1) ≤ C2 := le_max_right _ _
    have := (div_le_iff₀ hd_sub_pos).mp h1
    linarith
  have hDist : ∀ P : ProjSpace K N,
      |absLogHeight (f.toFun P) - (d : ℝ) * absLogHeight P| ≤ ((d : ℝ) - 1) * C2 := by
    intro P
    refine Projectivization.ind (fun v hv => ?_) P
    have hUp : absLogHeight (f.toFun (Projectivization.mk K v hv)) -
        (d : ℝ) * absLogHeight (Projectivization.mk K v hv) ≤ Cup := by
      rw [ProjectiveEndo.toFun_mk]
      unfold absLogHeight
      rw [Projectivization.logHeight_mk, Projectivization.logHeight_mk]
      have hle := Height.logHeight_eval_le f.homog v
      have hdiv := div_le_div_of_nonneg_right hle (le_of_lt hw_pos)
      change Height.logHeight (fun j => MvPolynomial.eval v (f.forms j)) / (Height.totalWeight K : ℝ) -
        (d : ℝ) * (Height.logHeight v / (Height.totalWeight K : ℝ)) ≤ Cup
      dsimp [Cup]
      linarith [add_div (Real.log (max (Height.mulHeightBound f.forms) 1))
        ((d : ℝ) * Height.logHeight v) (Height.totalWeight K : ℝ),
        mul_div_assoc (d : ℝ) (Height.logHeight v) (Height.totalWeight K : ℝ)]
    have hLo : -Clo ≤ absLogHeight (f.toFun (Projectivization.mk K v hv)) -
        (d : ℝ) * absLogHeight (Projectivization.mk K v hv) := by
      rw [ProjectiveEndo.toFun_mk]
      unfold absLogHeight
      rw [Projectivization.logHeight_mk, Projectivization.logHeight_mk]
      have hId' : ∀ k : Fin (N + 1),
          ∑ j : Fin (N + 1), MvPolynomial.eval v (A (k, j)) * MvPolynomial.eval v (f.forms j) =
            v k ^ ((L0 - d) + d) := by
        intro k
        rw [Nat.sub_add_cancel hL0]
        exact hId k v
      have hge := Height.logHeight_eval_ge hA f.forms hId'
      have hdiv := div_le_div_of_nonneg_right hge (le_of_lt hw_pos)
      change -Clo ≤ Height.logHeight (fun j => MvPolynomial.eval v (f.forms j)) / (Height.totalWeight K : ℝ) -
        (d : ℝ) * (Height.logHeight v / (Height.totalWeight K : ℝ))
      dsimp [Clo]
      rw [add_div, neg_div, mul_div_assoc] at hdiv
      linarith
    have hAbsC : |absLogHeight (f.toFun (Projectivization.mk K v hv)) -
        (d : ℝ) * absLogHeight (Projectivization.mk K v hv)| ≤ C := by
      rw [abs_le]
      constructor
      · have : Clo ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
        linarith
      · have : Cup ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
        linarith
    exact le_trans hAbsC hC_le
  have hCS := call_silverman_canonical_height_proved f.toFun absLogHeight d (((d : ℝ) - 1) * C2)
    hd (mul_nonneg (le_of_lt hd_sub_pos) (by linarith)) hDist
  refine ⟨C2, hC2_ge1, hDist, fun P => ?_⟩
  have hcomp := hCS.2.1 P
  rw [mul_div_cancel_left₀ _ (ne_of_gt hd_sub_pos)] at hcomp
  rwa [abs_sub_comm]

theorem lem_2_3_macaulay_shift_identity_proved
    {R : Type*} [CommRing R] {σ : Type*}
    {Deg d : ℕ} (P : MvPolynomial σ R) (hP : P.IsHomogeneous Deg)
    (c s : σ → R) (x : R)
    (hvan : MvPolynomial.eval (fun j => c j * x ^ d - s j) P = 0) :
    x ^ (d * Deg) * MvPolynomial.eval c P ∈ Ideal.span (Set.range s) := by
  let I : Ideal R := Ideal.span (Set.range s)
  let q : R →+* R ⧸ I := Ideal.Quotient.mk I
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have h1 : MvPolynomial.eval (fun j => c j * x ^ d) P = x ^ (d * Deg) * MvPolynomial.eval c P := by
    have hsmul : (fun j => c j * x ^ d) = (x ^ d) • c := by
      funext j
      simp [Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [hsmul, eval_smul_of_isHomogeneous hP (x ^ d) c, ← pow_mul]
  rw [← h1]
  have hq_eq : (fun j => q (c j * x ^ d)) = (fun j => q (c j * x ^ d - s j)) := by
    funext j
    rw [map_sub]
    have hs : q (s j) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j, rfl⟩)
    rw [hs, sub_zero]
  have h2 : q (MvPolynomial.eval (fun j => c j * x ^ d) P) =
      q (MvPolynomial.eval (fun j => c j * x ^ d - s j) P) := by
    change q (MvPolynomial.eval₂ (RingHom.id R) (fun j => c j * x ^ d) P) =
      q (MvPolynomial.eval₂ (RingHom.id R) (fun j => c j * x ^ d - s j) P)
    rw [MvPolynomial.hom_eval₂, MvPolynomial.hom_eval₂]
    congr 1
  rw [h2, hvan, map_zero]

end MortonSilvermanPlane.Proofs
