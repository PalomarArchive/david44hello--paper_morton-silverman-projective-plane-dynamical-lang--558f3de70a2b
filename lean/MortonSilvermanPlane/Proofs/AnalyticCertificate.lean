-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MortonSilvermanPlane.Defs.Basic

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Rat.Floor

/-!
# Proofs: Analytic Cancellation, Certificate Feasibility, Block Amplification & Per-Stratum Theorem 1.1

Proves:
* `sec_3_4_analytic_cancellation_and_certificate_existence_proved`
* `sec_6_block_avoidance_and_vojta_budget_proved`
* `thm_1_1_per_stratum_nondensity_proved`
-/

@[expose] public section

open scoped BigOperators
open MortonSilvermanPlane

namespace MortonSilvermanPlane.Proofs

/-! ### 1. Sections 3–4 — Coercivity Floor, Exact `T_i` Cancellation & Certificate Feasibility -/

theorem sec_3_4_analytic_cancellation_and_certificate_existence_proved :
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
        C_1 * (N + 3) * cert.m * ((d : ℚ) ^ cert.k)⁻¹ ≤ cert.lam) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Coercivity floor
    intro δ C r ε J _ _ _ _ hJ hlt
    nlinarith
  · -- (2) Exact exponent cancellation
    intro n r ε a b ha _
    have hexp : -2 * n - 2 * ε * r + 2 * a = 0 := by linarith
    rw [hexp, Real.rpow_zero]
  · -- (3) Exact T_i-cancellation in Proposition 4.1
    intro N d m s k hd S
    have hdk : ((d : ℝ) ^ k) ≠ 0 := pow_ne_zero k (by positivity)
    have hSplit :
        (∑ j : Fin m, ∑ t : Fin s, S.hT ⟨j.1 * s + t.1, by have := j.2; have := t.2; nlinarith⟩) =
        ∑ i : Fin (s * m), S.hT i := by
      let e : Fin m × Fin s ≃ Fin (s * m) :=
        { toFun := fun p => ⟨p.1.1 * s + p.2.1, by have := p.1.2; have := p.2.2; nlinarith⟩
          invFun := fun i =>
            ⟨⟨i.1 / s, by
                rcases Nat.eq_zero_or_pos s with rfl | hs
                · exact absurd i.2 (by simp)
                · exact Nat.div_lt_of_lt_mul i.2⟩,
             ⟨i.1 % s, by
                rcases Nat.eq_zero_or_pos s with rfl | hs
                · exact absurd i.2 (by simp)
                · exact Nat.mod_lt _ hs⟩⟩
          left_inv := fun ⟨j, t⟩ => by
            have hs : 0 < s := Nat.pos_of_ne_zero (by intro h0; subst h0; exact Fin.elim0 t)
            apply Prod.ext <;> apply Fin.ext
            · simp only [Nat.mul_comm j.1 s, Nat.mul_add_div hs, Nat.div_eq_of_lt t.2, add_zero]
            · simp only [Nat.mul_comm j.1 s, Nat.mul_add_mod, Nat.mod_eq_of_lt t.2]
          right_inv := fun i => by
            apply Fin.ext
            simpa [mul_comm] using Nat.div_add_mod i.1 s }
      rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e]
      rfl
    have hB : ∑ j : Fin m, ((S.r : ℝ) *
        ∑ t : Fin s, S.hT ⟨j.1 * s + t.1, by have := j.2; have := t.2; nlinarith⟩ - S.hI j) =
        (S.r : ℝ) * (∑ i : Fin (s * m), S.hT i) - ∑ j : Fin m, S.hI j := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hSplit]
    have hL : ((d : ℝ) ^ k)⁻¹ * ∑ i : Fin (s * m), ((d : ℝ) ^ k * S.hT i - S.hFk i) =
        (∑ i : Fin (s * m), S.hT i) - ((d : ℝ) ^ k)⁻¹ * ∑ i : Fin (s * m), S.hFk i := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, mul_sub, inv_mul_cancel_left₀ hdk]
    have hEff := S.hEffective
    rw [hB, mul_assoc (S.a : ℝ), hL] at hEff
    have haR : (S.a : ℝ) = ((N + 1 : ℚ) : ℝ) + (S.eps : ℝ) * (S.r : ℝ) := by
      exact_mod_cast S.ha
    have hCancel :
        (S.hKY_Delta - S.hKS + ((N + 1 : ℚ) : ℝ) * ∑ i : Fin (s * m), S.hT i) +
          (S.eps : ℝ) * ((S.r : ℝ) * ∑ i : Fin (s * m), S.hT i - ∑ j : Fin m, S.hI j) -
          (S.a : ℝ) * (∑ i : Fin (s * m), S.hT i - ((d : ℝ) ^ k)⁻¹ * ∑ i : Fin (s * m), S.hFk i) +
          (S.lam : ℝ) * S.hF =
        S.hKY_Delta - S.hKS - (S.eps : ℝ) * ∑ j : Fin m, S.hI j +
          (S.a : ℝ) * ((d : ℝ) ^ k)⁻¹ * ∑ i : Fin (s * m), S.hFk i +
          (S.lam : ℝ) * S.hF := by
      have hsub : ((N + 1 : ℚ) : ℝ) + (S.eps : ℝ) * (S.r : ℝ) - (S.a : ℝ) = 0 := by linarith
      calc
        (S.hKY_Delta - S.hKS + ((N + 1 : ℚ) : ℝ) * ∑ i : Fin (s * m), S.hT i) +
            (S.eps : ℝ) * ((S.r : ℝ) * ∑ i : Fin (s * m), S.hT i - ∑ j : Fin m, S.hI j) -
            (S.a : ℝ) * (∑ i : Fin (s * m), S.hT i - ((d : ℝ) ^ k)⁻¹ * ∑ i : Fin (s * m), S.hFk i) +
            (S.lam : ℝ) * S.hF
            = S.hKY_Delta - S.hKS - (S.eps : ℝ) * ∑ j : Fin m, S.hI j +
                (S.a : ℝ) * ((d : ℝ) ^ k)⁻¹ * ∑ i : Fin (s * m), S.hFk i +
                (S.lam : ℝ) * S.hF +
                (((N + 1 : ℚ) : ℝ) + (S.eps : ℝ) * (S.r : ℝ) - (S.a : ℝ)) * ∑ i : Fin (s * m), S.hT i := by ring
        _ = _ := by rw [hsub, zero_mul, add_zero]
    rw [hCancel] at hEff
    linarith
  · -- (4) Unconditional rational certificate feasibility (Theorem 4.3 Step 1)
    intro N d C_S C_F C_2 C_1 η ε0 _ hd hCS hCF hC2 hC1 hη hε0
    let eps : ℚ := ε0
    have heps_pos : 0 < eps := hε0
    let m : ℕ := max 1 (Nat.floor (4 * C_S / (eps * η)) + 1)
    have hm1 : 1 ≤ m := le_max_left _ _
    have hm_pos : (0 : ℚ) < (m : ℚ) := by positivity
    have hIneq1 : C_S < eps * m * η / 4 := by
      have hfloor : 4 * C_S / (eps * η) < (Nat.floor (4 * C_S / (eps * η)) + 1 : ℕ) := by
        push_cast
        exact Nat.lt_floor_add_one _
      have hle : ((Nat.floor (4 * C_S / (eps * η)) + 1 : ℕ) : ℚ) ≤ (m : ℚ) := by
        exact_mod_cast le_max_right 1 _
      have hlt : 4 * C_S / (eps * η) < (m : ℚ) := lt_of_lt_of_le hfloor hle
      have h1 : 4 * C_S < (m : ℚ) * (eps * η) := (div_lt_iff₀ (mul_pos heps_pos hη)).mp hlt
      linarith
    let Kcoeff : ℚ := C_F * C_1 * (N + 3) +
      ((N + 1 : ℚ) + eps * balancedDeg (N + 1)) * C_2 * (N + 3)
    have hKpos : 0 < Kcoeff := by
      have h1 : 0 < C_F * C_1 * (N + 3) := by positivity
      have h2 : 0 < ((N + 1 : ℚ) + eps * balancedDeg (N + 1)) * C_2 * (N + 3) := by positivity
      linarith
    let k : ℕ := max 1 (Nat.floor (4 * Kcoeff / (eps * η)) + 1)
    have hk1 : 1 ≤ k := le_max_left _ _
    have hdk_pos : (0 : ℚ) < (d : ℚ) ^ k := by positivity
    let lam : ℚ := C_1 * (N + 3) * m * ((d : ℚ) ^ k)⁻¹
    have hlam_pos : 0 < lam := by positivity
    have hIneq2 : C_F * lam +
        ((N + 1 : ℚ) + eps * balancedDeg (N + 1)) * C_2 * (N + 3) * m * ((d : ℚ) ^ k)⁻¹ <
        eps * m * η / 4 := by
      have hrew : C_F * lam +
          ((N + 1 : ℚ) + eps * balancedDeg (N + 1)) * C_2 * (N + 3) * m * ((d : ℚ) ^ k)⁻¹ =
          Kcoeff * m * ((d : ℚ) ^ k)⁻¹ := by
        dsimp [lam, Kcoeff]; ring
      rw [hrew]
      have hpow_gt : (k : ℚ) < (d : ℚ) ^ k := by
        have hnat : k < d ^ k := lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_left hd k)
        exact_mod_cast hnat
      have hfloor : 4 * Kcoeff / (eps * η) < (k : ℚ) := by
        have h1 : 4 * Kcoeff / (eps * η) < (Nat.floor (4 * Kcoeff / (eps * η)) + 1 : ℕ) := by
          push_cast; exact Nat.lt_floor_add_one _
        have h2 : ((Nat.floor (4 * Kcoeff / (eps * η)) + 1 : ℕ) : ℚ) ≤ (k : ℚ) := by
          exact_mod_cast le_max_right 1 _
        exact lt_of_lt_of_le h1 h2
      have hdk_gt : 4 * Kcoeff / (eps * η) < (d : ℚ) ^ k := lt_trans hfloor hpow_gt
      have h1 : 4 * Kcoeff < (d : ℚ) ^ k * (eps * η) :=
        (div_lt_iff₀ (mul_pos heps_pos hη)).mp hdk_gt
      have h2 : Kcoeff * ((d : ℚ) ^ k)⁻¹ < eps * η / 4 := by
        rw [← div_eq_mul_inv, div_lt_iff₀ hdk_pos]
        linarith
      have h3 := mul_lt_mul_of_pos_right h2 hm_pos
      linarith
    exact ⟨⟨m, k, eps, lam, hm1, hk1, heps_pos, hlam_pos, hIneq1, hIneq2⟩, le_rfl, le_rfl⟩

/-! ### 2. Section 6 — Block Avoidance Induction, Budget Contradiction, and `ℙ¹` Root Bound -/

private lemma block_avoidance_induction
    {K : Type*} [Field K] {s n b : ℕ}
    (Good : (Fin s → Fin n → K) → Prop)
    (hStep : ∀ P : MvPolynomial (Fin s × Fin n) K,
      P ≠ 0 → HasPartialHomogDegLe P b →
      ∃ x : Fin s → Fin n → K, Good x ∧ evalBlocks P x ≠ 0) :
    ∀ (m : ℕ) (E : MvPolynomial (Fin (m * s) × Fin n) K),
      E ≠ 0 → HasPartialHomogDegLe E b →
      ∃ xs : Fin m → Fin s → Fin n → K,
        (∀ j, Good (xs j)) ∧ evalBlocks E (blockFlatten xs) ≠ 0 := by
  classical
  intro m
  induction m with
  | zero =>
    intro E hEne _
    refine ⟨Fin.elim0, fun j => Fin.elim0 j, ?_⟩
    have hEconst : E = MvPolynomial.C (E.coeff 0) := by
      ext μ
      have hμ0 : μ = 0 := by ext ⟨i, _⟩; exact Fin.elim0 (i.cast (Nat.zero_mul s))
      subst hμ0
      simp
    have hc0 : E.coeff 0 ≠ 0 := by
      intro h0; apply hEne; rw [hEconst, h0, map_zero]
    unfold evalBlocks
    rw [hEconst, MvPolynomial.eval_C]
    exact hc0
  | succ m ih =>
    intro E hEne hEdeg
    rcases hEdeg with ⟨degs, hdegs_le, hdegs_eq⟩
    -- Equivalence splitting Fin ((m + 1) * s) × Fin n into first block (Fin s × Fin n) and rest (Fin (m * s) × Fin n)
    have hms : (m + 1) * s = s + m * s := by ring
    let eIdx : Fin ((m + 1) * s) ≃ Fin s ⊕ Fin (m * s) :=
      (finCongr hms).trans finSumFinEquiv.symm
    let eVar : (Fin ((m + 1) * s) × Fin n) ≃ (Fin s × Fin n) ⊕ (Fin (m * s) × Fin n) :=
      (Equiv.prodCongr eIdx (Equiv.refl (Fin n))).trans (Equiv.sumProdDistrib _ _ _)
    -- Work directly via support and explicit specialization!
    rcases E.support.nonempty_iff_ne_empty.mpr (MvPolynomial.support_eq_empty.not.mpr hEne) with
      ⟨μ0, hμ0⟩
    -- Split any exponent μ on Fin ((m+1)*s) × Fin n into its first-block part and tail part
    let firstIdx : Fin s → Fin ((m + 1) * s) := fun t => eIdx.symm (Sum.inl t)
    let tailIdx : Fin (m * s) → Fin ((m + 1) * s) := fun idx => eIdx.symm (Sum.inr idx)
    let μRest : Fin (m * s) × Fin n →₀ ℕ :=
      Finsupp.equivFunOnFinite.symm (fun p => μ0 (tailIdx p.1, p.2))
    -- Extract the coefficient polynomial P_first(first block) of monomial μRest in the tail variables
    let Pfirst : MvPolynomial (Fin s × Fin n) K :=
      ∑ μ ∈ E.support.filter (fun μ => ∀ p : Fin (m * s) × Fin n, μ (tailIdx p.1, p.2) = μRest p),
        MvPolynomial.monomial
          (Finsupp.equivFunOnFinite.symm (fun p : Fin s × Fin n => μ (firstIdx p.1, p.2)))
          (E.coeff μ)
    -- Every filtered μ is uniquely determined by its first-block projection
    have hProjInj : ∀ μ₁ μ₂ : (Fin ((m + 1) * s) × Fin n) →₀ ℕ,
        (∀ p : Fin (m * s) × Fin n, μ₁ (tailIdx p.1, p.2) = μRest p) →
        (∀ p : Fin (m * s) × Fin n, μ₂ (tailIdx p.1, p.2) = μRest p) →
        (∀ p : Fin s × Fin n, μ₁ (firstIdx p.1, p.2) = μ₂ (firstIdx p.1, p.2)) →
        μ₁ = μ₂ := by
      intro μ₁ μ₂ h1 h2 h3
      ext ⟨idx, r⟩
      rcases hcase : eIdx idx with t | idx'
      · have heq : idx = firstIdx t := by dsimp [firstIdx]; rw [← hcase, eIdx.symm_apply_apply]
        rw [heq]; exact h3 (t, r)
      · have heq : idx = tailIdx idx' := by dsimp [tailIdx]; rw [← hcase, eIdx.symm_apply_apply]
        rw [heq, h1 (idx', r), h2 (idx', r)]
    have hPfirst_coeff : ∀ ν : (Fin s × Fin n) →₀ ℕ,
        Pfirst.coeff ν =
          E.coeff (Finsupp.equivFunOnFinite.symm fun p : Fin ((m + 1) * s) × Fin n =>
            match eIdx p.1 with
            | Sum.inl t => ν (t, p.2)
            | Sum.inr idx' => μRest (idx', p.2)) := by
      intro ν
      let μCand : (Fin ((m + 1) * s) × Fin n) →₀ ℕ :=
        Finsupp.equivFunOnFinite.symm fun p =>
          match eIdx p.1 with
          | Sum.inl t => ν (t, p.2)
          | Sum.inr idx' => μRest (idx', p.2)
      dsimp only [Pfirst]
      rw [MvPolynomial.coeff_sum]
      by_cases hmem : μCand ∈ E.support.filter (fun μ => ∀ p : Fin (m * s) × Fin n, μ (tailIdx p.1, p.2) = μRest p)
      · rw [Finset.sum_eq_single μCand]
        · rw [MvPolynomial.coeff_monomial, ite_eq_left]
          ext ⟨t, r⟩
          simp [μCand, firstIdx]
        · intro μ hμ hne
          rw [MvPolynomial.coeff_monomial, ite_eq_right]
          intro heq
          apply hne
          refine hProjInj μ μCand (Finset.mem_filter.mp hμ).2 (Finset.mem_filter.mp hmem).2 fun ⟨t, r⟩ => ?_
          have h1 := congrArg (fun f : (Fin s × Fin n) →₀ ℕ => f (t, r)) heq
          simpa [μCand, firstIdx] using h1
        · intro hnot; exact absurd hmem hnot
      · rw [Finset.sum_eq_zero]
        · symm
          by_contra hcne
          apply hmem
          refine Finset.mem_filter.mpr ⟨MvPolynomial.mem_support_iff.mpr hcne, fun ⟨idx', r⟩ => ?_⟩
          simp [μCand, tailIdx]
        · intro μ hμ
          rw [MvPolynomial.coeff_monomial, ite_eq_right]
          intro heq
          apply hmem
          have hEqμ : μ = μCand := by
            refine hProjInj μ μCand (Finset.mem_filter.mp hμ).2 (fun ⟨idx', r⟩ => by simp [μCand, tailIdx]) fun ⟨t, r⟩ => ?_
            have h1 := congrArg (fun f : (Fin s × Fin n) →₀ ℕ => f (t, r)) heq
            simpa [μCand, firstIdx] using h1
          exact hEqμ ▸ hμ
    have hPfirst_ne : Pfirst ≠ 0 := by
      intro h0
      let ν0 : (Fin s × Fin n) →₀ ℕ :=
        Finsupp.equivFunOnFinite.symm (fun p => μ0 (firstIdx p.1, p.2))
      have hc := hPfirst_coeff ν0
      rw [h0, AddMonoidAlgebra.coeff_zero] at hc
      have hμ0_eq : (Finsupp.equivFunOnFinite.symm fun p : Fin ((m + 1) * s) × Fin n =>
          match eIdx p.1 with
          | Sum.inl t => ν0 (t, p.2)
          | Sum.inr idx' => μRest (idx', p.2)) = μ0 := by
        ext ⟨idx, r⟩
        change (match eIdx idx with
          | Sum.inl t => ν0 (t, r)
          | Sum.inr idx' => μRest (idx', r)) = μ0 (idx, r)
        rcases hcase : eIdx idx with t | idx'
        · have heq : idx = firstIdx t := by dsimp [firstIdx]; rw [← hcase, eIdx.symm_apply_apply]
          simp [ν0, heq]
        · have heq : idx = tailIdx idx' := by dsimp [tailIdx]; rw [← hcase, eIdx.symm_apply_apply]
          simp [μRest, heq]
      rw [hμ0_eq] at hc
      exact (MvPolynomial.mem_support_iff.mp hμ0) hc.symm
    have hPfirst_deg : HasPartialHomogDegLe Pfirst b := by
      refine ⟨fun t => degs (firstIdx t), fun t => hdegs_le (firstIdx t), fun ν hν t => ?_⟩
      have hcne : Pfirst.coeff ν ≠ 0 := MvPolynomial.mem_support_iff.mp hν
      rw [hPfirst_coeff ν] at hcne
      have hmemE := MvPolynomial.mem_support_iff.mpr hcne
      have hsum := hdegs_eq _ hmemE (firstIdx t)
      simpa [firstIdx] using hsum
    -- Apply single-block extractor to Pfirst
    rcases hStep Pfirst hPfirst_ne hPfirst_deg with ⟨x0, hx0Good, hx0Ne⟩
    -- Specialize E at x0 on the first block to get E' on the remaining m * s blocks
    let specVar : Fin ((m + 1) * s) × Fin n → MvPolynomial (Fin (m * s) × Fin n) K :=
      fun p =>
        match eIdx p.1 with
        | Sum.inl t => MvPolynomial.C (x0 t p.2)
        | Sum.inr idx' => MvPolynomial.X (idx', p.2)
    let specHom : MvPolynomial (Fin ((m + 1) * s) × Fin n) K →+* MvPolynomial (Fin (m * s) × Fin n) K :=
      MvPolynomial.eval₂Hom MvPolynomial.C specVar
    let E' : MvPolynomial (Fin (m * s) × Fin n) K := specHom E
    -- Shared factorization of specHom on any monomial μ
    have hSpecMon : ∀ μ : (Fin ((m + 1) * s) × Fin n) →₀ ℕ,
        specHom (MvPolynomial.monomial μ (E.coeff μ)) =
          MvPolynomial.monomial
            (Finsupp.equivFunOnFinite.symm (fun p : Fin (m * s) × Fin n => μ (tailIdx p.1, p.2)))
            (E.coeff μ * ∏ p : Fin s × Fin n, x0 p.1 p.2 ^ μ (firstIdx p.1, p.2)) := by
      intro μ
      let μTail : (Fin (m * s) × Fin n) →₀ ℕ :=
        Finsupp.equivFunOnFinite.symm (fun p => μ (tailIdx p.1, p.2))
      change MvPolynomial.eval₂ MvPolynomial.C specVar (MvPolynomial.monomial μ (E.coeff μ)) = _
      rw [MvPolynomial.eval₂_monomial,
        Finsupp.prod_of_support_subset μ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
      have hsplit : (∏ p : Fin ((m + 1) * s) × Fin n, specVar p ^ μ p) =
          (∏ p : Fin s × Fin n, MvPolynomial.C (σ := Fin (m * s) × Fin n) (x0 p.1 p.2) ^ μ (firstIdx p.1, p.2)) *
          (∏ p : Fin (m * s) × Fin n, MvPolynomial.X p ^ μ (tailIdx p.1, p.2)) := by
        rw [← Equiv.prod_comp eVar.symm, Fintype.prod_sum_type]
        congr 1
        · refine Finset.prod_congr rfl fun ⟨t, r⟩ _ => ?_
          have he : eVar.symm (Sum.inl (t, r)) = (firstIdx t, r) := rfl
          rw [he]
          simp [specVar, firstIdx]
        · refine Finset.prod_congr rfl fun ⟨idx', r⟩ _ => ?_
          have he : eVar.symm (Sum.inr (idx', r)) = (tailIdx idx', r) := rfl
          rw [he]
          simp [specVar, tailIdx]
      have hTailMon : (∏ p : Fin (m * s) × Fin n, MvPolynomial.X p ^ μ (tailIdx p.1, p.2)) =
          MvPolynomial.monomial μTail (1 : K) := by
        rw [MvPolynomial.monomial_eq, map_one, one_mul,
          Finsupp.prod_of_support_subset μTail (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
        rfl
      have hConstProd :
          (∏ p : Fin s × Fin n, MvPolynomial.C (σ := Fin (m * s) × Fin n) (x0 p.1 p.2) ^ μ (firstIdx p.1, p.2)) =
          MvPolynomial.C (σ := Fin (m * s) × Fin n) (∏ p : Fin s × Fin n, x0 p.1 p.2 ^ μ (firstIdx p.1, p.2)) := by
        rw [map_prod (MvPolynomial.C (σ := Fin (m * s) × Fin n))]
        exact Finset.prod_congr rfl fun p _ => (map_pow (MvPolynomial.C (σ := Fin (m * s) × Fin n)) _ _).symm
      rw [hsplit, hConstProd, hTailMon, ← mul_assoc, ← map_mul, MvPolynomial.C_mul_monomial, mul_one]
    -- Show E'.coeff μRest = evalBlocks Pfirst x0 ≠ 0
    have hE'_coeff_rest : E'.coeff μRest = evalBlocks Pfirst x0 := by
      dsimp only [E', evalBlocks, Pfirst]
      conv_lhs => rw [E.as_sum]
      rw [map_sum, MvPolynomial.coeff_sum, map_sum]
      rw [← Finset.sum_filter_add_sum_filter_not E.support
        (fun μ => ∀ p : Fin (m * s) × Fin n, μ (tailIdx p.1, p.2) = μRest p)]
      have hRestZero : ∑ μ ∈ E.support.filter (fun μ => ¬ ∀ p : Fin (m * s) × Fin n, μ (tailIdx p.1, p.2) = μRest p),
          (specHom (MvPolynomial.monomial μ (E.coeff μ))).coeff μRest = 0 := by
        refine Finset.sum_eq_zero fun μ hμ => ?_
        have hnot := (Finset.mem_filter.mp hμ).2
        rw [hSpecMon μ, MvPolynomial.coeff_monomial, ite_eq_right]
        intro heq
        apply hnot
        intro p
        have h1 := congrArg (fun f : (Fin (m * s) × Fin n) →₀ ℕ => f p) heq
        simpa using h1
      rw [hRestZero, add_zero]
      refine Finset.sum_congr rfl fun μ hμ => ?_
      have hmatch := (Finset.mem_filter.mp hμ).2
      have hTailEq : Finsupp.equivFunOnFinite.symm (fun p : Fin (m * s) × Fin n => μ (tailIdx p.1, p.2)) = μRest := by
        ext p; exact hmatch p
      rw [hSpecMon μ, MvPolynomial.coeff_monomial, ite_eq_left hTailEq, MvPolynomial.eval_monomial]
      congr 1
      rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
      simp [Algebra.algebraMap_self]
    have hE'_ne : E' ≠ 0 := by
      intro h0
      rw [h0, AddMonoidAlgebra.coeff_zero] at hE'_coeff_rest
      exact hx0Ne hE'_coeff_rest.symm
    have hE'_deg : HasPartialHomogDegLe E' b := by
      refine ⟨fun idx' => degs (tailIdx idx'), fun idx' => hdegs_le (tailIdx idx'), fun ν hν idx' => ?_⟩
      have hcne : E'.coeff ν ≠ 0 := MvPolynomial.mem_support_iff.mp hν
      have hex : ∃ μ ∈ E.support, ∀ p : Fin (m * s) × Fin n, μ (tailIdx p.1, p.2) = ν p := by
        by_contra hnone
        push Not at hnone
        apply hcne
        dsimp only [E']
        conv_lhs => rw [E.as_sum]
        rw [map_sum, MvPolynomial.coeff_sum]
        refine Finset.sum_eq_zero fun μ hμ => ?_
        rw [hSpecMon μ, MvPolynomial.coeff_monomial, ite_eq_right]
        intro heq
        rcases hnone μ hμ with ⟨p, hp⟩
        apply hp
        have h1 := congrArg (fun f : (Fin (m * s) × Fin n) →₀ ℕ => f p) heq
        simpa using h1
      rcases hex with ⟨μ, hμE, hμν⟩
      have h1 := hdegs_eq μ hμE (tailIdx idx')
      dsimp only
      rw [← h1]
      exact Finset.sum_congr rfl fun r _ => (hμν (idx', r)).symm
    rcases ih E' hE'_ne hE'_deg with ⟨xsRest, hxsGood, hxsNe⟩
    let xs : Fin (m + 1) → Fin s → Fin n → K := Fin.cons x0 xsRest
    refine ⟨xs, fun j => Fin.cases hx0Good hxsGood j, ?_⟩
    have hEvalEq : evalBlocks E (blockFlatten xs) = evalBlocks E' (blockFlatten xsRest) := by
      unfold evalBlocks
      have hE'_eq : E' = MvPolynomial.eval₂ MvPolynomial.C specVar E := rfl
      rw [hE'_eq, MvPolynomial.eval_eval₂]
      have hEqFun : (fun p : Fin ((m + 1) * s) × Fin n => (algebraMap K K) (blockFlatten xs p.1 p.2)) =
          (fun p : Fin ((m + 1) * s) × Fin n =>
            MvPolynomial.eval (fun q : Fin (m * s) × Fin n => (algebraMap K K) (blockFlatten xsRest q.1 q.2))
              (specVar p)) := by
        funext ⟨idx, r⟩
        simp only [Algebra.algebraMap_self, RingHom.id_apply, specVar]
        rcases hcase : eIdx idx with t | idx'
        · simp only [MvPolynomial.eval_C]
          have h1 : idx = eIdx.symm (Sum.inl t) := by rw [← hcase, eIdx.symm_apply_apply]
          have hval : idx.1 = t.1 := by simp [h1, eIdx]
          have hlt : idx.1 < s := by omega
          unfold blockFlatten
          have h0 : (⟨idx.1 / s, by
              rcases Nat.eq_zero_or_pos s with rfl | hs'
              · exact absurd idx.2 (by simp)
              · exact Nat.div_lt_of_lt_mul (by have := idx.2; nlinarith)⟩ : Fin (m + 1)) = 0 :=
            Fin.ext (Nat.div_eq_of_lt hlt)
          rw [h0]
          have hxs0 : xs 0 = x0 := rfl
          rw [hxs0]
          congr 1
          exact Fin.ext (by change idx.1 % s = t.1; rw [Nat.mod_eq_of_lt hlt, hval])
        · simp only [MvPolynomial.eval_X]
          have h1 : idx = eIdx.symm (Sum.inr idx') := by rw [← hcase, eIdx.symm_apply_apply]
          have hval : idx.1 = s + idx'.1 := by simp [h1, eIdx]
          have hs : 0 < s := by
            rcases Nat.eq_zero_or_pos s with rfl | hs'
            · exact absurd idx.2 (by simp)
            · exact hs'
          unfold blockFlatten
          have hsucc : (⟨idx.1 / s, by
              rcases Nat.eq_zero_or_pos s with rfl | hs'
              · exact absurd idx.2 (by simp)
              · exact Nat.div_lt_of_lt_mul (by have := idx.2; nlinarith)⟩ : Fin (m + 1)) =
              Fin.succ ⟨idx'.1 / s, by
                rcases Nat.eq_zero_or_pos s with rfl | hs'
                · exact absurd idx'.2 (by simp)
                · exact Nat.div_lt_of_lt_mul (by have := idx'.2; nlinarith)⟩ :=
            Fin.ext (by change idx.1 / s = idx'.1 / s + 1; rw [hval, Nat.add_div_left _ hs, add_comm])
          rw [hsucc]
          have hxsS : ∀ k : Fin m, xs k.succ = xsRest k := fun _ => rfl
          rw [hxsS]
          congr 1
          exact Fin.ext (by change idx.1 % s = idx'.1 % s; rw [hval, Nat.add_mod_left])
      have hComp : (MvPolynomial.eval fun p : Fin (m * s) × Fin n =>
          (algebraMap K K) (blockFlatten xsRest p.1 p.2)).comp MvPolynomial.C = RingHom.id K := by
        ext; simp
      rw [hComp, hEqFun]
      rfl
    rw [hEvalEq]
    exact hxsNe

private lemma binary_form_root_bound
    {K : Type*} [Field K] {B : ℕ} (R : MvPolynomial (Fin 2) K)
    (hRne : R ≠ 0) (hR : R.IsHomogeneous B) :
    (homogZeroLocus R hR).Finite ∧ Set.ncard (homogZeroLocus R hR) ≤ B := by
  classical
  let dehom : MvPolynomial (Fin 2) K →+* Polynomial K :=
    MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, (1 : Polynomial K)]
  let p : Polynomial K := dehom R
  have hμ_sum : ∀ μ ∈ R.support, μ 0 + μ 1 = B := by
    intro μ hμ
    have h1 := hR (MvPolynomial.mem_support_iff.mp hμ)
    have h2 : ∑ i : Fin 2, μ i = B := by
      rw [← Finsupp.sum_fintype μ (fun _ k => k) (fun _ => rfl)]
      simpa [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, mul_one] using h1
    simpa [Fin.sum_univ_two] using h2
  have hp_coeff : ∀ k : ℕ, p.coeff k =
      if k ≤ B then R.coeff (Finsupp.single 0 k + Finsupp.single 1 (B - k)) else 0 := by
    intro k
    dsimp only [p]
    conv_lhs => rw [R.as_sum]
    rw [map_sum, Polynomial.finsetSum_coeff]
    have hterm : ∀ μ ∈ R.support,
        (dehom (MvPolynomial.monomial μ (R.coeff μ))).coeff k =
        if μ 0 = k then R.coeff μ else 0 := by
      intro μ _
      change (MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, (1 : Polynomial K)]
        (MvPolynomial.monomial μ (R.coeff μ))).coeff k = _
      rw [MvPolynomial.eval₂_monomial,
        Finsupp.prod_of_support_subset μ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
        Fin.prod_univ_two]
      simp [eq_comm]
    rw [Finset.sum_congr rfl hterm]
    by_cases hk : k ≤ B
    · rw [ite_eq_left hk]
      let μk : Fin 2 →₀ ℕ := Finsupp.single 0 k + Finsupp.single 1 (B - k)
      by_cases hmem : μk ∈ R.support
      · rw [Finset.sum_eq_single μk]
        · rw [ite_eq_left]; simp [μk]
        · intro μ hμ hne
          rw [ite_eq_right]
          intro h0
          apply hne
          have hsum := hμ_sum μ hμ
          ext i
          fin_cases i
          · simp [μk, h0]
          · simp [μk]; omega
        · intro hnot; exact absurd hmem hnot
      · rw [Finset.sum_eq_zero]
        · exact (MvPolynomial.notMem_support_iff.mp hmem).symm
        · intro μ hμ
          rw [ite_eq_right]
          intro h0
          apply hmem
          have hsum := hμ_sum μ hμ
          have heq : μ = μk := by
            ext i
            fin_cases i
            · simp [μk, h0]
            · simp [μk]; omega
          exact heq ▸ hμ
    · rw [ite_eq_right hk]
      refine Finset.sum_eq_zero fun μ hμ => ?_
      have hsum := hμ_sum μ hμ
      rw [ite_eq_right (by omega)]
  have hp_ne : p ≠ 0 := by
    rcases R.support.nonempty_iff_ne_empty.mpr (MvPolynomial.support_eq_empty.not.mpr hRne) with
      ⟨μ0, hμ0⟩
    intro hp0
    have hsum := hμ_sum μ0 hμ0
    have hc := hp_coeff (μ0 0)
    rw [hp0, Polynomial.coeff_zero, ite_eq_left (by omega)] at hc
    have heq : Finsupp.single (0 : Fin 2) (μ0 0) + Finsupp.single 1 (B - μ0 0) = μ0 := by
      ext i
      fin_cases i
      · simp
      · simp; omega
    rw [heq] at hc
    exact (MvPolynomial.mem_support_iff.mp hμ0) hc.symm
  have hp_deg : p.natDegree ≤ B := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    rw [hp_coeff k, ite_eq_right (by omega)]
  have hp_eval : ∀ t : K, p.eval t = MvPolynomial.eval ![t, (1 : K)] R := by
    intro t
    change Polynomial.evalRingHom t (MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, 1] R) = _
    rw [MvPolynomial.hom_eval₂]
    have h1 : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id K := by ext; simp
    have h2 : (fun i : Fin 2 => Polynomial.evalRingHom t (![Polynomial.X, (1 : Polynomial K)] i)) =
        ![t, (1 : K)] := by
      funext i; fin_cases i <;> simp
    rw [h1, h2]
    rfl
  -- Map roots of p into ProjSpace K 1 via t ↦ [t : 1]
  let mkAff : K → ProjSpace K 1 := fun t => Projectivization.mk K ![t, 1] (by
    intro h0; have := congrFun h0 1; simp at this)
  let ptInf : ProjSpace K 1 := Projectivization.mk K ![1, 0] (by
    intro h0; have := congrFun h0 0; simp at this)
  let affRoots : Finset (ProjSpace K 1) := p.roots.toFinset.image mkAff
  have hAff_card : affRoots.card ≤ p.natDegree := by
    calc
      affRoots.card ≤ p.roots.toFinset.card := Finset.card_image_le
      _ ≤ p.roots.card := Multiset.toFinset_card_le _
      _ ≤ p.natDegree := Polynomial.card_roots' p
  -- Check whether ptInf ∈ homogZeroLocus R hR
  by_cases hInf : MvPolynomial.eval ![(1 : K), 0] R = 0
  · -- Then coeff of X_0^B in R is 0, so p.natDegree ≤ B - 1 and B ≥ 1
    have hR10 : R.coeff (Finsupp.single 0 B + Finsupp.single 1 0) = 0 := by
      have h1 : MvPolynomial.eval ![(1 : K), 0] R =
          R.coeff (Finsupp.single 0 B + Finsupp.single 1 0) := by
        conv_lhs => rw [R.as_sum]
        rw [map_sum]
        let μB : Fin 2 →₀ ℕ := Finsupp.single 0 B + Finsupp.single 1 0
        by_cases hmem : μB ∈ R.support
        · rw [Finset.sum_eq_single μB]
          · rw [MvPolynomial.eval_monomial,
              Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
              Fin.prod_univ_two]
            simp [μB]
          · intro μ hμ hne
            have hsum := hμ_sum μ hμ
            have h1pos : μ 1 ≠ 0 := by
              intro h10
              apply hne
              ext i; fin_cases i
              · simp [μB]; omega
              · simp [μB, h10]
            rw [MvPolynomial.eval_monomial,
              Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
              Fin.prod_univ_two]
            simp [zero_pow h1pos]
          · intro hnot; exact absurd hmem hnot
        · rw [Finset.sum_eq_zero]
          · exact (MvPolynomial.notMem_support_iff.mp hmem).symm
          · intro μ hμ
            have hsum := hμ_sum μ hμ
            have h1pos : μ 1 ≠ 0 := by
              intro h10
              apply hmem
              have heq : μ = μB := by
                ext i; fin_cases i
                · simp [μB]; omega
                · simp [μB, h10]
              exact heq ▸ hμ
            rw [MvPolynomial.eval_monomial,
              Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
              Fin.prod_univ_two]
            simp [zero_pow h1pos]
      rwa [← h1]
    have hB_pos : 1 ≤ B := by
      by_contra h0
      have hB0 : B = 0 := by omega
      subst hB0
      have hpc : p.coeff 0 = 0 := by rw [hp_coeff 0, ite_eq_left le_rfl]; simpa using hR10
      have hp0 : p = 0 := by
        ext k
        by_cases hk : k = 0
        · subst hk; exact hpc
        · rw [hp_coeff k, ite_eq_right (by omega), Polynomial.coeff_zero]
      exact hp_ne hp0
    have hp_deg_lt : p.natDegree ≤ B - 1 := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
      by_cases hkB : k = B
      · subst hkB
        rw [hp_coeff k, ite_eq_left le_rfl, Nat.sub_self]
        exact hR10
      · rw [hp_coeff k, ite_eq_right (by omega)]
    have hsub : homogZeroLocus R hR ⊆ ((insert ptInf affRoots : Finset (ProjSpace K 1)) : Set (ProjSpace K 1)) := by
      intro P hP
      refine Projectivization.ind (fun v hv hPv => ?_) P hP
      have hRv : MvPolynomial.eval v R = 0 := hPv
      by_cases hv1 : v 1 = 0
      · have hv0 : v 0 ≠ 0 := by
          intro h0; apply hv; funext i; fin_cases i <;> assumption
        have hPeq : Projectivization.mk K v hv = ptInf := by
          dsimp [ptInf]
          rw [Projectivization.mk_eq_mk_iff]
          refine ⟨Units.mk0 (v 0) hv0, ?_⟩
          funext i; fin_cases i <;> simp [hv1]
        rw [hPeq]
        exact Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
      · have hPeq : Projectivization.mk K v hv = mkAff (v 0 / v 1) := by
          dsimp [mkAff]
          rw [Projectivization.mk_eq_mk_iff]
          refine ⟨Units.mk0 (v 1) hv1, ?_⟩
          funext i; fin_cases i
          · simp [mul_div_cancel₀ _ hv1]
          · simp
        rw [hPeq]
        refine Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨v 0 / v 1, ?_, rfl⟩))
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hp_ne, Polynomial.IsRoot.def, hp_eval]
        have hvec : ![v 0 / v 1, (1 : K)] = (v 1)⁻¹ • v := by
          funext i; fin_cases i
          · simp [div_eq_inv_mul]
          · simp [inv_mul_cancel₀ hv1]
        rw [hvec, eval_smul_of_isHomogeneous hR, hRv, mul_zero]
    refine ⟨(insert ptInf affRoots).finite_toSet.subset hsub, ?_⟩
    calc
      Set.ncard (homogZeroLocus R hR)
          ≤ Set.ncard ((insert ptInf affRoots : Finset (ProjSpace K 1)) : Set (ProjSpace K 1)) :=
            Set.ncard_le_ncard hsub (insert ptInf affRoots).finite_toSet
      _ = (insert ptInf affRoots).card := Set.ncard_coe_finset _
      _ ≤ affRoots.card + 1 := Finset.card_insert_le _ _
      _ ≤ (B - 1) + 1 := by omega
      _ = B := by omega
  · -- R(1, 0) ≠ 0, so ptInf ∉ homogZeroLocus R hR
    have hsub : homogZeroLocus R hR ⊆ (affRoots : Set (ProjSpace K 1)) := by
      intro P hP
      refine Projectivization.ind (fun v hv hPv => ?_) P hP
      have hRv : MvPolynomial.eval v R = 0 := hPv
      have hv1 : v 1 ≠ 0 := by
        intro hv1
        have hv0 : v 0 ≠ 0 := by
          intro h0; apply hv; funext i; fin_cases i <;> assumption
        have hvec : v = (v 0) • ![(1 : K), 0] := by
          funext i; fin_cases i <;> simp [hv1]
        rw [hvec, eval_smul_of_isHomogeneous hR] at hRv
        exact hInf ((mul_eq_zero.mp hRv).resolve_left (pow_ne_zero B hv0))
      have hPeq : Projectivization.mk K v hv = mkAff (v 0 / v 1) := by
        dsimp [mkAff]
        rw [Projectivization.mk_eq_mk_iff]
        refine ⟨Units.mk0 (v 1) hv1, ?_⟩
        funext i; fin_cases i
        · simp [mul_div_cancel₀ _ hv1]
        · simp
      rw [hPeq]
      refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨v 0 / v 1, ?_, rfl⟩)
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hp_ne, Polynomial.IsRoot.def, hp_eval]
      have hvec : ![v 0 / v 1, (1 : K)] = (v 1)⁻¹ • v := by
        funext i; fin_cases i
        · simp [div_eq_inv_mul]
        · simp [inv_mul_cancel₀ hv1]
      rw [hvec, eval_smul_of_isHomogeneous hR, hRv, mul_zero]
    refine ⟨affRoots.finite_toSet.subset hsub, ?_⟩
    calc
      Set.ncard (homogZeroLocus R hR)
          ≤ Set.ncard (affRoots : Set (ProjSpace K 1)) :=
            Set.ncard_le_ncard hsub affRoots.finite_toSet
      _ = affRoots.card := Set.ncard_coe_finset _
      _ ≤ B := le_trans hAff_card hp_deg

theorem sec_6_block_avoidance_and_vojta_budget_proved :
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
      (homogZeroLocus R hR).Finite ∧ Set.ncard (homogZeroLocus R hR) ≤ B) := by
  refine ⟨fun E hEne hEdeg Good hStep => block_avoidance_induction Good hStep _ E hEne hEdeg,
    ?_, fun R hRne hR => binary_form_root_bound R hRne hR⟩
  intro ε η M C_add m hε hη hm hM hlt
  have hpos : 0 < ε * (m : ℝ) * η := by positivity
  have h1 : 4 * C_add < M * (ε * (m : ℝ) * η) := (div_lt_iff₀ hpos).mp hM
  linarith

/-! ### 3. Theorem 1.1 — Per-Stratum Dynamical Non-Density Deduction -/

theorem thm_1_1_per_stratum_nondensity_proved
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
        MvPolynomial.eval v R = 0 := by
  classical
  let M0 : ℝ := max (interpM N d : ℝ) (4 * (S.C_add : ℝ) / ((S.eps : ℝ) * S.m * (interpEta N d : ℝ)))
  have hBmax_pos : 1 ≤ max (interpBPrime N d S.b_B) S.B_north := le_trans S.hBnorth (le_max_right _ _)
  by_cases hLarge : M0 < S.M
  · -- Case 1: M > M0; deduce ¬ IsBDenseOver by block amplification + Vojta budget contradiction
    have hNotDense : ¬ IsBDenseOver K K (interpBPrime N d S.b_B)
        {v : Fin (N + 1) → K | ∃ hv : v ≠ 0,
          canonicalHeight f.toFun absLogHeight d (Projectivization.mk K v hv) ≤ (S.c_B : ℝ) * S.M} := by
      intro hDense
      let Good : (Fin (N + 3) → Fin (N + 1) → K) → Prop := fun x =>
        ∃ hx : ∀ t, x t ≠ 0,
          (∀ t, canonicalHeight f.toFun absLogHeight d (Projectivization.mk K (x t) (hx t)) ≤
            (d : ℝ) * (S.c_B : ℝ) * S.M) ∧
          (interpEta N d : ℝ) * S.M ≤ absLogHeightTuple (tupleToBalanced x)
      have hStep : ∀ P : MvPolynomial (Fin (N + 3) × Fin (N + 1)) K,
          P ≠ 0 → HasPartialHomogDegLe P S.b_B →
          ∃ x : Fin (N + 3) → Fin (N + 1) → K, Good x ∧ evalBlocks P x ≠ 0 := by
        intro P hPne hPdeg
        rcases hBlock hLarge hDense P hPne hPdeg with ⟨x, hx, hht, hbal, hne⟩
        exact ⟨x, ⟨hx, hht, hbal⟩, hne⟩
      rcases block_avoidance_induction Good hStep S.m S.E_F S.hEF_ne S.hEF_deg with
        ⟨xs, hxsGood, hEFne⟩
      choose hxs_ne hxs_ht hxs_bal using hxsGood
      have hVojta := S.hVojta xs hxs_ne hxs_ht hEFne
      -- Lower bound LHS of Vojta by eps * m * eta * M
      have heps_pos : (0 : ℝ) < (S.eps : ℝ) := by exact_mod_cast S.heps
      have hη_pos : (0 : ℝ) < (interpEta N d : ℝ) := by
        unfold interpEta
        have hq : 2 ≤ coeffSpaceDim N d := by
          unfold coeffSpaceDim homogDim
          have hch : 1 ≤ (N + d).choose N := Nat.choose_pos (by omega)
          nlinarith
        have hq1 : (0 : ℚ) < ((coeffSpaceDim N d - 1 : ℕ) : ℚ) := by
          exact_mod_cast (show 0 < coeffSpaceDim N d - 1 by omega)
        have : (0 : ℚ) < ((N + 1 : ℕ) : ℚ) / (2 * ((coeffSpaceDim N d - 1 : ℕ) : ℚ) * ((d + 1 : ℕ) : ℚ)) := by
          positivity
        exact_mod_cast this
      have hLHS : (S.eps : ℝ) * (S.m : ℝ) * (interpEta N d : ℝ) * S.M ≤
          (S.eps : ℝ) * ∑ j : Fin S.m, absLogHeightTuple (tupleToBalanced (xs j)) := by
        have hsum : (S.m : ℝ) * ((interpEta N d : ℝ) * S.M) ≤
            ∑ j : Fin S.m, absLogHeightTuple (tupleToBalanced (xs j)) := by
          calc
            (S.m : ℝ) * ((interpEta N d : ℝ) * S.M)
                = ∑ _j : Fin S.m, (interpEta N d : ℝ) * S.M := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            _ ≤ ∑ j : Fin S.m, absLogHeightTuple (tupleToBalanced (xs j)) :=
                  Finset.sum_le_sum fun j _ => hxs_bal j
        have := mul_le_mul_of_nonneg_left hsum (le_of_lt heps_pos)
        linarith
      -- Upper bound each of the three M-terms by (eps * m * eta / 4) * M
      have hMpos : (0 : ℝ) < S.M := by linarith [S.hM_pos]
      have hT1 : (S.C_S : ℝ) * S.M < ((S.eps : ℝ) * S.m * (interpEta N d : ℝ) / 4) * S.M := by
        have hp1 : (S.C_S : ℝ) < (S.eps : ℝ) * S.m * (interpEta N d : ℝ) / 4 := by
          exact_mod_cast S.hParam1
        exact mul_lt_mul_of_pos_right hp1 hMpos
      have hT2 : (((N + 1 : ℚ) + S.eps * balancedDeg (N + 1) : ℚ) : ℝ) *
          ∑ j : Fin S.m, ∑ t : Fin (N + 3),
            canonicalHeight f.toFun absLogHeight d (Projectivization.mk K (xs j t) (hxs_ne j t)) <
          ((S.eps : ℝ) * S.m * (interpEta N d : ℝ) / 4) * S.M := by
        have ha_pos : (0 : ℝ) < (((N + 1 : ℚ) + S.eps * balancedDeg (N + 1) : ℚ) : ℝ) := by
          have : (0 : ℚ) < (N + 1 : ℚ) + S.eps * balancedDeg (N + 1) := by
            have := S.heps; positivity
          exact_mod_cast this
        have hsum_le : ∑ j : Fin S.m, ∑ t : Fin (N + 3),
            canonicalHeight f.toFun absLogHeight d (Projectivization.mk K (xs j t) (hxs_ne j t)) ≤
            (S.m : ℝ) * (N + 3 : ℝ) * ((d : ℝ) * (S.c_B : ℝ) * S.M) := by
          calc
            ∑ j : Fin S.m, ∑ t : Fin (N + 3),
                canonicalHeight f.toFun absLogHeight d (Projectivization.mk K (xs j t) (hxs_ne j t))
                ≤ ∑ _j : Fin S.m, ∑ _t : Fin (N + 3), (d : ℝ) * (S.c_B : ℝ) * S.M :=
                  Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun t _ => hxs_ht j t
            _ = (S.m : ℝ) * ((N + 3 : ℕ) : ℝ) * ((d : ℝ) * (S.c_B : ℝ) * S.M) := by
                  simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
            _ = (S.m : ℝ) * (N + 3 : ℝ) * ((d : ℝ) * (S.c_B : ℝ) * S.M) := by push_cast; ring
        have hbud : (((N + 1 : ℚ) + S.eps * balancedDeg (N + 1) : ℚ) : ℝ) * (N + 3 : ℝ) *
            (d : ℝ) * (S.c_B : ℝ) < (S.eps : ℝ) * (interpEta N d : ℝ) / 4 := by
          exact_mod_cast S.hcB_budget
        have hm_pos : (0 : ℝ) < (S.m : ℝ) := by exact_mod_cast (show 0 < S.m by have := S.hm; omega)
        have hmul1 := mul_le_mul_of_nonneg_left hsum_le (le_of_lt ha_pos)
        have hmul2 := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hbud hm_pos) hMpos
        linarith
      have hT3 : ((S.C_F * S.lam +
          ((N + 1 : ℚ) + S.eps * balancedDeg (N + 1)) * S.C_2 * (N + 3) * S.m * ((d : ℚ) ^ S.k)⁻¹ : ℚ) : ℝ) * S.M <
          ((S.eps : ℝ) * S.m * (interpEta N d : ℝ) / 4) * S.M := by
        have hp2 : ((S.C_F * S.lam +
            ((N + 1 : ℚ) + S.eps * balancedDeg (N + 1)) * S.C_2 * (N + 3) * S.m * ((d : ℚ) ^ S.k)⁻¹ : ℚ) : ℝ) <
            (S.eps : ℝ) * S.m * (interpEta N d : ℝ) / 4 := by
          exact_mod_cast S.hParam2
        exact mul_lt_mul_of_pos_right hp2 hMpos
      have hStrict : (S.eps : ℝ) * S.m * (interpEta N d : ℝ) * S.M <
          (3 / 4 : ℝ) * ((S.eps : ℝ) * S.m * (interpEta N d : ℝ) * S.M) + (S.C_add : ℝ) := by
        linarith
      have hM_gt2 : 4 * (S.C_add : ℝ) / ((S.eps : ℝ) * S.m * (interpEta N d : ℝ)) < S.M :=
        lt_of_le_of_lt (le_max_right _ _) hLarge
      have hpos : 0 < (S.eps : ℝ) * (S.m : ℝ) * (interpEta N d : ℝ) := by
        have hm_pos : (0 : ℝ) < (S.m : ℝ) := by exact_mod_cast (show 0 < S.m by have := S.hm; omega)
        positivity
      have h1 : 4 * (S.C_add : ℝ) < S.M * ((S.eps : ℝ) * (S.m : ℝ) * (interpEta N d : ℝ)) :=
        (div_lt_iff₀ hpos).mp hM_gt2
      linarith
    -- Unpack ¬ IsBDenseOver
    unfold IsBDenseOver at hNotDense
    push Not at hNotDense
    rcases hNotDense with ⟨P, hPne, ⟨degP, hdegP_le, hPhom⟩, hPvan⟩
    by_cases hdeg0 : degP = 0
    · refine ⟨MvPolynomial.X 0 * P, 1, mul_ne_zero (MvPolynomial.X_ne_zero 0) hPne,
        le_rfl, hBmax_pos, ?_, fun v hv hht => ?_⟩
      · subst hdeg0
        simpa using (MvPolynomial.isHomogeneous_X K (0 : Fin (N + 1))).mul hPhom
      · have hv0 : MvPolynomial.eval v P = 0 := by
          simpa [Algebra.algebraMap_self] using hPvan v ⟨hv, hht⟩
        rw [map_mul, hv0, mul_zero]
    · refine ⟨P, degP, hPne, Nat.pos_of_ne_zero hdeg0, le_trans hdegP_le (le_max_left _ _),
        hPhom, fun v hv hht => ?_⟩
      simpa [Algebra.algebraMap_self] using hPvan v ⟨hv, hht⟩
  · -- Case 2: M ≤ M0; use Northcott finiteness and build product of linear forms
    have hMle : S.M ≤ M0 := not_lt.mp hLarge
    rcases S.hNorthcott hMle with ⟨hTfin, hTcard⟩
    let Tfin : Finset (ProjSpace K N) := hTfin.toFinset
    have hCard_le : Tfin.card ≤ S.B_north := by
      rwa [← Set.ncard_coe_finset Tfin, Set.Finite.coe_toFinset]
    by_cases hEmpty : Tfin = ∅
    · refine ⟨MvPolynomial.X 0, 1, MvPolynomial.X_ne_zero 0, le_rfl, hBmax_pos,
        MvPolynomial.isHomogeneous_X K 0, fun v hv hht => ?_⟩
      exfalso
      have hmem : Projectivization.mk K v hv ∈ Tfin := hTfin.mem_toFinset.mpr hht
      rw [hEmpty] at hmem
      exact Finset.notMem_empty _ hmem
    · -- For each P ∈ Tfin, construct a nonzero homogeneous linear form L_P vanishing at P
      have hLin : ∀ P : ProjSpace K N,
          ∃ L : MvPolynomial (Fin (N + 1)) K,
            L ≠ 0 ∧ L.IsHomogeneous 1 ∧
            ∀ (v : Fin (N + 1) → K) (hv : v ≠ 0),
              Projectivization.mk K v hv = P → MvPolynomial.eval v L = 0 := by
        intro P
        refine Projectivization.ind (fun u hu => ?_) P
        obtain ⟨i, hi⟩ : ∃ i : Fin (N + 1), u i ≠ 0 := Function.ne_iff.mp hu
        let j : Fin (N + 1) := if i = 0 then ⟨1, by omega⟩ else 0
        have hij : j ≠ i := by
          dsimp [j]
          split_ifs with h0
          · subst h0; intro heq; exact absurd (congrArg Fin.val heq) (by simp)
          · exact Ne.symm h0
        let L : MvPolynomial (Fin (N + 1)) K :=
          MvPolynomial.C (u j) * MvPolynomial.X i - MvPolynomial.C (u i) * MvPolynomial.X j
        have hLhom : L.IsHomogeneous 1 := by
          have h1 : (MvPolynomial.C (u j) * MvPolynomial.X i).IsHomogeneous 1 := by
            simpa using (MvPolynomial.isHomogeneous_C (Fin (N + 1)) (u j)).mul
              (MvPolynomial.isHomogeneous_X K i)
          have h2 : (MvPolynomial.C (u i) * MvPolynomial.X j).IsHomogeneous 1 := by
            simpa using (MvPolynomial.isHomogeneous_C (Fin (N + 1)) (u i)).mul
              (MvPolynomial.isHomogeneous_X K j)
          exact h1.sub h2
        refine ⟨L, ?_, hLhom, ?_⟩
        · intro hL0
          have hc := congrArg (fun p : MvPolynomial (Fin (N + 1)) K =>
            p.coeff (Finsupp.single j 1)) hL0
          have hne : Finsupp.single i 1 ≠ Finsupp.single j 1 := by
            intro heq
            have h1 := congrArg (fun f : Fin (N + 1) →₀ ℕ => f j) heq
            simp [hij] at h1
          simp only [L, MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
            AddMonoidAlgebra.coeff_zero] at hc
          simp only [hne, ↓reduceIte, mul_zero, mul_one, zero_sub] at hc
          change -u i = 0 at hc
          exact hi (neg_eq_zero.mp hc)
        · intro v hv hmk
          rcases (Projectivization.mk_eq_mk_iff K _ _ _ _).mp hmk with ⟨t, ht⟩
          rw [← ht, show (t • u : Fin (N + 1) → K) = (t : K) • u from rfl,
            eval_smul_of_isHomogeneous hLhom]
          have hev : MvPolynomial.eval u L = 0 := by simp [L]; ring
          rw [hev, mul_zero]
      choose L hLne hLhom hLvan using hLin
      let R : MvPolynomial (Fin (N + 1)) K := ∏ P ∈ Tfin, L P
      have hRne : R ≠ 0 := Finset.prod_ne_zero_iff.mpr fun P _ => hLne P
      have hRhom : R.IsHomogeneous Tfin.card := by
        have h1 : R.IsHomogeneous (∑ _P ∈ Tfin, 1) :=
          MvPolynomial.IsHomogeneous.prod Tfin L (fun _ => 1) (fun P _ => hLhom P)
        simpa using h1
      have hCard_pos : 1 ≤ Tfin.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hEmpty)
      refine ⟨R, Tfin.card, hRne, hCard_pos, le_trans hCard_le (le_max_right _ _), hRhom,
        fun v hv hht => ?_⟩
      have hmem : Projectivization.mk K v hv ∈ Tfin := hTfin.mem_toFinset.mpr hht
      dsimp only [R]
      rw [map_prod]
      exact Finset.prod_eq_zero hmem (hLvan (Projectivization.mk K v hv) v hv rfl)

end MortonSilvermanPlane.Proofs
