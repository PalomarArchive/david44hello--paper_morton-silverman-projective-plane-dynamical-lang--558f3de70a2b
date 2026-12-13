-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MortonSilvermanPlane.Defs.Basic
public import Mathlib.Order.WellFoundedSet
public import Mathlib.RingTheory.Noetherian.Basic

/-!
# Universal Noetherian Stabilization & Uniform Dynamical Lang (Section 7.1 & Theorem 1.2)

Results in this module:
- `sec_7_1_orbit_chain_stabilization_proved`
- `sec_7_1_bezout_potential_bound_proved`
- `thm_1_2_dynamical_lang_from_stabilization_proved`
-/

@[expose] public section

open scoped BigOperators
open MortonSilvermanPlane

namespace MortonSilvermanPlane.Proofs

private lemma iter_height_eq {α : Type*} (f : α → α) (hh : α → ℝ) (d : ℕ)
    (hscale : ∀ x, hh (f x) = (d : ℝ) * hh x) (i : ℕ) (x : α) :
    hh (f^[i] x) = (d : ℝ) ^ i * hh x := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', hscale, ih, pow_succ']
    ring

/-- **Section 7.1, Step 1 (Orbit-intersection stabilization, Noetherian ascending chains, and
small-height containment).** -/
theorem sec_7_1_orbit_chain_stabilization_proved :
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
      {x | hh x ≤ (c / (d : ℝ) ^ l) * M} ⊆ orbitIntersect f Z l) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro α f Z l1 l2 hle x hx i hi
    exact hx i (le_trans hi hle)
  · intro α f Z l hstab
    have hinv : f '' orbitIntersect f Z l ⊆ orbitIntersect f Z l := by
      rintro _ ⟨x, hx, rfl⟩
      have hx1 : x ∈ orbitIntersect f Z (l + 1) := by rwa [hstab]
      intro i hi
      rw [← Function.iterate_succ_apply f i x]
      exact hx1 (i + 1) (Nat.add_le_add_right hi 1)
    refine ⟨hinv, ?_⟩
    intro j hj
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
    induction k with
    | zero => simp
    | succ k ih =>
      refine Set.Subset.antisymm (fun x hx i hi => hx i (by omega)) ?_
      intro x hx i hi
      rcases Nat.eq_or_lt_of_le hi with rfl | hlt
      · have hx' : x ∈ orbitIntersect f Z (l + k) := (ih (Nat.le_add_right l k)).symm ▸ hx
        have hfx : f x ∈ orbitIntersect f Z l := hinv ⟨x, hx, rfl⟩
        have hfx' : f x ∈ orbitIntersect f Z (l + k) := (ih (Nat.le_add_right l k)).symm ▸ hfx
        have hmem := hfx' (l + k) le_rfl
        rwa [← Function.iterate_succ_apply f (l + k) x] at hmem
      · exact ((ih (Nat.le_add_right l k)).symm ▸ hx) i (by omega)
  · intro R _ _ I hmono
    let f : ℕ →o Ideal R := ⟨I, hmono⟩
    rcases monotone_stabilizes_iff_noetherian.mpr inferInstance f with ⟨l, hl⟩
    exact ⟨l, fun j hj => (hl j hj).symm⟩
  · intro α f hh Z d l c M hd hc hM hscale hsub x hx i hi
    apply hsub
    change hh (f^[i] x) ≤ c * M
    rw [iter_height_eq f hh d hscale i x]
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hdi_pos : (0 : ℝ) < (d : ℝ) ^ i := pow_pos hd_pos i
    have hdl_pos : (0 : ℝ) < (d : ℝ) ^ l := pow_pos hd_pos l
    have hpow_le : (d : ℝ) ^ i ≤ (d : ℝ) ^ l :=
      pow_le_pow_right₀ (by exact_mod_cast hd) hi
    have hstep : (d : ℝ) ^ i * hh x ≤ (d : ℝ) ^ i * ((c / (d : ℝ) ^ l) * M) :=
      mul_le_mul_of_nonneg_left hx (le_of_lt hdi_pos)
    have hcM_nn : 0 ≤ c * M := mul_nonneg hc hM
    have hratio : (d : ℝ) ^ i * ((c / (d : ℝ) ^ l) * M) ≤ c * M := by
      have h1 : (d : ℝ) ^ i * ((c / (d : ℝ) ^ l) * M) = ((d : ℝ) ^ i / (d : ℝ) ^ l) * (c * M) := by
        ring
      rw [h1]
      have hdiv_le : (d : ℝ) ^ i / (d : ℝ) ^ l ≤ 1 := (div_le_one hdl_pos).mpr hpow_le
      nlinarith
    exact le_trans hstep hratio

private lemma bezoutPotential_append (L : ℕ) (l1 l2 : List (ℕ × ℕ)) :
    bezoutPotential L (l1 ++ l2) = bezoutPotential L l1 + bezoutPotential L l2 := by
  simp [bezoutPotential, List.map_append, List.sum_append]

private lemma bezoutPotential_single_step (L : ℕ) (c : ℕ × ℕ) (ch : List (ℕ × ℕ))
    (hstep : ch = [c] ∨ ch = [] ∨
      (1 ≤ c.1 ∧ (∀ c' ∈ ch, c'.1 = c.1 - 1) ∧ (ch.map Prod.snd).sum ≤ c.2 * L)) :
    bezoutPotential L ch ≤ c.2 * L ^ c.1 := by
  rcases hstep with rfl | rfl | ⟨hc1, hdim, hdeg⟩
  · simp [bezoutPotential]
  · simp [bezoutPotential]
  · have hmap : (ch.map (fun c' => c'.2 * L ^ c'.1)).sum =
        (ch.map Prod.snd).sum * L ^ (c.1 - 1) := by
      clear hdeg
      induction ch with
      | nil => simp
      | cons a tl ih =>
        have ha : a.1 = c.1 - 1 := hdim a (by simp)
        have htl : ∀ c' ∈ tl, c'.1 = c.1 - 1 := fun c' hc' => hdim c' (by simp [hc'])
        simp only [List.map_cons, List.sum_cons, ha, ih htl]
        ring
    change (ch.map (fun c' => c'.2 * L ^ c'.1)).sum ≤ c.2 * L ^ c.1
    rw [hmap]
    calc
      (ch.map Prod.snd).sum * L ^ (c.1 - 1)
          ≤ (c.2 * L) * L ^ (c.1 - 1) := Nat.mul_le_mul_right _ hdeg
      _ = c.2 * (L * L ^ (c.1 - 1)) := by ring
      _ = c.2 * L ^ c.1 := by
            conv_rhs => rw [← Nat.sub_add_cancel hc1]
            rw [pow_succ']

private lemma sum_deg_le_bezoutPotential (L : ℕ) (hL : 1 ≤ L) (comps : List (ℕ × ℕ)) :
    (comps.map Prod.snd).sum ≤ bezoutPotential L comps := by
  induction comps with
  | nil => simp [bezoutPotential]
  | cons c tl ih =>
    simp only [bezoutPotential, List.map_cons, List.sum_cons] at ih ⊢
    have hpow : 1 ≤ L ^ c.1 := Nat.one_le_pow c.1 L hL
    have hterm : c.2 ≤ c.2 * L ^ c.1 := Nat.le_mul_of_pos_right c.2 hpow
    omega

/-- **Section 7.1, Step 2 (Bézout degree-dimension potential monotonicity, §7.1).** -/
theorem sec_7_1_bezout_potential_bound_proved
    (N B d lStar : ℕ) (hN : 1 ≤ N) (hB : 1 ≤ B) (hd : 1 ≤ d) :
    let L := B * d ^ lStar
    let bStar := B ^ N * d ^ (lStar * (N - 1))
    (∀ before after, IsBezoutStep L before after →
      bezoutPotential L after ≤ bezoutPotential L before) ∧
    (∀ (k : ℕ) (chain : Fin (k + 1) → List (ℕ × ℕ)),
      (∀ c ∈ chain 0, c.1 = N - 1) →
      ((chain 0).map Prod.snd).sum ≤ B →
      (∀ i : Fin k, IsBezoutStep L (chain i.castSucc) (chain i.succ)) →
      ((chain (Fin.last k)).map Prod.snd).sum ≤ bStar) := by
  dsimp only
  set L := B * d ^ lStar
  set bStar := B ^ N * d ^ (lStar * (N - 1))
  have hstep_mono : ∀ before after, IsBezoutStep L before after →
      bezoutPotential L after ≤ bezoutPotential L before := by
    rintro before after ⟨childLists, rfl, hfor⟩
    induction hfor with
    | nil => simp [bezoutPotential]
    | @cons c ch before' childLists' hhead _ ih =>
      simp only [List.flatten_cons, bezoutPotential_append]
      have h1 := bezoutPotential_single_step L c ch hhead
      change bezoutPotential L ch + bezoutPotential L childLists'.flatten ≤
        c.2 * L ^ c.1 + bezoutPotential L before'
      omega
  refine ⟨hstep_mono, ?_⟩
  intro k chain hdim0 hdeg0 hsteps
  have hchain_le : ∀ j : ℕ, (hj : j ≤ k) →
      bezoutPotential L (chain ⟨j, by omega⟩) ≤ bezoutPotential L (chain 0) := by
    intro j
    induction j with
    | zero => intro _; exact le_rfl
    | succ j ih =>
      intro hj
      have hprev := ih (by omega)
      have hs := hstep_mono _ _ (hsteps ⟨j, by omega⟩)
      exact le_trans hs hprev
  have hlast_le := hchain_le k le_rfl
  have hpot0 : bezoutPotential L (chain 0) = ((chain 0).map Prod.snd).sum * L ^ (N - 1) := by
    have haux : ∀ (xs : List (ℕ × ℕ)), (∀ c ∈ xs, c.1 = N - 1) →
        bezoutPotential L xs = (xs.map Prod.snd).sum * L ^ (N - 1) := by
      intro xs
      induction xs with
      | nil => intro _; simp [bezoutPotential]
      | cons c tl ih =>
        intro hxs
        have hc : c.1 = N - 1 := hxs c (by simp)
        have htl : ∀ c' ∈ tl, c'.1 = N - 1 := fun c' hc' => hxs c' (by simp [hc'])
        change c.2 * L ^ c.1 + bezoutPotential L tl = (c.2 + (tl.map Prod.snd).sum) * L ^ (N - 1)
        rw [hc, ih htl]
        ring
    exact haux (chain 0) hdim0
  have hL_pos : 1 ≤ L := by
    dsimp only [L]
    exact Nat.mul_pos hB (Nat.one_le_pow lStar d hd)
  have hB_pow : B * L ^ (N - 1) = bStar := by
    dsimp only [L, bStar]
    rw [mul_pow, ← pow_mul]
    calc
      B * (B ^ (N - 1) * d ^ (lStar * (N - 1)))
          = (B * B ^ (N - 1)) * d ^ (lStar * (N - 1)) := by ring
      _ = B ^ N * d ^ (lStar * (N - 1)) := by
            have hBN : B * B ^ (N - 1) = B ^ N := by
              conv_rhs => rw [← Nat.sub_add_cancel hN]
              rw [pow_succ']
            rw [hBN]
  calc
    ((chain (Fin.last k)).map Prod.snd).sum
        ≤ bezoutPotential L (chain (Fin.last k)) := sum_deg_le_bezoutPotential L hL_pos _
    _ ≤ bezoutPotential L (chain 0) := hlast_le
    _ = ((chain 0).map Prod.snd).sum * L ^ (N - 1) := hpot0
    _ ≤ B * L ^ (N - 1) := Nat.mul_le_mul_right _ hdeg0
    _ = bStar := hB_pow

/-- **Theorem 1.2(2) (Uniform Dynamical Lang chain from forward-invariant stabilization, §7.1).** -/
theorem thm_1_2_dynamical_lang_from_stabilization_proved
    {α : Type*} (f : α → α) (hh : α → ℝ) (W : Set α)
    (c' C_mod M hMod : ℝ)
    (hc' : 0 < c') (hCmod : 1 ≤ C_mod) (hM : 1 ≤ M)
    (hMod_le : hMod ≤ C_mod * M)
    (hW_inv : f '' W ⊆ W)
    (hSmall : ∀ P, hh P ≤ c' * M → P ∈ W)
    (P : α) (hDense : ¬ forwardOrbit f P ⊆ W) :
    c' * M < hh P ∧ (c' / C_mod) * max 1 hMod ≤ c' * M := by
  constructor
  · by_contra hle
    push Not at hle
    have hP : P ∈ W := hSmall P hle
    have horbit : ∀ m : ℕ, f^[m] P ∈ W := by
      intro m
      induction m with
      | zero => simpa using hP
      | succ m ih =>
        rw [Function.iterate_succ_apply']
        exact hW_inv ⟨f^[m] P, ih, rfl⟩
    apply hDense
    rintro _ ⟨m, rfl⟩
    exact horbit m
  · have hCmod_pos : 0 < C_mod := lt_of_lt_of_le zero_lt_one hCmod
    have h1_le : 1 ≤ C_mod * M := by nlinarith
    have hmax_le : max 1 hMod ≤ C_mod * M := max_le h1_le hMod_le
    have hdiv_nn : 0 ≤ c' / C_mod := div_nonneg (le_of_lt hc') (le_of_lt hCmod_pos)
    calc
      (c' / C_mod) * max 1 hMod
          ≤ (c' / C_mod) * (C_mod * M) := mul_le_mul_of_nonneg_left hmax_le hdiv_nn
      _ = c' * M := by field_simp [ne_of_gt hCmod_pos]

end MortonSilvermanPlane.Proofs
