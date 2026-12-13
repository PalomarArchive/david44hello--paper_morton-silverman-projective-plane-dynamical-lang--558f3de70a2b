-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MortonSilvermanPlane.Defs.Basic

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Nat.Choose.Basic

/-!
# Proofs: Balanced `SL_n`-Invariant Projective Frames (Lemma 5.1)

Proves:
* `lem_5_1_1_balanced_tuple_multidegree_and_sl_invariance_proved`
* `lem_5_1_2_frame_projectivity_and_height_proved`
* `lem_5_1_frame_nondegeneracy_deg_proved`
-/

@[expose] public section

open scoped BigOperators Matrix
open MortonSilvermanPlane

namespace MortonSilvermanPlane.Proofs

/-! ### 1. Basic `colDet` and `bracketReplace` Identities -/

private lemma colDet_eq_det_of {R : Type*} [CommRing R] {n : ℕ} (V : Fin n → Fin n → R) :
    colDet V = (Matrix.of (fun r c => V c r)).det := rfl

private lemma colDet_mulVec {R : Type*} [CommRing R] {n : ℕ}
    (g : Matrix (Fin n) (Fin n) R) (V : Fin n → Fin n → R) :
    colDet (fun i => g *ᵥ V i) = g.det * colDet V := by
  unfold colDet
  have hmat : Matrix.of (fun r c => (g *ᵥ V c) r) = g * Matrix.of (fun r c => V c r) := by
    ext r c
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [hmat, Matrix.det_mul]

private lemma colDet_update_smul {R : Type*} [CommRing R] {n : ℕ}
    (V : Fin n → Fin n → R) (k : Fin n) (c : R) :
    colDet (Function.update V k (c • V k)) = c * colDet V := by
  unfold colDet
  have hmat : Matrix.of (fun r j => Function.update V k (c • V k) j r) =
      (Matrix.of (fun r j => V j r)).updateCol k (c • fun r => V k r) := by
    ext r j
    by_cases h : j = k
    · subst h; simp
    · simp [h]
  rw [hmat, Matrix.det_updateCol_smul]
  congr 2
  ext r j
  by_cases h : j = k
  · subst h; simp
  · simp [h]

private lemma bracketReplace_mulVec {R : Type*} [CommRing R] {n : ℕ}
    (g : Matrix (Fin n) (Fin n) R) (V : Fin n → Fin n → R) (i : Fin n) (y : Fin n → R) :
    bracketReplace (fun j => g *ᵥ V j) i (g *ᵥ y) = g.det * bracketReplace V i y := by
  unfold bracketReplace
  have hupd : Function.update (fun j => g *ᵥ V j) i (g *ᵥ y) =
      fun j => g *ᵥ Function.update V i y j := by
    funext j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  rw [hupd, colDet_mulVec]

private lemma bracketReplace_update_self {R : Type*} [CommRing R] {n : ℕ}
    (V : Fin n → Fin n → R) (k : Fin n) (u y : Fin n → R) :
    bracketReplace (Function.update V k u) k y = bracketReplace V k y := by
  unfold bracketReplace
  rw [Function.update_idem]

private lemma bracketReplace_update_ne {R : Type*} [CommRing R] {n : ℕ}
    (V : Fin n → Fin n → R) {k j : Fin n} (hjk : j ≠ k) (c : R) (y : Fin n → R) :
    bracketReplace (Function.update V k (c • V k)) j y = c * bracketReplace V j y := by
  unfold bracketReplace
  rw [Function.update_comm hjk.symm]
  have h1 : c • V k = c • Function.update V j y k := by
    simp [Function.update_of_ne hjk.symm]
  rw [h1]
  exact colDet_update_smul (Function.update V j y) k c

private lemma bracketReplace_smul_right {R : Type*} [CommRing R] {n : ℕ}
    (V : Fin n → Fin n → R) (i : Fin n) (c : R) (y : Fin n → R) :
    bracketReplace V i (c • y) = c * bracketReplace V i y := by
  unfold bracketReplace
  have h1 : Function.update V i (c • y) =
      Function.update (Function.update V i y) i (c • Function.update V i y i) := by
    simp [Function.update_idem]
  rw [h1]
  exact colDet_update_smul (Function.update V i y) i c

/-! ### 2. Scaling and `SL_n`-Invariance of `frameCoord`, `balDet`, `Ebal`, and `balancedTuple` -/

private lemma frameCoord_mulVec {R : Type*} [CommRing R] {n : ℕ}
    (g : Matrix (Fin n) (Fin n) R) (hg : g.det = 1)
    (V : Fin n → Fin n → R) (w x : Fin n → R) (i : Fin n) :
    frameCoord (fun j => g *ᵥ V j) (g *ᵥ w) (g *ᵥ x) i = frameCoord V w x i := by
  unfold frameCoord
  rw [bracketReplace_mulVec, hg, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [bracketReplace_mulVec, hg, one_mul]

private lemma frameCoord_scale_V {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n)
    (V : Fin n → Fin n → R) (w x : Fin n → R) (k i : Fin n) (c : R) :
    frameCoord (Function.update V k (c • V k)) w x i = c ^ (n - 1) * frameCoord V w x i := by
  unfold frameCoord
  by_cases hki : k = i
  · subst hki
    rw [bracketReplace_update_self]
    have hprod : ∏ j ∈ Finset.univ.erase k, bracketReplace (Function.update V k (c • V k)) j w =
        c ^ (n - 1) * ∏ j ∈ Finset.univ.erase k, bracketReplace V j w := by
      have hcongr : ∏ j ∈ Finset.univ.erase k, bracketReplace (Function.update V k (c • V k)) j w =
          ∏ j ∈ Finset.univ.erase k, (c * bracketReplace V j w) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        exact bracketReplace_update_ne V (Finset.ne_of_mem_erase hj) c w
      rw [hcongr, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k),
        Finset.card_fin]
    rw [hprod]
    ring
  · rw [bracketReplace_update_ne V (Ne.symm hki) c x]
    have hmem : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩
    rw [← Finset.mul_prod_erase _ _ hmem, bracketReplace_update_self]
    have hcongr : ∏ j ∈ (Finset.univ.erase i).erase k,
        bracketReplace (Function.update V k (c • V k)) j w =
        ∏ j ∈ (Finset.univ.erase i).erase k, (c * bracketReplace V j w) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      exact bracketReplace_update_ne V (Finset.ne_of_mem_erase hj) c w
    rw [hcongr, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
    rw [← Finset.mul_prod_erase (Finset.univ.erase i) (fun j => bracketReplace V j w) hmem]
    have hexp : 1 + (n - 1 - 1) = n - 1 := by omega
    calc
      c * bracketReplace V i x *
          (bracketReplace V k w * (c ^ (n - 1 - 1) * ∏ j ∈ (Finset.univ.erase i).erase k, bracketReplace V j w))
          = (c ^ 1 * c ^ (n - 1 - 1)) *
              (bracketReplace V i x * (bracketReplace V k w * ∏ j ∈ (Finset.univ.erase i).erase k, bracketReplace V j w)) := by
              ring
      _ = c ^ (n - 1) * _ := by rw [← pow_add, hexp]

private lemma frameCoord_scale_w {R : Type*} [CommRing R] {n : ℕ}
    (V : Fin n → Fin n → R) (w x : Fin n → R) (i : Fin n) (c : R) :
    frameCoord V (c • w) x i = c ^ (n - 1) * frameCoord V w x i := by
  unfold frameCoord
  have hcongr : ∏ j ∈ Finset.univ.erase i, bracketReplace V j (c • w) =
      ∏ j ∈ Finset.univ.erase i, (c * bracketReplace V j w) :=
    Finset.prod_congr rfl fun j _ => bracketReplace_smul_right V j c w
  rw [hcongr, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
  ring

private lemma frameCoord_scale_x {R : Type*} [CommRing R] {n : ℕ}
    (V : Fin n → Fin n → R) (w x : Fin n → R) (i : Fin n) (c : R) :
    frameCoord V w (c • x) i = c * frameCoord V w x i := by
  unfold frameCoord
  rw [bracketReplace_smul_right]
  ring

private lemma balDet_mulVec {R : Type*} [CommRing R] {n : ℕ}
    (g : Matrix (Fin n) (Fin n) R) (hg : g.det = 1)
    (V : Fin n → Fin n → R) (w x : Fin n → R) (p : Finset (Fin (n + 1))) :
    balDet (fun i => g *ᵥ V i) (g *ᵥ w) (g *ᵥ x) p = balDet V w x p := by
  unfold balDet
  split_ifs with h
  · dsimp only
    set s : Finset (Fin (n + 1)) := Finset.univ \ p
    have hs : s.card = n - 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ p), Finset.card_fin, h.1]; omega
    set emb : Fin (n - 1) ↪o Fin (n + 1) := s.orderEmbOfFin hs
    have hsnoc : ∀ t : Fin (n + 1),
        Fin.snoc (α := fun _ => Fin n → R) (fun i => g *ᵥ V i) (g *ᵥ w) t =
          g *ᵥ Fin.snoc (α := fun _ => Fin n → R) V w t := by
      intro t
      refine Fin.lastCases ?_ ?_ t
      · simp
      · intro i; simp
    have hcols : (fun c : Fin n =>
        if hc : c.1 < n - 1 then Fin.snoc (α := fun _ => Fin n → R) (fun i => g *ᵥ V i) (g *ᵥ w) (emb ⟨c.1, hc⟩) else g *ᵥ x) =
        (fun c : Fin n => g *ᵥ (if hc : c.1 < n - 1 then Fin.snoc (α := fun _ => Fin n → R) V w (emb ⟨c.1, hc⟩) else x)) := by
      funext c
      split_ifs with hc
      · exact hsnoc _
      · rfl
    change colDet (fun c : Fin n =>
        if hc : c.1 < n - 1 then Fin.snoc (α := fun _ => Fin n → R) (fun i => g *ᵥ V i) (g *ᵥ w) (emb ⟨c.1, hc⟩) else g *ᵥ x) =
      colDet (fun c : Fin n =>
        if hc : c.1 < n - 1 then Fin.snoc (α := fun _ => Fin n → R) V w (emb ⟨c.1, hc⟩) else x)
    rw [hcols, colDet_mulVec, hg, one_mul]
  · rfl

private lemma balDet_scale_x {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    (V : Fin n → Fin n → R) (w x : Fin n → R) (c : R)
    {p : Finset (Fin (n + 1))} (hp : p.card = 2) :
    balDet V w (c • x) p = c * balDet V w x p := by
  unfold balDet
  rw [dite_eq_left ⟨hp, hn⟩, dite_eq_left ⟨hp, hn⟩]
  dsimp only
  set s : Finset (Fin (n + 1)) := Finset.univ \ p
  have hs : s.card = n - 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ p), Finset.card_fin, hp]; omega
  set emb : Fin (n - 1) ↪o Fin (n + 1) := s.orderEmbOfFin hs
  let lastIdx : Fin n := ⟨n - 1, by omega⟩
  have hcols : (fun j : Fin n => if hj : j.1 < n - 1 then Fin.snoc (α := fun _ => Fin n → R) V w (emb ⟨j.1, hj⟩) else c • x) =
      Function.update (fun j : Fin n => if hj : j.1 < n - 1 then Fin.snoc (α := fun _ => Fin n → R) V w (emb ⟨j.1, hj⟩) else x)
        lastIdx (c • (if hj : lastIdx.1 < n - 1 then Fin.snoc (α := fun _ => Fin n → R) V w (emb ⟨lastIdx.1, hj⟩) else x)) := by
    funext j
    by_cases hjl : j = lastIdx
    · subst hjl
      have hnot : ¬ (lastIdx.1 < n - 1) := by dsimp [lastIdx]; omega
      simp [hnot]
    · have hlt : j.1 < n - 1 := by
        have hne : j.1 ≠ n - 1 := fun h => hjl (Fin.ext h)
        omega
      simp [hjl, hlt]
  change colDet (fun j : Fin n => if hj : j.1 < n - 1 then Fin.snoc (α := fun _ => Fin n → R) V w (emb ⟨j.1, hj⟩) else c • x) =
    c * colDet (fun j : Fin n => if hj : j.1 < n - 1 then Fin.snoc (α := fun _ => Fin n → R) V w (emb ⟨j.1, hj⟩) else x)
  rw [hcols, colDet_update_smul]

private lemma balDet_scale_ext {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    (V : Fin n → Fin n → R) (w x : Fin n → R) (c : R) (t : Fin (n + 1))
    {p : Finset (Fin (n + 1))} (hp : p.card = 2)
    (V' : Fin n → Fin n → R) (w' : Fin n → R)
    (hsnoc : Fin.snoc (α := fun _ => Fin n → R) V' w' =
      Function.update (Fin.snoc (α := fun _ => Fin n → R) V w) t
        (c • Fin.snoc (α := fun _ => Fin n → R) V w t)) :
    balDet V' w' x p = if t ∈ p then balDet V w x p else c * balDet V w x p := by
  unfold balDet
  rw [dite_eq_left ⟨hp, hn⟩, dite_eq_left ⟨hp, hn⟩]
  dsimp only
  set s : Finset (Fin (n + 1)) := Finset.univ \ p
  have hs : s.card = n - 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ p), Finset.card_fin, hp]; omega
  set emb : Fin (n - 1) ↪o Fin (n + 1) := s.orderEmbOfFin hs
  by_cases ht : t ∈ p
  · rw [ite_eq_left ht]
    change colDet (fun j : Fin n => if hj : j.1 < n - 1 then Fin.snoc (α := fun _ => Fin n → R) V' w' (emb ⟨j.1, hj⟩) else x) =
      colDet (fun j : Fin n => if hj : j.1 < n - 1 then Fin.snoc (α := fun _ => Fin n → R) V w (emb ⟨j.1, hj⟩) else x)
    congr 1
    funext j
    split_ifs with hj
    · rw [hsnoc]
      have hne : emb ⟨j.1, hj⟩ ≠ t := by
        intro heq
        have hmem : emb ⟨j.1, hj⟩ ∈ s := Finset.orderEmbOfFin_mem s hs ⟨j.1, hj⟩
        rw [heq] at hmem
        exact (Finset.mem_sdiff.mp hmem).2 ht
      exact Function.update_of_ne hne _ _
    · rfl
  · rw [ite_eq_right ht]
    have hts : t ∈ s := Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, ht⟩
    have hrange : Set.range emb = (s : Set (Fin (n + 1))) := Finset.range_orderEmbOfFin s hs
    have hmemr : t ∈ Set.range emb := by rw [hrange]; exact hts
    rcases hmemr with ⟨idx, hidx⟩
    let j0 : Fin n := ⟨idx.1, by omega⟩
    have hcols : (fun j : Fin n => if hj : j.1 < n - 1 then Fin.snoc (α := fun _ => Fin n → R) V' w' (emb ⟨j.1, hj⟩) else x) =
        Function.update
          (fun j : Fin n => if hj : j.1 < n - 1 then Fin.snoc (α := fun _ => Fin n → R) V w (emb ⟨j.1, hj⟩) else x)
          j0 (c • (if hj : j0.1 < n - 1 then Fin.snoc (α := fun _ => Fin n → R) V w (emb ⟨j0.1, hj⟩) else x)) := by
      funext j
      by_cases hjj : j = j0
      · subst hjj
        have hlt : j0.1 < n - 1 := idx.2
        simp only [hlt, ↓reduceDIte, Function.update_self, hsnoc]
        have hemb : emb ⟨j0.1, hlt⟩ = t := by simpa [j0] using hidx
        rw [hemb, Function.update_self]
      · simp only [Function.update_of_ne hjj]
        split_ifs with hj
        · rw [hsnoc]
          have hne : emb ⟨j.1, hj⟩ ≠ t := by
            intro heq
            have h1 : emb ⟨j.1, hj⟩ = emb idx := heq.trans hidx.symm
            have h2 := emb.injective h1
            apply hjj
            exact Fin.ext (congrArg (Fin.val : Fin (n - 1) → ℕ) h2)
          exact Function.update_of_ne hne _ _
        · rfl
    change colDet (fun j : Fin n => if hj : j.1 < n - 1 then Fin.snoc (α := fun _ => Fin n → R) V' w' (emb ⟨j.1, hj⟩) else x) =
      c * colDet (fun j : Fin n => if hj : j.1 < n - 1 then Fin.snoc (α := fun _ => Fin n → R) V w (emb ⟨j.1, hj⟩) else x)
    rw [hcols, colDet_update_smul]

private lemma card_pairs2_not_mem (n : ℕ) (t : Fin (n + 1)) :
    ((pairs2 n).filter (fun p => t ∉ p)).card = (n + 1).choose 2 - n := by
  have hfilt : (pairs2 n).filter (fun p => t ∉ p) = (Finset.univ.erase t).powersetCard 2 := by
    ext p
    simp only [pairs2, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.subset_erase, and_comm]
  rw [hfilt, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ t), Finset.card_fin,
    Nat.add_sub_cancel]
  have hrec : (n + 1).choose 2 = n.choose 2 + n := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  omega

private lemma Ebal_scale_ext {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n)
    (V : Fin n → Fin n → R) (w x : Fin n → R) (c : R) (t : Fin (n + 1))
    (V' : Fin n → Fin n → R) (w' : Fin n → R)
    (hsnoc : Fin.snoc (α := fun _ => Fin n → R) V' w' =
      Function.update (Fin.snoc (α := fun _ => Fin n → R) V w) t
        (c • Fin.snoc (α := fun _ => Fin n → R) V w t)) :
    Ebal V' w' x = c ^ ((n - 2) * ((n + 1).choose 2 - n)) * Ebal V w x := by
  unfold Ebal
  have hprod : ∏ p ∈ pairs2 n, balDet V' w' x p =
      c ^ ((n + 1).choose 2 - n) * ∏ p ∈ pairs2 n, balDet V w x p := by
    have hcongr : ∏ p ∈ pairs2 n, balDet V' w' x p =
        ∏ p ∈ pairs2 n, ((if t ∈ p then (1 : R) else c) * balDet V w x p) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp2 : p.card = 2 := (Finset.mem_powersetCard.mp hp).2
      rw [balDet_scale_ext (by omega) V w x c t hp2 V' w' hsnoc]
      split_ifs <;> ring
    rw [hcongr, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const, card_pairs2_not_mem]
  rw [hprod, mul_pow, ← pow_mul, mul_comm ((n + 1).choose 2 - n) (n - 2)]

private lemma balancedDeg_identity (n : ℕ) (hn : 2 ≤ n) :
    n * (n - 1) + (n - 2) * ((n + 1).choose 2 - n) = balancedDeg n := by
  unfold balancedDeg
  have hle : n ≤ (n + 1).choose 2 := by
    have h1 : (n + 1).choose 2 = n.choose 2 + n := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    omega
  have h1 : 1 ≤ n := by omega
  zify [hn, h1, hle]
  ring

/-! ### 3. Nonvanishing on `ℚ^n` (Standard Frame Witness) -/

private lemma colDet_ne_zero_of_linIndep {K : Type*} [Field K] {n : ℕ}
    (cols : Fin n → Fin n → K)
    (hli : ∀ α : Fin n → K, (∀ r : Fin n, ∑ c : Fin n, α c * cols c r = 0) → α = 0) :
    colDet cols ≠ 0 := by
  unfold colDet
  intro hdet
  have hker : ∃ α : Fin n → K, α ≠ 0 ∧ Matrix.of (fun r c => cols c r) *ᵥ α = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  rcases hker with ⟨α, hαne, hα⟩
  apply hαne
  refine hli α fun r => ?_
  have hr := congrFun hα r
  simpa [Matrix.mulVec, dotProduct, mul_comm] using hr

private lemma standard_witness_nonvanishing (n : ℕ) (hn : 2 ≤ n) :
    ∃ (V : Fin n → Fin n → ℚ) (w x : Fin n → ℚ), ∀ i : Fin n, balancedTuple V w x i ≠ 0 := by
  let V : Fin n → Fin n → ℚ := fun i => Pi.single i (1 : ℚ)
  let w : Fin n → ℚ := fun _ => 1
  let x : Fin n → ℚ := fun i => ((i.1 + 1 : ℕ) : ℚ)
  refine ⟨V, w, x, fun i => ?_⟩
  have hbrack' : ∀ (j : Fin n) (y : Fin n → ℚ), bracketReplace V j y = y j := by
    intro j y
    unfold bracketReplace colDet
    have htr : (Matrix.of (fun r c => Function.update V j y c r)).det =
        (Matrix.of (fun r c => Function.update V j y r c)).det := by
      rw [← Matrix.det_transpose]
      rfl
    rw [htr, Matrix.det_apply]
    have hsum : ∑ σ : Equiv.Perm (Fin n),
        Equiv.Perm.sign σ • ∏ r : Fin n, Function.update V j y r (σ r) =
        ∏ r : Fin n, Function.update V j y r r := by
      rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
      · simp
      · intro σ _ hσ
        have hex : ∃ r : Fin n, r ≠ j ∧ σ r ≠ r := by
          by_contra hall
          push Not at hall
          apply hσ
          refine Equiv.ext fun r => ?_
          by_cases hr : r = j
          · subst hr
            by_contra hne
            have h1 : σ (σ r) = σ r := hall (σ r) hne
            exact hne (σ.injective h1)
          · exact hall r hr
        rcases hex with ⟨r, hrj, hσr⟩
        have hzero : Function.update V j y r (σ r) = 0 := by
          simp [Function.update_of_ne hrj, V, hσr]
        have hprod0 : ∏ k : Fin n, Function.update V j y k (σ k) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ r) hzero
        simp [hprod0]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsum_mat : ∑ σ : Equiv.Perm (Fin n),
        Equiv.Perm.sign σ • ∏ r : Fin n, (Matrix.of (fun r c => Function.update V j y r c)) (σ r) r =
        ∏ r : Fin n, Function.update V j y r r := by
      -- wait: det_apply uses M (σ i) i; transpose back!
      rw [← hsum]
      refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n))) _ _ fun σ => ?_
      simp only [Equiv.inv_apply, Equiv.Perm.sign_inv, Matrix.of_apply]
      congr 1
      exact Fintype.prod_equiv σ _ _ fun r => by simp
    rw [hsum_mat]
    rw [Finset.prod_eq_single j]
    · simp
    · intro r _ hrj; simp [Function.update_of_ne hrj, V]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hfc : frameCoord V w x i ≠ 0 := by
    unfold frameCoord
    rw [hbrack' i x]
    have hprod : ∏ j ∈ Finset.univ.erase i, bracketReplace V j w = 1 := by
      refine Finset.prod_eq_one fun j _ => by rw [hbrack' j w]
    rw [hprod, mul_one]
    dsimp [x]
    positivity
  have hEbal : Ebal V w x ≠ 0 := by
    unfold Ebal
    refine pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun p hp => ?_)
    have hp2 : p.card = 2 := (Finset.mem_powersetCard.mp hp).2
    unfold balDet
    rw [dite_eq_left ⟨hp2, by omega⟩]
    set s : Finset (Fin (n + 1)) := Finset.univ \ p
    have hs : s.card = n - 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ p), Finset.card_fin, hp2]; omega
    set emb : Fin (n - 1) ↪o Fin (n + 1) := s.orderEmbOfFin hs
    refine colDet_ne_zero_of_linIndep _ fun α hα => ?_
    let lastC : Fin n := ⟨n - 1, by omega⟩
    have hrow : ∀ r : Fin n,
        (∑ c : Fin n, α c * (if hc : c.1 < n - 1 then Fin.snoc (α := fun _ => Fin n → ℚ) V w (emb ⟨c.1, hc⟩) r else x r)) = 0 := by
      intro r
      simpa [apply_dite (fun f : Fin n → ℚ => f r)] using hα r
    -- Split by whether `Fin.last n ∈ p`
    by_cases hlast : Fin.last n ∈ p
    · -- Case 1: p = {r0.castSucc, Fin.last n}; find the unique r0 with r0.castSucc ∈ p
      have hsub : (p.erase (Fin.last n)).card = 1 := by
        rw [Finset.card_erase_of_mem hlast, hp2]
      rcases Finset.card_eq_one.mp hsub with ⟨t0, ht0⟩
      have ht0_ne : t0 ≠ Fin.last n := by
        have hmem : t0 ∈ p.erase (Fin.last n) := by rw [ht0]; exact Finset.mem_singleton_self t0
        exact (Finset.mem_erase.mp hmem).1
      let r0 : Fin n := ⟨t0.1, by have := t0.2; have : t0.1 ≠ n := fun h => ht0_ne (Fin.ext h); omega⟩
      have hr0_cast : r0.castSucc = t0 := Fin.ext rfl
      have hr0_p : r0.castSucc ∈ p := by
        rw [hr0_cast]
        have hmem : t0 ∈ p.erase (Fin.last n) := by rw [ht0]; exact Finset.mem_singleton_self t0
        exact (Finset.mem_erase.mp hmem).2
      have hα_last : α lastC = 0 := by
        have hr := hrow r0
        rw [Finset.sum_eq_single lastC] at hr
        · have hnot : ¬ (lastC.1 < n - 1) := by dsimp [lastC]; omega
          simp only [hnot, ↓reduceDIte] at hr
          have hx0 : x r0 ≠ 0 := by dsimp [x]; positivity
          exact (mul_eq_zero.mp hr).resolve_right hx0
        · intro c _ hcl
          have hlt : c.1 < n - 1 := by
            have : c.1 ≠ n - 1 := fun h => hcl (Fin.ext h)
            omega
          simp only [hlt, ↓reduceDIte]
          have hmem_s : emb ⟨c.1, hlt⟩ ∈ s := Finset.orderEmbOfFin_mem s hs ⟨c.1, hlt⟩
          have hnot_p : emb ⟨c.1, hlt⟩ ∉ p := (Finset.mem_sdiff.mp hmem_s).2
          have hne_last : emb ⟨c.1, hlt⟩ ≠ Fin.last n := fun h => hnot_p (h ▸ hlast)
          let k : Fin n := ⟨(emb ⟨c.1, hlt⟩).1, by
            have := (emb ⟨c.1, hlt⟩).2
            have : (emb ⟨c.1, hlt⟩).1 ≠ n := fun h => hne_last (Fin.ext h)
            omega⟩
          have hkeq : emb ⟨c.1, hlt⟩ = k.castSucc := Fin.ext rfl
          have hkr0 : k ≠ r0 := fun h => hnot_p (by rw [hkeq, h]; exact hr0_p)
          rw [hkeq, Fin.snoc_castSucc]
          simp [V, Ne.symm hkr0]
        · intro h; exact absurd (Finset.mem_univ _) h
      funext c
      by_cases hcl : c = lastC
      · rw [hcl, hα_last]; rfl
      · have hlt : c.1 < n - 1 := by
          have : c.1 ≠ n - 1 := fun h => hcl (Fin.ext h)
          omega
        have hmem_s : emb ⟨c.1, hlt⟩ ∈ s := Finset.orderEmbOfFin_mem s hs ⟨c.1, hlt⟩
        have hnot_p : emb ⟨c.1, hlt⟩ ∉ p := (Finset.mem_sdiff.mp hmem_s).2
        have hne_last : emb ⟨c.1, hlt⟩ ≠ Fin.last n := fun h => hnot_p (h ▸ hlast)
        let r : Fin n := ⟨(emb ⟨c.1, hlt⟩).1, by
          have := (emb ⟨c.1, hlt⟩).2
          have : (emb ⟨c.1, hlt⟩).1 ≠ n := fun h => hne_last (Fin.ext h)
          omega⟩
        have hreq : emb ⟨c.1, hlt⟩ = r.castSucc := Fin.ext rfl
        have hr := hrow r
        rw [Finset.sum_eq_single c] at hr
        · simp only [hlt, ↓reduceDIte, hreq, Fin.snoc_castSucc, V, Pi.single_eq_same, mul_one] at hr
          exact hr
        · intro c' _ hc'
          by_cases hc'l : c' = lastC
          · rw [hc'l, hα_last, zero_mul]
          · have hlt' : c'.1 < n - 1 := by
              have : c'.1 ≠ n - 1 := fun h => hc'l (Fin.ext h)
              omega
            simp only [hlt', ↓reduceDIte]
            have hmem_s' : emb ⟨c'.1, hlt'⟩ ∈ s := Finset.orderEmbOfFin_mem s hs ⟨c'.1, hlt'⟩
            have hnot_p' : emb ⟨c'.1, hlt'⟩ ∉ p := (Finset.mem_sdiff.mp hmem_s').2
            have hne_last' : emb ⟨c'.1, hlt'⟩ ≠ Fin.last n := fun h => hnot_p' (h ▸ hlast)
            let k' : Fin n := ⟨(emb ⟨c'.1, hlt'⟩).1, by
              have := (emb ⟨c'.1, hlt'⟩).2
              have : (emb ⟨c'.1, hlt'⟩).1 ≠ n := fun h => hne_last' (Fin.ext h)
              omega⟩
            have hk'eq : emb ⟨c'.1, hlt'⟩ = k'.castSucc := Fin.ext rfl
            have hk'r : k' ≠ r := by
              intro h
              have h1 : emb ⟨c'.1, hlt'⟩ = emb ⟨c.1, hlt⟩ := by rw [hk'eq, hreq, h]
              have h2 := emb.injective h1
              exact hc' (Fin.ext (congrArg (Fin.val : Fin (n - 1) → ℕ) h2))
            rw [hk'eq, Fin.snoc_castSucc]
            simp [V, Ne.symm hk'r]
        · intro h; exact absurd (Finset.mem_univ _) h
    · -- Case 2: Fin.last n ∉ p, so p = {r1.castSucc, r2.castSucc} with r1 ≠ r2, and Fin.last n ∈ s
      rcases Finset.card_eq_two.mp hp2 with ⟨t1, t2, ht12, rfl⟩
      have ht1_ne : t1 ≠ Fin.last n := fun h => hlast (h ▸ Finset.mem_insert_self t1 {t2})
      have ht2_ne : t2 ≠ Fin.last n := fun h => hlast (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self t2))
      let r1 : Fin n := ⟨t1.1, by have := t1.2; have : t1.1 ≠ n := fun h => ht1_ne (Fin.ext h); omega⟩
      let r2 : Fin n := ⟨t2.1, by have := t2.2; have : t2.1 ≠ n := fun h => ht2_ne (Fin.ext h); omega⟩
      have hr1_eq : r1.castSucc = t1 := Fin.ext rfl
      have hr2_eq : r2.castSucc = t2 := Fin.ext rfl
      have hr12 : r1 ≠ r2 := fun h => ht12 (by rw [← hr1_eq, ← hr2_eq, h])
      have hlast_s : Fin.last n ∈ s := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hlast⟩
      have hlast_r : Fin.last n ∈ Set.range emb := by
        rw [Finset.range_orderEmbOfFin s hs]; exact hlast_s
      rcases hlast_r with ⟨idxW, hidxW⟩
      let cW : Fin n := ⟨idxW.1, by omega⟩
      have hcW_lt : cW.1 < n - 1 := idxW.2
      have hcW_ne : cW ≠ lastC := fun h => by have := congrArg Fin.val h; dsimp [cW, lastC] at this; omega
      have hrow_p : ∀ r : Fin n, r.castSucc ∈ ({t1, t2} : Finset (Fin (n + 1))) →
          α cW + α lastC * x r = 0 := by
        intro r hrp
        have hr := hrow r
        have hpair : ∑ c ∈ ({cW, lastC} : Finset (Fin n)),
            α c * (if hc : c.1 < n - 1 then Fin.snoc (α := fun _ => Fin n → ℚ) V w (emb ⟨c.1, hc⟩) r else x r) = 0 := by
          rw [← hr]
          refine Finset.sum_subset (Finset.subset_univ _) fun c _ hcnot => ?_
          have hneW : c ≠ cW := fun h => by subst h; exact hcnot (Finset.mem_insert_self cW {lastC})
          have hneL : c ≠ lastC := fun h => by subst h; exact hcnot (Finset.mem_insert_of_mem (Finset.mem_singleton_self lastC))
          have hlt : c.1 < n - 1 := by
            have : c.1 ≠ n - 1 := fun h => hneL (Fin.ext h)
            omega
          simp only [hlt, ↓reduceDIte]
          have hne_last : emb ⟨c.1, hlt⟩ ≠ Fin.last n := by
            intro h
            have h1 := emb.injective (h.trans hidxW.symm)
            exact hneW (Fin.ext (congrArg (Fin.val : Fin (n - 1) → ℕ) h1))
          have hmem_s : emb ⟨c.1, hlt⟩ ∈ s := Finset.orderEmbOfFin_mem s hs ⟨c.1, hlt⟩
          have hnot_p : emb ⟨c.1, hlt⟩ ∉ ({t1, t2} : Finset (Fin (n + 1))) := (Finset.mem_sdiff.mp hmem_s).2
          let k : Fin n := ⟨(emb ⟨c.1, hlt⟩).1, by
            have := (emb ⟨c.1, hlt⟩).2
            have : (emb ⟨c.1, hlt⟩).1 ≠ n := fun h => hne_last (Fin.ext h)
            omega⟩
          have hkeq : emb ⟨c.1, hlt⟩ = k.castSucc := Fin.ext rfl
          have hkr : k ≠ r := fun h => hnot_p (by rw [hkeq, h]; exact hrp)
          rw [hkeq, Fin.snoc_castSucc]
          simp [V, Ne.symm hkr]
        rw [Finset.sum_pair hcW_ne] at hpair
        have hnotL : ¬ (lastC.1 < n - 1) := by dsimp [lastC]; omega
        simp only [hcW_lt, ↓reduceDIte, hnotL] at hpair
        have hembW : emb ⟨cW.1, hcW_lt⟩ = Fin.last n := by simpa [cW] using hidxW
        rw [hembW, Fin.snoc_last] at hpair
        simpa [w] using hpair
      have heq1 := hrow_p r1 (by rw [hr1_eq]; exact Finset.mem_insert_self t1 {t2})
      have heq2 := hrow_p r2 (by rw [hr2_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self t2))
      have hxne : x r1 - x r2 ≠ 0 := by
        intro h
        have h1 : ((r1.1 + 1 : ℕ) : ℚ) = ((r2.1 + 1 : ℕ) : ℚ) := sub_eq_zero.mp h
        have h2 : r1.1 + 1 = r2.1 + 1 := Nat.cast_injective h1
        exact hr12 (Fin.ext (by omega))
      have hα_last : α lastC = 0 := by
        have hdiff : α lastC * (x r1 - x r2) = 0 := by linarith
        exact (mul_eq_zero.mp hdiff).resolve_right hxne
      have hα_W : α cW = 0 := by rw [hα_last, zero_mul, add_zero] at heq1; exact heq1
      funext c
      by_cases hcl : c = lastC
      · rw [hcl, hα_last]; rfl
      · by_cases hcW' : c = cW
        · rw [hcW', hα_W]; rfl
        · have hlt : c.1 < n - 1 := by
            have : c.1 ≠ n - 1 := fun h => hcl (Fin.ext h)
            omega
          have hne_last : emb ⟨c.1, hlt⟩ ≠ Fin.last n := by
            intro h
            have h1 := emb.injective (h.trans hidxW.symm)
            exact hcW' (Fin.ext (congrArg (Fin.val : Fin (n - 1) → ℕ) h1))
          let r : Fin n := ⟨(emb ⟨c.1, hlt⟩).1, by
            have := (emb ⟨c.1, hlt⟩).2
            have : (emb ⟨c.1, hlt⟩).1 ≠ n := fun h => hne_last (Fin.ext h)
            omega⟩
          have hreq : emb ⟨c.1, hlt⟩ = r.castSucc := Fin.ext rfl
          have hr := hrow r
          rw [Finset.sum_eq_single c] at hr
          · simp only [hlt, ↓reduceDIte, hreq, Fin.snoc_castSucc, V, Pi.single_eq_same, mul_one] at hr
            exact hr
          · intro c' _ hc'
            by_cases hc'l : c' = lastC
            · rw [hc'l, hα_last, zero_mul]
            · by_cases hc'W : c' = cW
              · rw [hc'W, hα_W, zero_mul]
              · have hlt' : c'.1 < n - 1 := by
                  have : c'.1 ≠ n - 1 := fun h => hc'l (Fin.ext h)
                  omega
                simp only [hlt', ↓reduceDIte]
                have hne_last' : emb ⟨c'.1, hlt'⟩ ≠ Fin.last n := by
                  intro h
                  have h1 := emb.injective (h.trans hidxW.symm)
                  exact hc'W (Fin.ext (congrArg (Fin.val : Fin (n - 1) → ℕ) h1))
                let k' : Fin n := ⟨(emb ⟨c'.1, hlt'⟩).1, by
                  have := (emb ⟨c'.1, hlt'⟩).2
                  have : (emb ⟨c'.1, hlt'⟩).1 ≠ n := fun h => hne_last' (Fin.ext h)
                  omega⟩
                have hk'eq : emb ⟨c'.1, hlt'⟩ = k'.castSucc := Fin.ext rfl
                have hk'r : k' ≠ r := by
                  intro h
                  have h1 : emb ⟨c'.1, hlt'⟩ = emb ⟨c.1, hlt⟩ := by rw [hk'eq, hreq, h]
                  have h2 := emb.injective h1
                  exact hc' (Fin.ext (congrArg (Fin.val : Fin (n - 1) → ℕ) h2))
                rw [hk'eq, Fin.snoc_castSucc]
                simp [V, Ne.symm hk'r]
          · intro h; exact absurd (Finset.mem_univ _) h
  exact mul_ne_zero (pow_ne_zero n hfc) hEbal

/-! ### 4. Main Theorems of Lemma 5.1 -/

theorem lem_5_1_1_balanced_tuple_multidegree_and_sl_invariance_proved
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
    (∃ (V : Fin n → Fin n → ℚ) (w x : Fin n → ℚ), ∀ i : Fin n, balancedTuple V w x i ≠ 0) := by
  refine ⟨⟨balancedDeg_identity n hn, by decide, by decide, by decide, by decide⟩, ?_, ?_,
    standard_witness_nonvanishing n hn⟩
  · intro R _ V w x c
    refine ⟨fun k => ?_, ?_, ?_⟩
    · funext i
      unfold balancedTuple
      rw [frameCoord_scale_V hn V w x k i c, mul_pow, ← pow_mul, mul_comm (n - 1) n]
      have hsnoc : Fin.snoc (α := fun _ => Fin n → R) (Function.update V k (c • V k)) w =
          Function.update (Fin.snoc (α := fun _ => Fin n → R) V w) k.castSucc
            (c • Fin.snoc (α := fun _ => Fin n → R) V w k.castSucc) := by
        funext t
        refine Fin.lastCases ?_ ?_ t
        · simp [Function.update_of_ne (Fin.castSucc_ne_last k).symm]
        · intro j
          by_cases hjk : j = k
          · subst hjk; simp
          · simp [Function.update_of_ne hjk,
              Function.update_of_ne (fun h => hjk (Fin.castSucc_inj.mp h))]
      rw [Ebal_scale_ext hn V w x c k.castSucc _ w hsnoc]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← balancedDeg_identity n hn, pow_add]
      ring
    · funext i
      unfold balancedTuple
      rw [frameCoord_scale_w V w x i c, mul_pow, ← pow_mul, mul_comm (n - 1) n]
      have hsnoc : Fin.snoc (α := fun _ => Fin n → R) V (c • w) =
          Function.update (Fin.snoc (α := fun _ => Fin n → R) V w) (Fin.last n)
            (c • Fin.snoc (α := fun _ => Fin n → R) V w (Fin.last n)) := by
        funext t
        refine Fin.lastCases ?_ ?_ t
        · simp
        · intro j
          simp
      rw [Ebal_scale_ext hn V w x c (Fin.last n) V (c • w) hsnoc]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← balancedDeg_identity n hn, pow_add]
      ring
    · funext i
      unfold balancedTuple
      rw [frameCoord_scale_x V w x i c, mul_pow]
      have hE : Ebal V w (c • x) = c ^ ((n - 2) * (n + 1).choose 2) * Ebal V w x := by
        unfold Ebal
        have hcongr : ∏ p ∈ pairs2 n, balDet V w (c • x) p =
            ∏ p ∈ pairs2 n, (c * balDet V w x p) :=
          Finset.prod_congr rfl fun p hp =>
            balDet_scale_x (by omega) V w x c (Finset.mem_powersetCard.mp hp).2
        rw [hcongr, Finset.prod_mul_distrib, Finset.prod_const]
        have hcard : (pairs2 n).card = (n + 1).choose 2 := by
          simp [pairs2, Finset.card_powersetCard]
        rw [hcard, mul_pow, ← pow_mul, mul_comm ((n + 1).choose 2) (n - 2)]
      rw [hE]
      simp only [Pi.smul_apply, smul_eq_mul, balancedDeg, pow_add]
      ring
  · intro R _ g hg V w x
    funext i
    unfold balancedTuple
    rw [frameCoord_mulVec g hg V w x i]
    congr 1
    unfold Ebal
    congr 1
    exact Finset.prod_congr rfl fun p _ => balDet_mulVec g hg V w x p

theorem lem_5_1_2_frame_projectivity_and_height_proved
    {K : Type*} [Field K] [Height.AdmissibleAbsValues K]
    {n : ℕ} (_hn : 2 ≤ n)
    (V : Fin n → Fin n → K) (w : Fin n → K)
    (hframe : IsValidProjectiveFrame V w) :
    let γ := frameMatrix V w
    IsUnit γ.det ∧
    (∀ i : Fin n, ∃ μ : K, μ ≠ 0 ∧ γ *ᵥ V i = μ • Pi.single i (1 : K)) ∧
    (γ *ᵥ w = fun _ => (1 : K)) ∧
    (∀ x : Fin n → K, Ebal V w x ≠ 0 →
      (∃ c : K, c ≠ 0 ∧ balancedTuple V w x = c • (fun i => (γ *ᵥ x) i ^ n)) ∧
      (x ≠ 0 → balancedTuple V w x ≠ 0) ∧
      absLogHeightTuple (balancedTuple V w x) = (n : ℝ) * absLogHeightTuple (γ *ᵥ x)) := by
  intro γ
  let M : Matrix (Fin n) (Fin n) K := Matrix.of (fun r c => V c r)
  have hMdet : M.det ≠ 0 := hframe.1
  have hMunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hMdet
  have hγ_apply : ∀ y : Fin n → K, ∀ i : Fin n,
      (γ *ᵥ y) i = bracketReplace V i y / bracketReplace V i w := by
    intro y i
    have hcramer : M *ᵥ M.cramer y = M.det • y := Matrix.mulVec_cramer M y
    have hinv : M⁻¹ *ᵥ y = (M.det)⁻¹ • M.cramer y := by
      have h1 := congrArg (fun v => M⁻¹ *ᵥ v) hcramer
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hMunit, Matrix.one_mulVec,
        Matrix.mulVec_smul] at h1
      have h2 := congrArg (fun v => (M.det)⁻¹ • v) h1
      simpa [smul_smul, inv_mul_cancel₀ hMdet] using h2.symm
    have hcram_eq : M.cramer y i = bracketReplace V i y := by
      rw [Matrix.cramer_apply]
      unfold bracketReplace colDet
      congr 1
      ext r c
      by_cases h : c = i
      · subst h; simp
      · simp [h, M]
    have hγmul : γ *ᵥ y = Matrix.diagonal (fun j => colDet V / bracketReplace V j w) *ᵥ (M⁻¹ *ᵥ y) := by
      dsimp [γ, frameMatrix, M]
      rw [Matrix.mulVec_mulVec]
    rw [hγmul, Matrix.mulVec_diagonal, hinv, Pi.smul_apply, smul_eq_mul, hcram_eq]
    change (M.det / bracketReplace V i w) * (M.det⁻¹ * bracketReplace V i y) =
      bracketReplace V i y / bracketReplace V i w
    have hbw : bracketReplace V i w ≠ 0 := hframe.2 i
    field_simp [hMdet, hbw]
  have hγdet : IsUnit γ.det := by
    dsimp [γ, frameMatrix]
    rw [Matrix.det_mul, Matrix.det_diagonal, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    refine IsUnit.mul ?_ (isUnit_iff_ne_zero.mpr (inv_ne_zero hMdet))
    refine isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => ?_)
    exact div_ne_zero hframe.1 (hframe.2 i)
  have hγV : ∀ i : Fin n, ∃ μ : K, μ ≠ 0 ∧ γ *ᵥ V i = μ • Pi.single i (1 : K) := by
    intro i
    refine ⟨colDet V / bracketReplace V i w, div_ne_zero hframe.1 (hframe.2 i), ?_⟩
    funext j
    rw [hγ_apply (V i) j]
    by_cases hji : j = i
    · subst hji
      simp [bracketReplace]
    · have hzero : bracketReplace V j (V i) = 0 := by
        unfold bracketReplace colDet
        refine Matrix.det_zero_of_column_eq hji ?_
        intro r
        simp [Function.update_of_ne (Ne.symm hji)]
      simp [hzero, hji]
  have hγw : γ *ᵥ w = fun _ => (1 : K) := by
    funext i
    rw [hγ_apply w i, div_self (hframe.2 i)]
  refine ⟨hγdet, hγV, hγw, fun x hxE => ?_⟩
  let P : K := ∏ j : Fin n, bracketReplace V j w
  have hPne : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hframe.2 j
  let c : K := P ^ n * Ebal V w x
  have hcne : c ≠ 0 := mul_ne_zero (pow_ne_zero n hPne) hxE
  have hEq : balancedTuple V w x = c • (fun i => (γ *ᵥ x) i ^ n) := by
    funext i
    have hfc : frameCoord V w x i = P * (γ *ᵥ x) i := by
      unfold frameCoord
      rw [hγ_apply x i]
      have hsplit : P = bracketReplace V i w * ∏ j ∈ Finset.univ.erase i, bracketReplace V j w :=
        (Finset.mul_prod_erase Finset.univ (fun j => bracketReplace V j w) (Finset.mem_univ i)).symm
      rw [hsplit]
      have hbw : bracketReplace V i w ≠ 0 := hframe.2 i
      field_simp [hbw]
    simp only [balancedTuple, Pi.smul_apply, smul_eq_mul, hfc, mul_pow, c]
    ring
  have hne : x ≠ 0 → balancedTuple V w x ≠ 0 := by
    intro hx0 hI0
    apply hx0
    have hγx0 : γ *ᵥ x = 0 := by
      funext i
      have hi := congrFun hI0 i
      rw [hEq, Pi.smul_apply, smul_eq_mul] at hi
      exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hi).resolve_left hcne)
    have h1 := congrArg (fun v => γ⁻¹ *ᵥ v) hγx0
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul γ hγdet, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h1
  have hHt : absLogHeightTuple (balancedTuple V w x) = (n : ℝ) * absLogHeightTuple (γ *ᵥ x) := by
    unfold absLogHeightTuple
    rw [hEq, Height.logHeight_smul_eq_logHeight _ hcne]
    have hpow : Height.logHeight (fun i => (γ *ᵥ x) i ^ n) = (n : ℝ) * Height.logHeight (γ *ᵥ x) :=
      Height.logHeight_pow (γ *ᵥ x) n
    rw [hpow, mul_div_assoc]
  exact ⟨⟨c, hcne, hEq⟩, hne, hHt⟩

theorem lem_5_1_frame_nondegeneracy_deg_proved
    {K : Type*} [Field K] :
    (∀ (V : Fin 2 → Fin 2 → K) (w x : Fin 2 → K), Ebal V w x = 1) ∧
    (∀ {n : ℕ} (_hn : 3 ≤ n) (V : Fin n → Fin n → K) (w x : Fin n → K),
      Ebal V w x ≠ 0 ↔ ∀ p ∈ pairs2 n, balDet V w x p ≠ 0) ∧
    (∀ n : ℕ, (pairs2 n).card = (n + 1).choose 2) := by
  refine ⟨fun V w x => by simp [Ebal], ?_, fun n => by simp [pairs2, Finset.card_powersetCard]⟩
  intro n hn V w x
  unfold Ebal
  have hne : n - 2 ≠ 0 := by omega
  rw [pow_ne_zero_iff hne, Finset.prod_ne_zero_iff]

end MortonSilvermanPlane.Proofs
