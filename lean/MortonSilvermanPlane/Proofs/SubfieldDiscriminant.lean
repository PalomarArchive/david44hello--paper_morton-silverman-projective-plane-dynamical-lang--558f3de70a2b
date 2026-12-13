-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MortonSilvermanPlane.Defs.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IntermediateField.Basic

/-!
# Degree-Bounded Subfield Discriminant Estimate (Lemma 2.4 & Appendix A.2)

Results in this module:
- `lem_2_4_1_monomial_basis_stabilization_proved`
- `lem_2_4_2_hadamard_inequality_proved`
- `lem_2_4_3_subfield_discriminant_bound_proved`
-/

@[expose] public section

open scoped BigOperators Matrix
open MortonSilvermanPlane

namespace MortonSilvermanPlane.Proofs

/-! ### Part 1: Monomial basis stabilization in degree `≤ b - 1` -/

private lemma finrank_le_of_le {E : Type*} [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E]
    (K L : IntermediateField ℚ E) (hKL : K ≤ L) :
    Module.finrank ℚ K ≤ Module.finrank ℚ L := by
  have hsub : K.toSubmodule ≤ L.toSubmodule := hKL
  exact Submodule.finrank_mono hsub

private lemma finrank_lt_of_lt {E : Type*} [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E]
    (K L : IntermediateField ℚ E) (hKL : K < L) :
    Module.finrank ℚ K < Module.finrank ℚ L := by
  have hsub : K.toSubmodule < L.toSubmodule := hKL
  exact Submodule.finrank_lt_finrank_of_lt hsub

private lemma finrank_dvd_of_tower (K L : Type*) [DivisionRing K] [AddCommGroup L]
    [Module ℚ K] [Module ℚ L] [Module K L]
    (h : ∀ (q : ℚ) (a : K) (b : L), (q • a) • b = q • (a • b)) :
    Module.finrank ℚ K ∣ Module.finrank ℚ L := by
  have : IsScalarTower ℚ K L := ⟨h⟩
  exact ⟨Module.finrank K L, (Module.finrank_mul_finrank ℚ K L).symm⟩

private lemma finrank_dvd_of_le {E : Type*} [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E]
    (K L : IntermediateField ℚ E) (hKL : K ≤ L) :
    Module.finrank ℚ K ∣ Module.finrank ℚ L := by
  let instAlg : Algebra K L := RingHom.toAlgebra (IntermediateField.inclusion hKL)
  refine @finrank_dvd_of_tower K L _ _ _ _ instAlg.toModule fun q a b => ?_
  apply Subtype.ext
  simp [instAlg, Algebra.smul_def, mul_assoc]

private lemma two_mul_finrank_le_of_lt {E : Type*} [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E]
    (K L : IntermediateField ℚ E) (hKL : K < L) :
    2 * Module.finrank ℚ K ≤ Module.finrank ℚ L := by
  have hlt := finrank_lt_of_lt K L hKL
  rcases finrank_dvd_of_le K L hKL.le with ⟨q, hq⟩
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hq2 : 2 ≤ q := by
    by_contra hlt2
    have hq1 : q ≤ 1 := by omega
    have : Module.finrank ℚ L ≤ Module.finrank ℚ K := by
      rw [hq]
      nlinarith
    omega
  rw [hq]
  nlinarith

private lemma exists_gen_chain {E : Type*} [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E]
    (Γ : Set E) (hΓ : IntermediateField.adjoin ℚ Γ = ⊤) :
    ∀ (m : ℕ) (K : IntermediateField ℚ E),
      Module.finrank ℚ E - Module.finrank ℚ K ≤ m →
      ∃ (t : ℕ) (γ : Fin t → E),
        (∀ j, γ j ∈ Γ) ∧
        K ⊔ IntermediateField.adjoin ℚ (Set.range γ) = ⊤ ∧
        2 ^ t * Module.finrank ℚ K ≤ Module.finrank ℚ E := by
  intro m
  induction m with
  | zero =>
    intro K hm
    have hK_le : Module.finrank ℚ K ≤ Module.finrank ℚ E := by
      simpa using Submodule.finrank_le K.toSubmodule
    have hK_eq : Module.finrank ℚ K = Module.finrank ℚ E := by omega
    have hK_top : K = ⊤ := by
      have hsub : K.toSubmodule = ⊤ := Submodule.eq_top_of_finrank_eq hK_eq
      ext x
      have hx : x ∈ (⊤ : Submodule ℚ E) := Submodule.mem_top
      rw [← hsub] at hx
      exact ⟨fun _ => trivial, fun _ => hx⟩
    refine ⟨0, Fin.elim0, fun j => j.elim0, ?_, ?_⟩
    · rw [hK_top, top_sup_eq]
    · simp [hK_eq]
  | succ m ih =>
    intro K hm
    by_cases hKtop : K = ⊤
    · refine ⟨0, Fin.elim0, fun j => j.elim0, ?_, ?_⟩
      · rw [hKtop, top_sup_eq]
      · have hle : Module.finrank ℚ K ≤ Module.finrank ℚ E := by
          simpa using Submodule.finrank_le K.toSubmodule
        simpa using hle
    · have hnot : ¬ Γ ⊆ (K : Set E) := by
        intro hsub
        have hadj : IntermediateField.adjoin ℚ Γ ≤ K :=
          IntermediateField.adjoin_le_iff.mpr hsub
        rw [hΓ] at hadj
        exact hKtop (top_unique hadj)
      rw [Set.not_subset] at hnot
      rcases hnot with ⟨x, hxΓ, hxK⟩
      let K' : IntermediateField ℚ E := K ⊔ IntermediateField.adjoin ℚ {x}
      have hK_lt : K < K' := by
        refine lt_of_le_of_ne le_sup_left ?_
        intro heq
        apply hxK
        have hxK' : x ∈ K' :=
          (le_sup_right : IntermediateField.adjoin ℚ {x} ≤ K')
            (IntermediateField.subset_adjoin ℚ {x} (Set.mem_singleton x))
        rwa [← heq] at hxK'
      have h2 : 2 * Module.finrank ℚ K ≤ Module.finrank ℚ K' :=
        two_mul_finrank_le_of_lt K K' hK_lt
      have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
      have hm' : Module.finrank ℚ E - Module.finrank ℚ K' ≤ m := by omega
      rcases ih K' hm' with ⟨t', γ', hγ'Γ, hγ'top, hγ'pow⟩
      refine ⟨t' + 1, Fin.cons x γ', ?_, ?_, ?_⟩
      · intro j
        refine Fin.cases hxΓ hγ'Γ j
      · have hrange : Set.range (Fin.cons x γ') = {x} ∪ Set.range γ' := by
          ext y
          simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff]
          constructor
          · rintro ⟨j, rfl⟩
            refine Fin.cases ?_ ?_ j
            · exact Or.inl rfl
            · intro i; exact Or.inr ⟨i, rfl⟩
          · rintro (rfl | ⟨i, rfl⟩)
            · exact ⟨0, rfl⟩
            · exact ⟨i.succ, rfl⟩
        rw [hrange, IntermediateField.adjoin_union, ← sup_assoc]
        exact hγ'top
      · calc
          2 ^ (t' + 1) * Module.finrank ℚ K
              = 2 ^ t' * (2 * Module.finrank ℚ K) := by ring
          _ ≤ 2 ^ t' * Module.finrank ℚ K' := Nat.mul_le_mul_left _ h2
          _ ≤ Module.finrank ℚ E := hγ'pow

private def monomialSet {E : Type*} [Field E] {t : ℕ} (γ : Fin t → E) (k : ℕ) : Set E :=
  {x : E | ∃ e : Fin t → ℕ, (∑ j, e j) ≤ k ∧ x = ∏ j : Fin t, γ j ^ e j}

private def monomialSubmodule {E : Type*} [Field E] [Algebra ℚ E] {t : ℕ}
    (γ : Fin t → E) (k : ℕ) : Submodule ℚ E :=
  Submodule.span ℚ (monomialSet γ k)

private lemma monomialSubmodule_mono {E : Type*} [Field E] [Algebra ℚ E] {t : ℕ}
    (γ : Fin t → E) {k1 k2 : ℕ} (h : k1 ≤ k2) :
    monomialSubmodule γ k1 ≤ monomialSubmodule γ k2 := by
  refine Submodule.span_mono ?_
  rintro x ⟨e, he, rfl⟩
  exact ⟨e, le_trans he h, rfl⟩

private lemma one_mem_monomialSubmodule {E : Type*} [Field E] [Algebra ℚ E] {t : ℕ}
    (γ : Fin t → E) (k : ℕ) : (1 : E) ∈ monomialSubmodule γ k := by
  refine Submodule.subset_span ?_
  exact ⟨0, by simp, by simp⟩

private lemma mul_gen_mem_of_eq {E : Type*} [Field E] [Algebra ℚ E] {t : ℕ}
    (γ : Fin t → E) (k : ℕ) (hstab : monomialSubmodule γ (k + 1) = monomialSubmodule γ k)
    (j : Fin t) {y : E} (hy : y ∈ monomialSubmodule γ k) :
    γ j * y ∈ monomialSubmodule γ k := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
  · rintro x ⟨e, he, rfl⟩
    rw [← hstab]
    refine Submodule.subset_span ?_
    refine ⟨Function.update e j (e j + 1), ?_, ?_⟩
    · have hsum : ∑ i : Fin t, Function.update e j (e j + 1) i = (∑ i : Fin t, e i) + 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
          ← Finset.add_sum_erase _ e (Finset.mem_univ j)]
        have hcong : ∑ i ∈ Finset.univ.erase j, Function.update e j (e j + 1) i =
            ∑ i ∈ Finset.univ.erase j, e i := by
          refine Finset.sum_congr rfl fun i hi => ?_
          exact Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
        rw [hcong, Function.update_self]
        omega
      omega
    · symm
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
        ← Finset.mul_prod_erase _ (fun i => γ i ^ e i) (Finset.mem_univ j)]
      have hcong : ∏ i ∈ Finset.univ.erase j, γ i ^ Function.update e j (e j + 1) i =
          ∏ i ∈ Finset.univ.erase j, γ i ^ e i := by
        refine Finset.prod_congr rfl fun i hi => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      rw [hcong, Function.update_self, pow_succ', mul_assoc]
  · simp
  · intro x y _ _ hx hy
    rw [mul_add]
    exact Submodule.add_mem _ hx hy
  · intro a x _ hx
    rw [Algebra.mul_smul_comm]
    exact Submodule.smul_mem _ a hx

private lemma mul_mem_of_eq {E : Type*} [Field E] [Algebra ℚ E] {t : ℕ}
    (γ : Fin t → E) (k : ℕ) (hstab : monomialSubmodule γ (k + 1) = monomialSubmodule γ k)
    {x y : E} (hx : x ∈ monomialSubmodule γ k) (hy : y ∈ monomialSubmodule γ k) :
    x * y ∈ monomialSubmodule γ k := by
  have hpow : ∀ (j : Fin t) (n : ℕ) (z : E), z ∈ monomialSubmodule γ k →
      γ j ^ n * z ∈ monomialSubmodule γ k := by
    intro j n
    induction n with
    | zero => intro z hz; simpa using hz
    | succ n ih =>
      intro z hz
      rw [pow_succ', mul_assoc]
      exact mul_gen_mem_of_eq γ k hstab j (ih z hz)
  have hprod : ∀ (s : Finset (Fin t)) (e : Fin t → ℕ) (z : E), z ∈ monomialSubmodule γ k →
      (∏ j ∈ s, γ j ^ e j) * z ∈ monomialSubmodule γ k := by
    intro s e
    classical
    induction s using Finset.induction_on with
    | empty => intro z hz; simpa using hz
    | @insert a s ha ih =>
      intro z hz
      rw [Finset.prod_insert ha, mul_assoc]
      exact hpow a (e a) _ (ih z hz)
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨e, _, rfl⟩
    exact hprod Finset.univ e y hy
  · simp
  · intro a b _ _ ha hb
    rw [add_mul]
    exact Submodule.add_mem _ ha hb
  · intro a b _ hb
    rw [Algebra.smul_mul_assoc]
    exact Submodule.smul_mem _ a hb

private lemma monomialSubmodule_eq_top_of_eq {E : Type*} [Field E] [Algebra ℚ E]
    [FiniteDimensional ℚ E] {t : ℕ} (γ : Fin t → E)
    (hgen : IntermediateField.adjoin ℚ (Set.range γ) = ⊤)
    (k : ℕ) (hstab : monomialSubmodule γ (k + 1) = monomialSubmodule γ k) :
    monomialSubmodule γ k = ⊤ := by
  let S : Subalgebra ℚ E :=
    { carrier := (monomialSubmodule γ k : Set E)
      add_mem' := fun hx hy => Submodule.add_mem _ hx hy
      zero_mem' := Submodule.zero_mem _
      one_mem' := one_mem_monomialSubmodule γ k
      mul_mem' := fun hx hy => mul_mem_of_eq γ k hstab hx hy
      algebraMap_mem' := fun q => by
        rw [Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ q (one_mem_monomialSubmodule γ k) }
  have hinv : ∀ x ∈ S, x⁻¹ ∈ S := by
    intro x hx
    by_cases hx0 : x = 0
    · simp [hx0]
    · let f : S →ₗ[ℚ] S :=
        { toFun := fun y => ⟨x * y.1, S.mul_mem hx y.2⟩
          map_add' := fun a b => Subtype.ext (mul_add x a.1 b.1)
          map_smul' := fun q a => Subtype.ext (Algebra.mul_smul_comm q x a.1) }
      have hinj : Function.Injective f := by
        intro a b hab
        apply Subtype.ext
        have h1 : x * a.1 = x * b.1 := congrArg Subtype.val hab
        exact mul_left_cancel₀ hx0 h1
      have hsurj : Function.Surjective f := LinearMap.surjective_of_injective hinj
      rcases hsurj ⟨1, S.one_mem⟩ with ⟨y, hy⟩
      have hxy : x * y.1 = 1 := congrArg Subtype.val hy
      have hyinv : y.1 = x⁻¹ := eq_inv_of_mul_eq_one_right hxy
      rw [← hyinv]
      exact y.2
  let K : IntermediateField ℚ E :=
    { toSubalgebra := S
      inv_mem' := hinv }
  have hrange : Set.range γ ⊆ (K : Set E) := by
    rintro _ ⟨j, rfl⟩
    change γ j ∈ monomialSubmodule γ k
    have h1 := mul_gen_mem_of_eq γ k hstab j (one_mem_monomialSubmodule γ k)
    simpa using h1
  have htop : (⊤ : IntermediateField ℚ E) ≤ K := by
    rw [← hgen]
    exact IntermediateField.adjoin_le_iff.mpr hrange
  rw [eq_top_iff]
  intro x _
  exact htop (by trivial : x ∈ (⊤ : IntermediateField ℚ E))

/-- **Lemma 2.4, Step 1 (Monomial basis stabilization in degree `≤ b - 1`, Appendix A.2).** -/
theorem lem_2_4_1_monomial_basis_stabilization_proved
    {E : Type*} [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E]
    (hb : 2 ≤ Module.finrank ℚ E)
    (Γ : Set E) (hΓ : IntermediateField.adjoin ℚ Γ = ⊤) :
    ∃ (t : ℕ) (γ : Fin t → E),
      1 ≤ t ∧ t ≤ Nat.log 2 (Module.finrank ℚ E) ∧
      (∀ j, γ j ∈ Γ) ∧
      IntermediateField.adjoin ℚ (Set.range γ) = ⊤ ∧
      Submodule.span ℚ
        {x : E | ∃ e : Fin t → ℕ, (∑ j, e j) ≤ Module.finrank ℚ E - 1 ∧
          x = ∏ j : Fin t, γ j ^ e j} = ⊤ := by
  rcases exists_gen_chain Γ hΓ (Module.finrank ℚ E) ⊥ (by omega) with ⟨t, γ, hγΓ, hγtop, hγpow⟩
  have hbot : Module.finrank ℚ (⊥ : IntermediateField ℚ E) = 1 :=
    IntermediateField.finrank_bot
  rw [bot_sup_eq] at hγtop
  rw [hbot, mul_one] at hγpow
  have ht_pos : 1 ≤ t := by
    by_contra ht0
    have ht' : t = 0 := by omega
    subst ht'
    have hrange : Set.range γ = ∅ := Set.range_eq_empty γ
    rw [hrange, IntermediateField.adjoin_empty] at hγtop
    have h1 : Module.finrank ℚ (⊥ : IntermediateField ℚ E).toSubmodule =
        Module.finrank ℚ (⊤ : IntermediateField ℚ E).toSubmodule :=
      congrArg (fun K : IntermediateField ℚ E => Module.finrank ℚ K.toSubmodule) hγtop
    have hbot' : Module.finrank ℚ (⊥ : IntermediateField ℚ E).toSubmodule = 1 := hbot
    have htop' : Module.finrank ℚ (⊤ : IntermediateField ℚ E).toSubmodule = Module.finrank ℚ E :=
      finrank_top ℚ E
    rw [hbot', htop'] at h1
    omega
  have ht_le : t ≤ Nat.log 2 (Module.finrank ℚ E) :=
    Nat.le_log_of_pow_le (by norm_num) hγpow
  refine ⟨t, γ, ht_pos, ht_le, hγΓ, hγtop, ?_⟩
  change monomialSubmodule γ (Module.finrank ℚ E - 1) = ⊤
  by_contra hne
  have hstrict : ∀ k < Module.finrank ℚ E - 1,
      monomialSubmodule γ k < monomialSubmodule γ (k + 1) := by
    intro k hk
    refine lt_of_le_of_ne (monomialSubmodule_mono γ (Nat.le_succ k)) ?_
    intro heq
    have htop := monomialSubmodule_eq_top_of_eq γ hγtop k heq.symm
    have hle : (⊤ : Submodule ℚ E) ≤ monomialSubmodule γ (Module.finrank ℚ E - 1) := by
      rw [← htop]
      exact monomialSubmodule_mono γ (by omega)
    exact hne (top_unique hle)
  have hdim0 : 1 ≤ Module.finrank ℚ (monomialSubmodule γ 0) := by
    have hnt : Nontrivial (monomialSubmodule γ 0) :=
      ⟨⟨1, one_mem_monomialSubmodule γ 0⟩, 0, fun h => one_ne_zero (congrArg Subtype.val h)⟩
    have hpos : 0 < Module.finrank ℚ (monomialSubmodule γ 0) :=
      Module.finrank_pos_iff.mpr hnt
    omega
  have hdim : ∀ k ≤ Module.finrank ℚ E - 1, k + 1 ≤ Module.finrank ℚ (monomialSubmodule γ k) := by
    intro k
    induction k with
    | zero => intro _; exact hdim0
    | succ k ih =>
      intro hk
      have hlt : Module.finrank ℚ (monomialSubmodule γ k) <
          Module.finrank ℚ (monomialSubmodule γ (k + 1)) :=
        Submodule.finrank_lt_finrank_of_lt (hstrict k (by omega))
      have ihk := ih (by omega)
      omega
  have htop_dim := hdim (Module.finrank ℚ E - 1) le_rfl
  have hle_dim : Module.finrank ℚ (monomialSubmodule γ (Module.finrank ℚ E - 1)) ≤
      Module.finrank ℚ E :=
    Submodule.finrank_le _
  have heq_dim : Module.finrank ℚ (monomialSubmodule γ (Module.finrank ℚ E - 1)) =
      Module.finrank ℚ E := by omega
  exact hne (Submodule.eq_top_of_finrank_eq heq_dim)

/-! ### Part 2: Complex Hadamard determinant inequality via Hermitian Schur complement -/

private def IsHermitianPSD {b : ℕ} (G : Matrix (Fin b) (Fin b) ℂ) : Prop :=
  Gᴴ = G ∧ ∀ x : Fin b → ℂ, 0 ≤ (star x ⬝ᵥ G *ᵥ x).re

private lemma isHermitianPSD_diag_nonneg {b : ℕ} {G : Matrix (Fin b) (Fin b) ℂ}
    (hG : IsHermitianPSD G) (i : Fin b) :
    0 ≤ (G i i).re ∧ (G i i).im = 0 := by
  have h1 := hG.2 (Pi.single i (1 : ℂ))
  have hval : star (Pi.single i (1 : ℂ)) ⬝ᵥ G *ᵥ Pi.single i (1 : ℂ) = G i i := by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  rw [hval] at h1
  have him : (G i i).im = 0 := by
    have hconj : star (G i i) = G i i := by
      have := congrFun (congrFun hG.1 i) i
      simpa [Matrix.conjTranspose_apply] using this
    have := congrArg Complex.im hconj
    simp at this
    linarith
  exact ⟨h1, him⟩

private lemma isHermitianPSD_row0_zero_of_diag_zero {b : ℕ} {G : Matrix (Fin (b + 1)) (Fin (b + 1)) ℂ}
    (hG : IsHermitianPSD G) (h0 : (G 0 0).re = 0) (j : Fin (b + 1)) :
    G 0 j = 0 := by
  have h0im : (G 0 0).im = 0 := (isHermitianPSD_diag_nonneg hG 0).2
  have hG00 : G 0 0 = 0 := Complex.ext h0 h0im
  by_cases hj : j = 0
  · subst hj; exact hG00
  · by_contra hne
    set z : ℂ := G 0 j
    have hz_pos : 0 < Complex.normSq z := Complex.normSq_pos.mpr hne
    let r : ℝ := ((G j j).re + 1) / (2 * Complex.normSq z)
    have hr_pos : 0 < r := by
      have hjj : 0 ≤ (G j j).re := (isHermitianPSD_diag_nonneg hG j).1
      positivity
    let t : ℂ := -(r : ℂ) * z
    let x : Fin (b + 1) → ℂ := fun k => (if k = 0 then t else 0) + (if k = j then 1 else 0)
    have hx_nonneg := hG.2 x
    have hGj0 : G j 0 = star z := by
      have h := congrFun (congrFun hG.1 j) 0
      simpa [Matrix.conjTranspose_apply, z] using h.symm
    have hexpand : star x ⬝ᵥ G *ᵥ x =
        star t * (G 0 0 * t + G 0 j) + (G j 0 * t + G j j) := by
      have hmv : ∀ k, (G *ᵥ x) k = G k 0 * t + G k j := by
        intro k
        simp only [Matrix.mulVec, dotProduct, x, mul_add, mul_ite, mul_zero, mul_one,
          Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hsx : ∀ k, star (x k) = (if k = 0 then star t else 0) + (if k = j then 1 else 0) := by
        intro k
        dsimp only [x]
        rw [star_add]
        congr 1
        · split_ifs <;> simp
        · split_ifs <;> simp
      simp only [dotProduct, hmv, Pi.star_apply, hsx, add_mul, ite_mul, zero_mul, one_mul,
        Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hexpand, hG00, zero_mul, zero_add, hGj0] at hx_nonneg
    have hterm1 : star t * z = -(r : ℂ) * (Complex.normSq z : ℂ) := by
      simp only [t, star_mul', star_neg, Complex.star_def, Complex.conj_ofReal]
      calc
        -(r : ℂ) * (starRingEnd ℂ) z * z = -(r : ℂ) * (z * (starRingEnd ℂ) z) := by ring
        _ = -(r : ℂ) * (Complex.normSq z : ℂ) := by rw [Complex.mul_conj]
    have hterm2 : star z * t = -(r : ℂ) * (Complex.normSq z : ℂ) := by
      simp only [t]
      calc
        star z * (-(r : ℂ) * z) = -(r : ℂ) * (z * (starRingEnd ℂ) z) := by
          simp only [Complex.star_def]; ring
        _ = -(r : ℂ) * (Complex.normSq z : ℂ) := by rw [Complex.mul_conj]
    rw [hterm1, hterm2] at hx_nonneg
    have hre : (-(r : ℂ) * (Complex.normSq z : ℂ) +
        (-(r : ℂ) * (Complex.normSq z : ℂ) + G j j)).re =
        -2 * r * Complex.normSq z + (G j j).re := by
      simp [Complex.add_re, Complex.mul_re, Complex.neg_re]
      ring
    rw [hre] at hx_nonneg
    have hcancel : 2 * r * Complex.normSq z = (G j j).re + 1 := by
      dsimp only [r]
      field_simp [ne_of_gt hz_pos]
    linarith

private lemma hadamard_hermitian_psd :
    ∀ {b : ℕ} (G : Matrix (Fin b) (Fin b) ℂ),
      IsHermitianPSD G →
      0 ≤ (G.det).re ∧ (G.det).im = 0 ∧ (G.det).re ≤ ∏ ℓ : Fin b, (G ℓ ℓ).re := by
  intro b
  induction b with
  | zero =>
    intro G _
    simp
  | succ b ih =>
    intro G hG
    have h0nn := isHermitianPSD_diag_nonneg hG 0
    by_cases h0 : (G 0 0).re = 0
    · have hrow0 : ∀ j, G 0 j = 0 := isHermitianPSD_row0_zero_of_diag_zero hG h0
      have hdet0 : G.det = 0 := Matrix.det_eq_zero_of_row_eq_zero 0 hrow0
      refine ⟨by simp [hdet0], by simp [hdet0], ?_⟩
      rw [hdet0]
      simp only [Complex.zero_re]
      exact Finset.prod_nonneg fun ℓ _ => (isHermitianPSD_diag_nonneg hG ℓ).1
    · have h0pos : 0 < (G 0 0).re := lt_of_le_of_ne h0nn.1 (Ne.symm h0)
      have hG00_eq : G 0 0 = ((G 0 0).re : ℂ) := Complex.ext rfl (by simp [h0nn.2])
      have hG00_ne : G 0 0 ≠ 0 := by
        rw [hG00_eq]
        exact Complex.ofReal_ne_zero.mpr (ne_of_gt h0pos)
      let d : ℂ := G 0 0
      let S : Matrix (Fin b) (Fin b) ℂ :=
        Matrix.of fun i j => G i.succ j.succ - G i.succ 0 * G 0 j.succ / d
      have hS_herm : Sᴴ = S := by
        ext i j
        have hij : star (G j.succ i.succ) = G i.succ j.succ := by
          have := congrFun (congrFun hG.1 i.succ) j.succ
          simpa [Matrix.conjTranspose_apply] using this
        have hj0 : star (G j.succ 0) = G 0 j.succ := by
          have := congrFun (congrFun hG.1 0) j.succ
          simpa [Matrix.conjTranspose_apply] using this
        have h0i : star (G 0 i.succ) = G i.succ 0 := by
          have := congrFun (congrFun hG.1 i.succ) 0
          simpa [Matrix.conjTranspose_apply] using this
        have hdstar : star d = d := by
          dsimp only [d]
          rw [hG00_eq, Complex.star_def, Complex.conj_ofReal]
        simp only [S, Matrix.conjTranspose_apply, Matrix.of_apply, star_sub, star_div₀, star_mul',
          hij, hj0, h0i, hdstar]
        ring
      have hS_psd : IsHermitianPSD S := by
        refine ⟨hS_herm, fun y => ?_⟩
        let y0 : ℂ := -(∑ j : Fin b, G 0 j.succ * y j) / d
        let x : Fin (b + 1) → ℂ := Fin.cons y0 y
        have hGx0 : (G *ᵥ x) 0 = 0 := by
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, x, Fin.cons_zero, Fin.cons_succ]
          change d * y0 + ∑ j : Fin b, G 0 j.succ * y j = 0
          dsimp only [y0]
          have hd_ne : d ≠ 0 := hG00_ne
          rw [mul_div_cancel₀ _ hd_ne]
          ring
        have hGxs : ∀ i : Fin b, (G *ᵥ x) i.succ = (S *ᵥ y) i := by
          intro i
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, x, Fin.cons_zero, Fin.cons_succ,
            S, Matrix.of_apply]
          dsimp only [y0]
          simp only [sub_mul, Finset.sum_sub_distrib, div_mul_eq_mul_div, mul_assoc]
          have hpull : ∑ j : Fin b, G i.succ 0 * (G 0 j.succ * y j) / d =
              G i.succ 0 * ((∑ j : Fin b, G 0 j.succ * y j) / d) := by
            rw [← Finset.sum_div, ← Finset.mul_sum, mul_div_assoc]
          rw [hpull]
          ring
        have hquad : star x ⬝ᵥ G *ᵥ x = star y ⬝ᵥ S *ᵥ y := by
          simp only [dotProduct, Fin.sum_univ_succ, Pi.star_apply, x, Fin.cons_zero, Fin.cons_succ,
            hGx0, mul_zero, zero_add]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hGxs i]
        rw [← hquad]
        exact hG.2 x
      -- Determinant identity via lower-unitriangular elimination `L * G`
      let L : Matrix (Fin (b + 1)) (Fin (b + 1)) ℂ :=
        Matrix.of fun i j =>
          if i = j then 1
          else if j = 0 then -(G i 0 / d)
          else 0
      have hL_tri : L.IsLowerTriangular := by
        intro i j hij
        have hne : i ≠ j := ne_of_lt hij
        have hj0 : j ≠ 0 := by
          intro hj
          subst hj
          exact Nat.not_lt_zero i.1 hij
        simp [L, hne, hj0]
      have hL_det : L.det = 1 := by
        rw [Matrix.det_of_isLowerTriangular L hL_tri]
        refine Finset.prod_eq_one fun i _ => ?_
        simp [L]
      have hLG : ∀ i j : Fin (b + 1), (L * G) i j =
          if i = 0 then G 0 j else G i j - G i 0 * G 0 j / d := by
        intro i j
        rw [Matrix.mul_apply, Fin.sum_univ_succ]
        by_cases hi0 : i = 0
        · subst hi0
          have htail : ∑ k : Fin b, L 0 k.succ * G k.succ j = 0 := by
            refine Finset.sum_eq_zero fun k _ => ?_
            have hne : (0 : Fin (b + 1)) ≠ k.succ := (Fin.succ_ne_zero k).symm
            simp [L, hne, Fin.succ_ne_zero k]
          rw [htail, add_zero]
          simp [L]
        · obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.mpr hi0
          have h0 : L i'.succ 0 = -(G i'.succ 0 / d) := by
            simp [L, Fin.succ_ne_zero i']
          have htail : ∑ k : Fin b, L i'.succ k.succ * G k.succ j = G i'.succ j := by
            rw [Finset.sum_eq_single i']
            · simp [L]
            · intro k _ hki
              have hne : i'.succ ≠ k.succ := fun h => hki (Fin.succ_injective _ h).symm
              simp [L, hne, Fin.succ_ne_zero k]
            · intro hi'; exact absurd (Finset.mem_univ i') hi'
          rw [h0, htail, ite_eq_right (Fin.succ_ne_zero i')]
          ring
      have hLG_col0 : ∀ i : Fin b, (L * G) i.succ 0 = 0 := by
        intro i
        rw [hLG i.succ 0, ite_eq_right (Fin.succ_ne_zero i)]
        change G i.succ 0 - G i.succ 0 * d / d = 0
        rw [mul_div_cancel_right₀ _ hG00_ne, sub_self]
      have hLG_det : (L * G).det = d * S.det := by
        rw [Matrix.det_succ_column_zero (L * G)]
        rw [Fin.sum_univ_succ]
        have htail : ∑ i : Fin b, (-1 : ℂ) ^ i.succ.1 * (L * G) i.succ 0 *
            ((L * G).submatrix i.succ.succAbove Fin.succ).det = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [hLG_col0 i, mul_zero, zero_mul]
        rw [htail, add_zero]
        have h00 : (L * G) 0 0 = d := by rw [hLG 0 0]; simp [d]
        have hsub : (L * G).submatrix (0 : Fin (b + 1)).succAbove Fin.succ = S := by
          ext i j
          simp only [Matrix.submatrix_apply, Fin.succAbove_zero, hLG, Fin.succ_ne_zero, ↓reduceIte,
            S, Matrix.of_apply]
        rw [h00, hsub]
        simp
      have hG_det : G.det = d * S.det := by
        have h1 : (L * G).det = L.det * G.det := Matrix.det_mul L G
        rw [hL_det, one_mul] at h1
        rw [← h1, hLG_det]
      rcases ih S hS_psd with ⟨hS_re_nn, hS_im0, hS_le⟩
      have hdet_re : (G.det).re = (G 0 0).re * (S.det).re := by
        rw [hG_det, Complex.mul_re, h0nn.2, hS_im0]
        ring
      have hdet_im : (G.det).im = 0 := by
        rw [hG_det, Complex.mul_im, h0nn.2, hS_im0]
        ring
      have hS_diag_le : ∀ i : Fin b, (S i i).re ≤ (G i.succ i.succ).re := by
        intro i
        have h0i : G 0 i.succ = star (G i.succ 0) := by
          have h := congrFun (congrFun hG.1 0) i.succ
          simpa [Matrix.conjTranspose_apply] using h.symm
        have hnum : G i.succ 0 * G 0 i.succ / d =
            ((Complex.normSq (G i.succ 0) / (G 0 0).re : ℝ) : ℂ) := by
          dsimp only [d]
          rw [h0i, Complex.star_def, Complex.mul_conj, hG00_eq]
          simp [Complex.ofReal_div]
        have hSi : (S i i).re = (G i.succ i.succ).re - Complex.normSq (G i.succ 0) / (G 0 0).re := by
          simp only [S, Matrix.of_apply, Complex.sub_re, hnum, Complex.ofReal_re]
        rw [hSi]
        have hnn : 0 ≤ Complex.normSq (G i.succ 0) / (G 0 0).re :=
          div_nonneg (Complex.normSq_nonneg _) (le_of_lt h0pos)
        linarith
      have hprod_le : ∏ i : Fin b, (S i i).re ≤ ∏ i : Fin b, (G i.succ i.succ).re := by
        refine Finset.prod_le_prod₀
          (fun i _ => (isHermitianPSD_diag_nonneg hS_psd i).1)
          (fun i _ => hS_diag_le i)
      refine ⟨by rw [hdet_re]; exact mul_nonneg h0nn.1 hS_re_nn, hdet_im, ?_⟩
      rw [hdet_re, Fin.prod_univ_succ]
      exact mul_le_mul_of_nonneg_left (le_trans hS_le hprod_le) h0nn.1

/-- **Lemma 2.4, Step 2 (Complex Hadamard determinant inequality, Appendix A.2).** -/
theorem lem_2_4_2_hadamard_inequality_proved
    {b : ℕ} (A : Matrix (Fin b) (Fin b) ℂ) :
    ‖A.det‖ ^ 2 ≤ ∏ ℓ : Fin b, ∑ i : Fin b, ‖A ℓ i‖ ^ 2 ∧
    ∀ (M : Fin b → ℝ), (∀ ℓ, 0 ≤ M ℓ) →
      (∀ ℓ i, ‖A ℓ i‖ ≤ M ℓ ^ (b - 1)) →
      ‖A.det‖ ^ 2 ≤ (b : ℝ) ^ b * ∏ ℓ : Fin b, M ℓ ^ (2 * (b - 1)) := by
  have h1 : ‖A.det‖ ^ 2 ≤ ∏ ℓ : Fin b, ∑ i : Fin b, ‖A ℓ i‖ ^ 2 := by
    let G : Matrix (Fin b) (Fin b) ℂ := A * Aᴴ
    have hG : IsHermitianPSD G := by
      refine ⟨?_, fun x => ?_⟩
      · simp [G, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      · have hquad : star x ⬝ᵥ G *ᵥ x = ∑ i : Fin b, (Complex.normSq ((Aᴴ *ᵥ x) i) : ℂ) := by
          have h1 : star x ⬝ᵥ (A * Aᴴ) *ᵥ x = star (Aᴴ *ᵥ x) ⬝ᵥ (Aᴴ *ᵥ x) := by
            rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
            congr 1
            ext i
            simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
              star_sum, mul_comm]
          rw [h1]
          simp only [dotProduct, Pi.star_apply, Complex.star_def]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_comm, Complex.mul_conj]
        rw [hquad]
        simp only [Complex.re_sum, Complex.ofReal_re]
        exact Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
    have hhad := (hadamard_hermitian_psd G hG).2.2
    have hdetG : (G.det).re = ‖A.det‖ ^ 2 := by
      have hdet : G.det = A.det * star A.det := by
        simp [G, Matrix.det_mul, Matrix.det_conjTranspose]
      rw [hdet, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have hdiagG : ∀ ℓ : Fin b, (G ℓ ℓ).re = ∑ i : Fin b, ‖A ℓ i‖ ^ 2 := by
      intro ℓ
      have hentry : G ℓ ℓ = ∑ i : Fin b, (Complex.normSq (A ℓ i) : ℂ) := by
        simp only [G, Matrix.mul_apply, Matrix.conjTranspose_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Complex.star_def, Complex.mul_conj]
      rw [hentry]
      simp only [Complex.re_sum, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [← hdetG]
    simpa [hdiagG] using hhad
  refine ⟨h1, fun M hM hA => ?_⟩
  have hrow : ∀ ℓ : Fin b, ∑ i : Fin b, ‖A ℓ i‖ ^ 2 ≤ (b : ℝ) * M ℓ ^ (2 * (b - 1)) := by
    intro ℓ
    calc
      ∑ i : Fin b, ‖A ℓ i‖ ^ 2
          ≤ ∑ _i : Fin b, (M ℓ ^ (b - 1)) ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            exact pow_le_pow_left₀ (norm_nonneg _) (hA ℓ i) 2
      _ = (b : ℝ) * (M ℓ ^ (b - 1)) ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ = (b : ℝ) * M ℓ ^ (2 * (b - 1)) := by
            rw [← pow_mul, mul_comm (b - 1) 2]
  have hprod : ∏ ℓ : Fin b, ∑ i : Fin b, ‖A ℓ i‖ ^ 2 ≤
      ∏ ℓ : Fin b, ((b : ℝ) * M ℓ ^ (2 * (b - 1))) := by
    refine Finset.prod_le_prod₀
      (fun ℓ _ => Finset.sum_nonneg fun i _ => sq_nonneg _)
      (fun ℓ _ => hrow ℓ)
  calc
    ‖A.det‖ ^ 2 ≤ ∏ ℓ : Fin b, ∑ i : Fin b, ‖A ℓ i‖ ^ 2 := h1
    _ ≤ ∏ ℓ : Fin b, ((b : ℝ) * M ℓ ^ (2 * (b - 1))) := hprod
    _ = (b : ℝ) ^ b * ∏ ℓ : Fin b, M ℓ ^ (2 * (b - 1)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]

/-! ### Part 3: Subfield root-discriminant scalar inequality & `m`-independence -/

/-- **Lemma 2.4, Step 3 (Subfield root-discriminant scalar inequality `eq. (2.4)` &
`m`-independence `eq. (2.5)`).** -/
theorem lem_2_4_3_subfield_discriminant_bound_proved :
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
          Real.log (b : ℝ) + 2 * ((b - 1 : ℕ) : ℝ) * H ≤ C_disc * M) := by
  constructor
  · intro b absDisc Na H M hb hdisc hNa hM hineq hH
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
    have hLHS_pos : 0 < Na ^ (-(2 * ((b - 1 : ℕ) : ℤ))) * absDisc := by
      have h1 : 0 < Na ^ (-(2 * ((b - 1 : ℕ) : ℤ))) := zpow_pos hNa _
      have h2 : 0 < absDisc := by linarith
      exact mul_pos h1 h2
    have hlog := Real.log_le_log hLHS_pos hineq
    have hNa_ne : Na ^ (-(2 * ((b - 1 : ℕ) : ℤ))) ≠ 0 := ne_of_gt (zpow_pos hNa _)
    have hdisc_ne : absDisc ≠ 0 := by linarith
    have hbb_ne : (b : ℝ) ^ b ≠ 0 := ne_of_gt (pow_pos hb_pos b)
    have hM_ne : ∀ ℓ : Fin b, M ℓ ^ (2 * (b - 1)) ≠ 0 := fun ℓ =>
      ne_of_gt (pow_pos (lt_of_lt_of_le zero_lt_one (hM ℓ)) _)
    have hprod_ne : ∏ ℓ : Fin b, M ℓ ^ (2 * (b - 1)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun ℓ _ => hM_ne ℓ
    rw [Real.log_mul hNa_ne hdisc_ne, Real.log_zpow, Real.log_mul hbb_ne hprod_ne,
      Real.log_pow, Real.log_prod (fun ℓ _ => hM_ne ℓ)] at hlog
    have hsum_eq : ∑ ℓ : Fin b, Real.log (M ℓ ^ (2 * (b - 1))) =
        2 * ((b - 1 : ℕ) : ℝ) * ∑ ℓ : Fin b, Real.log (M ℓ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [Real.log_pow]
      push_cast
      ring
    rw [hsum_eq] at hlog
    have hH' : (∑ ℓ : Fin b, Real.log (M ℓ)) + Real.log Na ≤ (b : ℝ) * H := by
      rwa [div_le_iff₀ hb_pos, mul_comm] at hH
    have hb1_nn : (0 : ℝ) ≤ 2 * ((b - 1 : ℕ) : ℝ) := by positivity
    have hstep1 : Real.log absDisc ≤ (b : ℝ) * Real.log (b : ℝ) +
        2 * ((b - 1 : ℕ) : ℝ) * ((∑ ℓ : Fin b, Real.log (M ℓ)) + Real.log Na) := by
      push_cast at hlog
      linarith
    have hstep2 : Real.log absDisc ≤
        (b : ℝ) * Real.log (b : ℝ) + 2 * ((b - 1 : ℕ) : ℝ) * ((b : ℝ) * H) := by
      have hmul := mul_le_mul_of_nonneg_left hH' hb1_nn
      linarith
    rw [div_le_iff₀ hb_pos]
    linarith
  · intro b_max C0 C_F C2 hbmax hC0 hCF hC2
    let C_disc : ℝ := Real.log (b_max : ℝ) +
      2 * ((b_max - 1 : ℕ) : ℝ) * (C0 + C_F + ((b_max - 1 : ℕ) : ℝ) * (1 + C2))
    have hlog_nn : 0 ≤ Real.log (b_max : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hbmax)
    have hCdisc_nn : 0 ≤ C_disc := by
      dsimp only [C_disc]
      positivity
    refine ⟨C_disc, hCdisc_nn, fun b H M hb hble hM hH => ?_⟩
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
    have hlog_le : Real.log (b : ℝ) ≤ Real.log (b_max : ℝ) :=
      Real.log_le_log hb_pos (by exact_mod_cast hble)
    have hlog_M : Real.log (b : ℝ) ≤ Real.log (b_max : ℝ) * M := by
      nlinarith
    have hH_le : H ≤ (C0 + C_F + ((b_max - 1 : ℕ) : ℝ) * (1 + C2)) * M := by
      nlinarith
    have hb1_le : ((b - 1 : ℕ) : ℝ) ≤ ((b_max - 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_le_sub_right hble 1
    have hR_nn : 0 ≤ (C0 + C_F + ((b_max - 1 : ℕ) : ℝ) * (1 + C2)) * M := by
      positivity
    have h2 : 2 * ((b - 1 : ℕ) : ℝ) * H ≤
        2 * ((b_max - 1 : ℕ) : ℝ) * ((C0 + C_F + ((b_max - 1 : ℕ) : ℝ) * (1 + C2)) * M) := by
      calc
        2 * ((b - 1 : ℕ) : ℝ) * H
            ≤ 2 * ((b - 1 : ℕ) : ℝ) * ((C0 + C_F + ((b_max - 1 : ℕ) : ℝ) * (1 + C2)) * M) :=
              mul_le_mul_of_nonneg_left hH_le (by positivity)
        _ ≤ 2 * ((b_max - 1 : ℕ) : ℝ) * ((C0 + C_F + ((b_max - 1 : ℕ) : ℝ) * (1 + C2)) * M) :=
              mul_le_mul_of_nonneg_right (by linarith) hR_nn
    dsimp only [C_disc]
    linarith

end MortonSilvermanPlane.Proofs
