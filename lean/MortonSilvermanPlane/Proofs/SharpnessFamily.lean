-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MortonSilvermanPlane.Defs.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.NumberTheory.Height.MvPolynomial
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Explicit Sharpness Family on `ℙ²` (Remark 7.1, Fig. 4(b))

Results in this module (with the many-point count in Part 2 deduced given unbounded minimal model heights):
- `rem_7_1_sharpness_morphism_and_height_proved`
- `rem_7_1_no_periodic_curve_and_unbounded_small_points_proved`
-/

@[expose] public section

open scoped BigOperators Matrix
open MortonSilvermanPlane

namespace MortonSilvermanPlane.Proofs

/-! ### Part 1: Geometric morphism, height distortion, exact orbit & height, Fréchet derivative -/

private lemma sharpFamilyForms_isHomogeneous (d : ℕ) (hd : 2 ≤ d) (A : ℚ) :
    (sharpFamilyForms d A).IsHomogeneousOfDeg d := by
  intro i
  have hX0 : (MvPolynomial.X (R := ℚ) (0 : Fin 3)).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X ℚ 0
  have hX1 : (MvPolynomial.X (R := ℚ) (1 : Fin 3)).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X ℚ 1
  have hX2 : (MvPolynomial.X (R := ℚ) (2 : Fin 3)).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X ℚ 2
  fin_cases i
  · simpa [sharpFamilyForms] using hX0.pow d
  · dsimp only [sharpFamilyForms, Matrix.cons_val_one, Matrix.cons_val_zero]
    have h1 : (MvPolynomial.C A * MvPolynomial.X (R := ℚ) (1 : Fin 3)).IsHomogeneous 1 := by
      simpa using (MvPolynomial.isHomogeneous_C (Fin 3) A).mul hX1
    have hsub : (MvPolynomial.X (R := ℚ) (1 : Fin 3) - MvPolynomial.X 2).IsHomogeneous 1 :=
      hX1.sub hX2
    have hpow : ((MvPolynomial.X (R := ℚ) (1 : Fin 3) - MvPolynomial.X 2) ^ (d - 1)).IsHomogeneous
        (d - 1) := by
      simpa using hsub.pow (d - 1)
    have hmul := h1.mul hpow
    rwa [Nat.add_sub_of_le (by omega : 1 ≤ d)] at hmul
  · simpa [sharpFamilyForms] using hX2.pow d

private lemma sharpFamilyForms_noCommonZero_over {L : Type*} [Field L] [CharZero L]
    (d : ℕ) (hd : 2 ≤ d) (A : ℚ) (hA : A ≠ 0) :
    HomogMap.NoCommonZero (fun i => (sharpFamilyForms d A i).map (algebraMap ℚ L)) := by
  intro v hv hzero
  have h0 : MvPolynomial.eval v ((sharpFamilyForms d A 0).map (algebraMap ℚ L)) = 0 :=
    congrFun hzero 0
  have h1 : MvPolynomial.eval v ((sharpFamilyForms d A 1).map (algebraMap ℚ L)) = 0 :=
    congrFun hzero 1
  have h2 : MvPolynomial.eval v ((sharpFamilyForms d A 2).map (algebraMap ℚ L)) = 0 :=
    congrFun hzero 2
  simp only [sharpFamilyForms, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, map_pow, map_mul, map_sub, MvPolynomial.map_C,
    MvPolynomial.map_X, MvPolynomial.eval_C, MvPolynomial.eval_X] at h0 h1 h2
  have hx : v 0 = 0 := eq_zero_of_pow_eq_zero h0
  have hz : v 2 = 0 := eq_zero_of_pow_eq_zero h2
  rw [hz, sub_zero] at h1
  have hAL : algebraMap ℚ L A ≠ 0 := by
    intro h0A
    exact hA ((map_eq_zero (algebraMap ℚ L)).mp h0A)
  have hy_pow : v 1 ^ d = 0 := by
    have h1' : algebraMap ℚ L A * v 1 ^ d = 0 := by
      calc
        algebraMap ℚ L A * v 1 ^ d
            = algebraMap ℚ L A * (v 1 * v 1 ^ (d - 1)) := by
              congr 1
              conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ d), pow_succ']
        _ = algebraMap ℚ L A * v 1 * v 1 ^ (d - 1) := by ring
        _ = 0 := h1
    rcases mul_eq_zero.mp h1' with hA0 | hy0
    · exact absurd hA0 hAL
    · exact hy0
  have hy : v 1 = 0 := eq_zero_of_pow_eq_zero hy_pow
  apply hv
  ext i
  fin_cases i
  · exact hx
  · exact hy
  · exact hz

private noncomputable def sharpNullCofactors (d : ℕ) (A : ℚ) (p : Fin 3 × Fin 3) :
    MvPolynomial (Fin 3) ℚ :=
  match p.1.1, p.2.1 with
  | 0, 0 => MvPolynomial.X 0 ^ (d - 1)
  | 1, 1 =>
      MvPolynomial.C A⁻¹ *
        ∑ r ∈ Finset.Ico (d - 1) (2 * d - 1),
          MvPolynomial.C (((2 * (d - 1)).choose r : ℕ) : ℚ) *
            (MvPolynomial.X 1 - MvPolynomial.X 2) ^ (r - (d - 1)) *
            MvPolynomial.X 2 ^ (2 * (d - 1) - r)
  | 1, 2 =>
      ∑ r ∈ Finset.range (d - 1),
        MvPolynomial.C (((2 * (d - 1)).choose r : ℕ) : ℚ) *
          MvPolynomial.X 1 *
          (MvPolynomial.X 1 - MvPolynomial.X 2) ^ r *
          MvPolynomial.X 2 ^ (2 * (d - 1) - r - d)
  | 2, 2 => MvPolynomial.X 2 ^ (d - 1)
  | _, _ => 0

private lemma sharpNullCofactors_isHomogeneous (d : ℕ) (hd : 2 ≤ d) (A : ℚ)
    (p : Fin 3 × Fin 3) :
    (sharpNullCofactors d A p).IsHomogeneous (d - 1) := by
  have hX0 : (MvPolynomial.X (R := ℚ) (0 : Fin 3)).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X ℚ 0
  have hX1 : (MvPolynomial.X (R := ℚ) (1 : Fin 3)).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X ℚ 1
  have hX2 : (MvPolynomial.X (R := ℚ) (2 : Fin 3)).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X ℚ 2
  have hsub : (MvPolynomial.X (R := ℚ) (1 : Fin 3) - MvPolynomial.X 2).IsHomogeneous 1 :=
    hX1.sub hX2
  rcases p with ⟨k, j⟩
  fin_cases k <;> fin_cases j <;> dsimp only [sharpNullCofactors]
  · simpa using hX0.pow (d - 1)
  · exact MvPolynomial.isHomogeneous_zero _ _ _
  · exact MvPolynomial.isHomogeneous_zero _ _ _
  · exact MvPolynomial.isHomogeneous_zero _ _ _
  · have hsum : (∑ r ∈ Finset.Ico (d - 1) (2 * d - 1),
        MvPolynomial.C (((2 * (d - 1)).choose r : ℕ) : ℚ) *
          (MvPolynomial.X (R := ℚ) (1 : Fin 3) - MvPolynomial.X 2) ^ (r - (d - 1)) *
          MvPolynomial.X 2 ^ (2 * (d - 1) - r)).IsHomogeneous (d - 1) := by
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun r hr => ?_
      rw [Finset.mem_Ico] at hr
      have h1 : (MvPolynomial.C (((2 * (d - 1)).choose r : ℕ) : ℚ) *
          (MvPolynomial.X (R := ℚ) (1 : Fin 3) - MvPolynomial.X 2) ^ (r - (d - 1))).IsHomogeneous
            (r - (d - 1)) := by
        simpa only [zero_add, one_mul] using
          (MvPolynomial.isHomogeneous_C (Fin 3) (((2 * (d - 1)).choose r : ℕ) : ℚ)).mul
            (hsub.pow (r - (d - 1)))
      have h2 := h1.mul (by simpa only [one_mul] using hX2.pow (2 * (d - 1) - r))
      have hdeg : r - (d - 1) + (2 * (d - 1) - r) = d - 1 := by omega
      rwa [hdeg] at h2
    simpa only [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 3) A⁻¹).mul hsum
  · refine MvPolynomial.IsHomogeneous.sum _ _ _ fun r hr => ?_
    rw [Finset.mem_range] at hr
    have h1 : (MvPolynomial.C (((2 * (d - 1)).choose r : ℕ) : ℚ) *
        MvPolynomial.X (R := ℚ) (1 : Fin 3)).IsHomogeneous 1 := by
      simpa only [zero_add] using
        (MvPolynomial.isHomogeneous_C (Fin 3) (((2 * (d - 1)).choose r : ℕ) : ℚ)).mul hX1
    have h2 := h1.mul (by simpa only [one_mul] using hsub.pow r)
    have h3 := h2.mul (by simpa only [one_mul] using hX2.pow (2 * (d - 1) - r - d))
    have hdeg : 1 + r + (2 * (d - 1) - r - d) = d - 1 := by omega
    rwa [hdeg] at h3
  · exact MvPolynomial.isHomogeneous_zero _ _ _
  · exact MvPolynomial.isHomogeneous_zero _ _ _
  · simpa using hX2.pow (d - 1)

private lemma sharpNullCofactors_identity (d : ℕ) (hd : 2 ≤ d) (A : ℚ) (hA : A ≠ 0)
    (v : Fin 3 → ℚ) (k : Fin 3) :
    ∑ j : Fin 3, MvPolynomial.eval v (sharpNullCofactors d A (k, j)) *
        MvPolynomial.eval v (sharpFamilyForms d A j) =
      v k ^ ((d - 1) + d) := by
  fin_cases k
  · simp [Fin.sum_univ_three, sharpNullCofactors, sharpFamilyForms, pow_add]
  · rw [Fin.sum_univ_three]
    have h10 : sharpNullCofactors d A (1, 0) = 0 := rfl
    have h11 : sharpNullCofactors d A (1, 1) =
        MvPolynomial.C A⁻¹ *
          ∑ r ∈ Finset.Ico (d - 1) (2 * d - 1),
            MvPolynomial.C (((2 * (d - 1)).choose r : ℕ) : ℚ) *
              (MvPolynomial.X 1 - MvPolynomial.X 2) ^ (r - (d - 1)) *
              MvPolynomial.X 2 ^ (2 * (d - 1) - r) := rfl
    have h12 : sharpNullCofactors d A (1, 2) =
        ∑ r ∈ Finset.range (d - 1),
          MvPolynomial.C (((2 * (d - 1)).choose r : ℕ) : ℚ) *
            MvPolynomial.X 1 *
            (MvPolynomial.X 1 - MvPolynomial.X 2) ^ r *
            MvPolynomial.X 2 ^ (2 * (d - 1) - r - d) := rfl
    change MvPolynomial.eval v (sharpNullCofactors d A (1, 0)) *
        MvPolynomial.eval v (sharpFamilyForms d A 0) +
      MvPolynomial.eval v (sharpNullCofactors d A (1, 1)) *
        MvPolynomial.eval v (sharpFamilyForms d A 1) +
      MvPolynomial.eval v (sharpNullCofactors d A (1, 2)) *
        MvPolynomial.eval v (sharpFamilyForms d A 2) = v 1 ^ ((d - 1) + d)
    rw [h10, h11, h12]
    simp only [sharpFamilyForms, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, map_zero, zero_mul, zero_add,
      map_mul, map_sum, map_pow, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X]
    have hterm1 :
        (A⁻¹ * ∑ r ∈ Finset.Ico (d - 1) (2 * d - 1),
          ((2 * (d - 1)).choose r : ℚ) * (v 1 - v 2) ^ (r - (d - 1)) * v 2 ^ (2 * (d - 1) - r)) *
          (A * v 1 * (v 1 - v 2) ^ (d - 1)) =
        v 1 * ∑ r ∈ Finset.Ico (d - 1) (2 * d - 1),
          ((2 * (d - 1)).choose r : ℚ) * (v 1 - v 2) ^ r * v 2 ^ (2 * (d - 1) - r) := by
      have hcancel : A⁻¹ * A = 1 := inv_mul_cancel₀ hA
      calc
        (A⁻¹ * ∑ r ∈ Finset.Ico (d - 1) (2 * d - 1),
            ((2 * (d - 1)).choose r : ℚ) * (v 1 - v 2) ^ (r - (d - 1)) * v 2 ^ (2 * (d - 1) - r)) *
            (A * v 1 * (v 1 - v 2) ^ (d - 1))
            = (A⁻¹ * A) * (v 1 * ((∑ r ∈ Finset.Ico (d - 1) (2 * d - 1),
                ((2 * (d - 1)).choose r : ℚ) * (v 1 - v 2) ^ (r - (d - 1)) * v 2 ^ (2 * (d - 1) - r)) *
                (v 1 - v 2) ^ (d - 1))) := by ring
        _ = v 1 * ∑ r ∈ Finset.Ico (d - 1) (2 * d - 1),
              ((2 * (d - 1)).choose r : ℚ) * (v 1 - v 2) ^ (r - (d - 1)) * v 2 ^ (2 * (d - 1) - r) *
                (v 1 - v 2) ^ (d - 1) := by rw [hcancel, one_mul, Finset.sum_mul]
        _ = v 1 * ∑ r ∈ Finset.Ico (d - 1) (2 * d - 1),
              ((2 * (d - 1)).choose r : ℚ) * (v 1 - v 2) ^ r * v 2 ^ (2 * (d - 1) - r) := by
            congr 1
            refine Finset.sum_congr rfl fun r hr => ?_
            rw [Finset.mem_Ico] at hr
            have hexp : (v 1 - v 2) ^ (r - (d - 1)) * (v 1 - v 2) ^ (d - 1) = (v 1 - v 2) ^ r := by
              rw [← pow_add, Nat.sub_add_cancel hr.1]
            calc
              ((2 * (d - 1)).choose r : ℚ) * (v 1 - v 2) ^ (r - (d - 1)) * v 2 ^ (2 * (d - 1) - r) *
                  (v 1 - v 2) ^ (d - 1)
                  = ((2 * (d - 1)).choose r : ℚ) *
                      ((v 1 - v 2) ^ (r - (d - 1)) * (v 1 - v 2) ^ (d - 1)) *
                      v 2 ^ (2 * (d - 1) - r) := by ring
              _ = ((2 * (d - 1)).choose r : ℚ) * (v 1 - v 2) ^ r * v 2 ^ (2 * (d - 1) - r) := by
                  rw [hexp]
    have hterm2 :
        (∑ r ∈ Finset.range (d - 1),
          ((2 * (d - 1)).choose r : ℚ) * v 1 * (v 1 - v 2) ^ r * v 2 ^ (2 * (d - 1) - r - d)) *
          v 2 ^ d =
        v 1 * ∑ r ∈ Finset.range (d - 1),
          ((2 * (d - 1)).choose r : ℚ) * (v 1 - v 2) ^ r * v 2 ^ (2 * (d - 1) - r) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.mem_range] at hr
      have hexp : v 2 ^ (2 * (d - 1) - r - d) * v 2 ^ d = v 2 ^ (2 * (d - 1) - r) := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      calc
        ((2 * (d - 1)).choose r : ℚ) * v 1 * (v 1 - v 2) ^ r * v 2 ^ (2 * (d - 1) - r - d) * v 2 ^ d
            = v 1 * (((2 * (d - 1)).choose r : ℚ) * (v 1 - v 2) ^ r *
                (v 2 ^ (2 * (d - 1) - r - d) * v 2 ^ d)) := by ring
        _ = v 1 * (((2 * (d - 1)).choose r : ℚ) * (v 1 - v 2) ^ r * v 2 ^ (2 * (d - 1) - r)) := by
            rw [hexp]
    rw [hterm1, hterm2, ← mul_add, add_comm]
    have hsplit :
        (∑ r ∈ Finset.range (d - 1),
            ((2 * (d - 1)).choose r : ℚ) * (v 1 - v 2) ^ r * v 2 ^ (2 * (d - 1) - r)) +
          (∑ r ∈ Finset.Ico (d - 1) (2 * d - 1),
            ((2 * (d - 1)).choose r : ℚ) * (v 1 - v 2) ^ r * v 2 ^ (2 * (d - 1) - r)) =
        ∑ r ∈ Finset.range (2 * (d - 1) + 1),
          ((2 * (d - 1)).choose r : ℚ) * (v 1 - v 2) ^ r * v 2 ^ (2 * (d - 1) - r) := by
      have h2d : 2 * d - 1 = 2 * (d - 1) + 1 := by omega
      rw [h2d]
      exact Finset.sum_range_add_sum_Ico _ (by omega)
    rw [hsplit]
    have hbinom :
        ∑ r ∈ Finset.range (2 * (d - 1) + 1),
          ((2 * (d - 1)).choose r : ℚ) * (v 1 - v 2) ^ r * v 2 ^ (2 * (d - 1) - r) =
        ((v 1 - v 2) + v 2) ^ (2 * (d - 1)) := by
      rw [add_pow]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hbinom, sub_add_cancel]
    have hexp : 2 * (d - 1) + 1 = (d - 1) + d := by omega
    rw [← pow_succ', hexp]
  · simp [Fin.sum_univ_three, sharpNullCofactors, sharpFamilyForms, pow_add]

private lemma absLogHeight_rat_eq_logHeight (P : ProjSpace ℚ 2) :
    absLogHeight P = Projectivization.logHeight P := by
  simp only [absLogHeight, NumberField.totalWeight_eq_finrank, Module.finrank_self, Nat.cast_one,
    div_one]

private lemma absLogHeight_invLinePoint (n : ℕ) (hn : 1 ≤ n) :
    absLogHeight (invLinePoint n) = Real.log (n : ℝ) := by
  rw [absLogHeight_rat_eq_logHeight, invLinePoint, Projectivization.logHeight_mk]
  have hgcd : Finset.univ.gcd (![(n : ℤ), 0, 1] : Fin 3 → ℤ) = 1 := by
    have h1 : Finset.univ.gcd (![(n : ℤ), 0, 1] : Fin 3 → ℤ) ∣ (1 : ℤ) :=
      Finset.gcd_dvd (Finset.mem_univ (2 : Fin 3))
    have hnorm : normalize (Finset.univ.gcd (![(n : ℤ), 0, 1] : Fin 3 → ℤ)) =
        Finset.univ.gcd (![(n : ℤ), 0, 1] : Fin 3 → ℤ) := Finset.normalize_gcd
    have habs : (Finset.univ.gcd (![(n : ℤ), 0, 1] : Fin 3 → ℤ)).natAbs = 1 :=
      Nat.eq_one_of_dvd_one (Int.natAbs_dvd_natAbs.mpr h1)
    have hor : Finset.univ.gcd (![(n : ℤ), 0, 1] : Fin 3 → ℤ) = 1 ∨
        Finset.univ.gcd (![(n : ℤ), 0, 1] : Fin 3 → ℤ) = -1 := by omega
    rcases hor with h | h
    · exact h
    · rw [h] at hnorm
      have hneg1 : normalize (-1 : ℤ) = 1 := by decide
      rw [hneg1] at hnorm
      omega
  have hcast : (![(n : ℚ), 0, 1] : Fin 3 → ℚ) = Int.cast ∘ (![(n : ℤ), 0, 1] : Fin 3 → ℤ) := by
    ext i; fin_cases i <;> simp
  rw [hcast, Rat.logHeight_eq_max_abs_of_gcd_eq_one hgcd]
  congr 1
  have hsup : (⨆ i : Fin 3, |![(n : ℤ), 0, 1] i|) = (n : ℤ) := by
    apply le_antisymm
    · refine ciSup_le fun i => ?_
      fin_cases i
      · simp
      · simp
      · simp; omega
    · have hle := le_ciSup (f := fun i : Fin 3 => |![(n : ℤ), 0, 1] i|)
        (Set.finite_range _).bddAbove (0 : Fin 3)
      simpa using hle
  exact_mod_cast hsup

private lemma sharpFamily_step_sharpPoint (d : ℕ) (hd : 2 ≤ d) (A : ℚ)
    (fA : ProjectiveEndo ℚ 2 d) (hfA : fA.forms = sharpFamilyForms d A) (x : ℕ) :
    fA.toFun (sharpPoint x) = invLinePoint (x ^ d) := by
  simp only [sharpPoint, invLinePoint, ProjectiveEndo.toFun_mk]
  rw [Projectivization.mk_eq_mk_iff]
  refine ⟨1, ?_⟩
  ext i
  fin_cases i
  · simp [HomogMap.evalVec, hfA, sharpFamilyForms]
  · simp [HomogMap.evalVec, hfA, sharpFamilyForms, zero_pow (by omega : d - 1 ≠ 0)]
  · simp [HomogMap.evalVec, hfA, sharpFamilyForms]

private lemma sharpFamily_step_invLinePoint (d : ℕ) (A : ℚ)
    (fA : ProjectiveEndo ℚ 2 d) (hfA : fA.forms = sharpFamilyForms d A) (n : ℕ) :
    fA.toFun (invLinePoint n) = invLinePoint (n ^ d) := by
  simp only [invLinePoint, ProjectiveEndo.toFun_mk]
  rw [Projectivization.mk_eq_mk_iff]
  refine ⟨1, ?_⟩
  ext i
  fin_cases i
  · simp [HomogMap.evalVec, hfA, sharpFamilyForms]
  · simp [HomogMap.evalVec, hfA, sharpFamilyForms]
  · simp [HomogMap.evalVec, hfA, sharpFamilyForms]

private lemma sharpFamily_orbit (d : ℕ) (hd : 2 ≤ d) (A : ℚ)
    (fA : ProjectiveEndo ℚ 2 d) (hfA : fA.forms = sharpFamilyForms d A)
    (x : ℕ) (m : ℕ) (hm : 1 ≤ m) :
    fA.toFun^[m] (sharpPoint x) = invLinePoint (x ^ (d ^ m)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction k with
  | zero =>
    simpa using sharpFamily_step_sharpPoint d hd A fA hfA x
  | succ k ih =>
    have hsucc : 1 + (k + 1) = (1 + k) + 1 := by omega
    rw [hsucc, Function.iterate_succ_apply', ih (by omega),
      sharpFamily_step_invLinePoint d A fA hfA (x ^ (d ^ (1 + k))), ← pow_mul, ← pow_succ]

private lemma sharpFamily_canonicalHeight (d : ℕ) (hd : 2 ≤ d) (A : ℚ)
    (fA : ProjectiveEndo ℚ 2 d) (hfA : fA.forms = sharpFamilyForms d A)
    (x : ℕ) (hx : 2 ≤ x) :
    canonicalHeight fA.toFun absLogHeight d (sharpPoint x) = Real.log (x : ℝ) := by
  have htend : Filter.Tendsto (fun m : ℕ => absLogHeight (fA.toFun^[m] (sharpPoint x)) / (d : ℝ) ^ m)
      Filter.atTop (nhds (Real.log (x : ℝ))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    rw [sharpFamily_orbit d hd A fA hfA x m hm]
    have hpos : 1 ≤ x ^ (d ^ m) := Nat.one_le_pow _ _ (by omega)
    rw [absLogHeight_invLinePoint (x ^ (d ^ m)) hpos, Nat.cast_pow, Real.log_pow]
    have hdm : (d : ℝ) ^ m ≠ 0 := pow_ne_zero m (by exact_mod_cast (by omega : d ≠ 0))
    push_cast
    rw [mul_div_cancel_left₀ _ hdm]
  exact htend.limUnder_eq

private lemma sharpAffineMap_hasFDerivAt (d : ℕ) (hd : 2 ≤ d) (A : ℚ) :
    HasFDerivAt (sharpAffineMap d (A : ℝ))
      (Matrix.toLin' ((sharpOriginJacobian d A).map (Rat.cast : ℚ → ℝ))).toContinuousLinearMap 0 := by
  let L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    (Matrix.toLin' ((sharpOriginJacobian d A).map (Rat.cast : ℚ → ℝ))).toContinuousLinearMap
  have hLpi : L = ContinuousLinearMap.pi (fun i : Fin 2 =>
      (ContinuousLinearMap.proj (R := ℝ) i).comp L) := by
    ext v i; rfl
  change HasFDerivAt (fun p : Fin 2 → ℝ => fun i : Fin 2 => sharpAffineMap d (A : ℝ) p i) L 0
  rw [hLpi, hasFDerivAt_pi]
  intro i
  fin_cases i <;> dsimp only
  · have hp0 : HasFDerivAt (fun p : Fin 2 → ℝ => p 0) (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)) 0 :=
      hasFDerivAt_apply 0 0
    have hpow := hp0.pow d
    have h0pow : (0 : ℝ) ^ (d - 1) = 0 := zero_pow (by omega)
    have hcoord0 : HasFDerivAt (fun p : Fin 2 → ℝ => p 0 ^ d) (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) 0 := by
      simpa [h0pow] using hpow
    have hL0 : (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).comp L = 0 := by
      ext v
      simp [L, sharpOriginJacobian, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    change HasFDerivAt (fun p : Fin 2 → ℝ => sharpAffineMap d (A : ℝ) p 0)
      ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).comp L) 0
    rw [hL0]
    simpa [sharpAffineMap] using hcoord0
  · have hp1 : HasFDerivAt (fun p : Fin 2 → ℝ => p 1) (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)) 0 :=
      hasFDerivAt_apply 1 0
    have hleft : HasFDerivAt (fun p : Fin 2 → ℝ => (A : ℝ) * p 1)
        ((A : ℝ) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)) 0 :=
      hp1.const_mul (A : ℝ)
    have hsub : HasFDerivAt (fun p : Fin 2 → ℝ => p 1 - 1)
        (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)) 0 :=
      hp1.sub_const 1
    have hright := hsub.pow (d - 1)
    have hmul := hleft.mul hright
    have hL1 : (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).comp L =
        ((A : ℝ) * (0 : Fin 2 → ℝ) 1) • (((d - 1) • ((0 : Fin 2 → ℝ) 1 - 1) ^ (d - 1 - 1)) •
          ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)) +
        ((0 : Fin 2 → ℝ) 1 - 1) ^ (d - 1) • ((A : ℝ) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)) := by
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        smul_apply, Pi.zero_apply,
        mul_zero, zero_smul, zero_add, zero_sub, smul_eq_mul, L, LinearMap.coe_toContinuousLinearMap',
        sharpOriginJacobian, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Rat.cast_zero, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one]
      ring
    change HasFDerivAt (fun p : Fin 2 → ℝ => sharpAffineMap d (A : ℝ) p 1)
      ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).comp L) 0
    rw [hL1]
    exact hmul

/-- **Remark 7.1, Part 1 (Sharpness family `f_A([X:Y:Z]) = [X^d : A Y (Y-Z)^{d-1} : Z^d]`
over `ℚ`: geometric morphism, orbit, exact Call–Silverman height, and true Fréchet derivative).** -/
theorem rem_7_1_sharpness_morphism_and_height_proved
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
      sharpOriginJacobian d A *ᵥ ![0, (1 : ℚ)] = ((-1 : ℚ) ^ (d - 1) * A) • ![0, (1 : ℚ)] := by
  have hnczQ : (sharpFamilyForms d A).NoCommonZero := by
    have h := sharpFamilyForms_noCommonZero_over (L := ℚ) d hd A hA
    simpa [MvPolynomial.map_id] using h
  let fA : ProjectiveEndo ℚ 2 d :=
    { forms := sharpFamilyForms d A
      homog := sharpFamilyForms_isHomogeneous d hd A
      noCommonZero := hnczQ }
  have hdist : ∃ C : ℝ, 0 ≤ C ∧ ∀ P : ProjSpace ℚ 2,
      |absLogHeight (fA.toFun P) - (d : ℝ) * absLogHeight P| ≤ C := by
    rcases Height.logHeight_eval_le' (K := ℚ) (sharpFamilyForms_isHomogeneous d hd A) with ⟨Cu, hCu⟩
    rcases Height.logHeight_eval_ge' (K := ℚ) (N := d)
      (sharpNullCofactors_isHomogeneous d hd A) with ⟨Cl, hCl⟩
    refine ⟨max 0 (max Cu (-Cl)), le_max_left _ _, fun P => ?_⟩
    induction P using Projectivization.ind with
    | h v hv =>
      rw [ProjectiveEndo.toFun_mk, absLogHeight_rat_eq_logHeight, absLogHeight_rat_eq_logHeight,
        Projectivization.logHeight_mk, Projectivization.logHeight_mk]
      have hup : Height.logHeight (fA.forms.evalVec v) ≤ Cu + (d : ℝ) * Height.logHeight v :=
        hCu v
      have hlo : Cl + (d : ℝ) * Height.logHeight v ≤ Height.logHeight (fA.forms.evalVec v) :=
        hCl (sharpFamilyForms d A) (sharpNullCofactors_identity d hd A hA v)
      rw [abs_le]
      constructor
      · have h1 : -max 0 (max Cu (-Cl)) ≤ Cl := by
          have := le_trans (le_max_right Cu (-Cl)) (le_max_right 0 (max Cu (-Cl)))
          linarith
        linarith
      · have h2 : Cu ≤ max 0 (max Cu (-Cl)) :=
          le_trans (le_max_left Cu (-Cl)) (le_max_right 0 (max Cu (-Cl)))
        linarith
  have horig : fA.toFun originProj = originProj := by
    simp only [originProj, ProjectiveEndo.toFun_mk]
    rw [Projectivization.mk_eq_mk_iff]
    refine ⟨1, ?_⟩
    ext i
    fin_cases i
    · simp [fA, HomogMap.evalVec, sharpFamilyForms, zero_pow (by omega : d ≠ 0)]
    · simp [fA, HomogMap.evalVec, sharpFamilyForms]
    · simp [fA, HomogMap.evalVec, sharpFamilyForms]
  have heig : sharpOriginJacobian d A *ᵥ ![0, (1 : ℚ)] = ((-1 : ℚ) ^ (d - 1) * A) • ![0, (1 : ℚ)] := by
    ext i
    fin_cases i <;> simp [sharpOriginJacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact ⟨fA, rfl, fun L _ _ => sharpFamilyForms_noCommonZero_over d hd A hA, hdist,
    fun x _ m hm => sharpFamily_orbit d hd A fA rfl x m hm,
    fun x hx => sharpFamily_canonicalHeight d hd A fA rfl x hx,
    horig, sharpAffineMap_hasFDerivAt d hd A, heig⟩

/-! ### Part 2: Wandering, no periodic irreducible curve, and unbounded small points -/

private lemma invLinePoint_injective : Function.Injective invLinePoint := by
  intro a b hab
  rw [invLinePoint, invLinePoint, Projectivization.mk_eq_mk_iff] at hab
  rcases hab with ⟨c, hc⟩
  have h2 : (c : ℚ) = 1 := by
    have := congrFun hc 2
    simpa [Units.smul_def] using this
  have h0 : (b : ℚ) = (a : ℚ) := by
    have := congrFun hc 0
    simpa [Units.smul_def, h2] using this
  exact_mod_cast h0.symm

private lemma sharpPoint_injective : Function.Injective sharpPoint := by
  intro a b hab
  rw [sharpPoint, sharpPoint, Projectivization.mk_eq_mk_iff] at hab
  rcases hab with ⟨c, hc⟩
  have h2 : (c : ℚ) = 1 := by
    have := congrFun hc 2
    simpa [Units.smul_def] using this
  have h0 : (b : ℚ) = (a : ℚ) := by
    have := congrFun hc 0
    simpa [Units.smul_def, h2] using this
  exact_mod_cast h0.symm

private lemma pow_pow_strictMono {x d ℓ : ℕ} (hx : 2 ≤ x) (hd : 2 ≤ d) (hℓ : 1 ≤ ℓ) :
    StrictMono (fun m : ℕ => x ^ (d ^ ((m + 1) * ℓ))) := by
  intro a b hab
  have hmul : (a + 1) * ℓ < (b + 1) * ℓ := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have hpow1 : d ^ ((a + 1) * ℓ) < d ^ ((b + 1) * ℓ) :=
    Nat.pow_lt_pow_right (by omega) hmul
  exact Nat.pow_lt_pow_right (by omega) hpow1

private lemma x1_dvd_of_eval_zero_homog {L : Type*} [Field L] {e : ℕ}
    (G : MvPolynomial (Fin 3) L) (hG : G.IsHomogeneous e)
    (hp0 : MvPolynomial.eval₂ Polynomial.C (![Polynomial.X, 0, 1] : Fin 3 → Polynomial L) G = 0) :
    MvPolynomial.X 1 ∣ G := by
  classical
  have hcoeff_zero : ∀ μ ∈ G.support, μ 1 ≠ 0 := by
    intro μ hμ hμ1
    have hdeg_μ : μ 0 + μ 1 + μ 2 = e := by
      have h1 := hG (MvPolynomial.mem_support_iff.mp hμ)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at h1
      simpa [Fin.sum_univ_three] using h1
    have hval : (MvPolynomial.eval₂ Polynomial.C (![Polynomial.X, 0, 1] : Fin 3 → Polynomial L) G).coeff (μ 0) =
        G.coeff μ := by
      rw [MvPolynomial.eval₂_eq', Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single μ]
      · have hprod : (∏ i : Fin 3, (![Polynomial.X, 0, 1] : Fin 3 → Polynomial L) i ^ μ i) =
            Polynomial.X ^ μ 0 := by
          simp [Fin.prod_univ_three, hμ1]
        rw [hprod, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
      · intro ν hν hνμ
        by_cases hν1 : ν 1 = 0
        · have hdeg_ν : ν 0 + ν 1 + ν 2 = e := by
            have h1 := hG (MvPolynomial.mem_support_iff.mp hν)
            rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at h1
            simpa [Fin.sum_univ_three] using h1
          have hν0_ne : ν 0 ≠ μ 0 := by
            intro h0eq
            apply hνμ
            ext i
            fin_cases i
            · exact h0eq
            · change ν 1 = μ 1; rw [hν1, hμ1]
            · change ν 2 = μ 2; omega
          have hprod : (∏ i : Fin 3, (![Polynomial.X, 0, 1] : Fin 3 → Polynomial L) i ^ ν i) =
              Polynomial.X ^ ν 0 := by
            simp [Fin.prod_univ_three, hν1]
          rw [hprod, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right hν0_ne.symm, mul_zero]
        · have hprod0 : (∏ i : Fin 3, (![Polynomial.X, 0, 1] : Fin 3 → Polynomial L) i ^ ν i) = 0 := by
            simp [Fin.prod_univ_three, zero_pow hν1]
          rw [hprod0, mul_zero, Polynomial.coeff_zero]
      · intro hnot; exact absurd hμ hnot
    rw [hp0, Polynomial.coeff_zero] at hval
    exact MvPolynomial.mem_support_iff.mp hμ hval.symm
  refine ⟨∑ μ ∈ G.support, MvPolynomial.monomial (μ - Finsupp.single 1 1) (G.coeff μ), ?_⟩
  conv_lhs => rw [G.as_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  have hμ1 : 1 ≤ μ 1 := Nat.one_le_iff_ne_zero.mpr (hcoeff_zero μ hμ)
  rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
  have hexp : μ = Finsupp.single 1 1 + (μ - Finsupp.single 1 1) := by
    ext i
    fin_cases i
    · simp
    · simp
      omega
    · simp
  rw [← hexp]

/-- **Remark 7.1, Part 2 (No geometric irreducible periodic plane curve contains `P_x`, and
arbitrarily many wandering small `ℚ`-points given unbounded minimal model heights).** -/
theorem rem_7_1_no_periodic_curve_and_unbounded_small_points_proved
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
          ∃ x : ℕ, 2 ≤ x ∧ P = sharpPoint x) := by
  have hwand : ∀ (A : ℚ) (_hA : A ≠ 0) (fA : ProjectiveEndo ℚ 2 d),
      fA.forms = sharpFamilyForms d A →
      ∀ x : ℕ, 2 ≤ x → ¬ IsPreperiodic fA.toFun (sharpPoint x) := by
    intro A _ fA hfA x hx hpre
    let seq : ℕ → ProjSpace ℚ 2 := fun m => fA.toFun^[m + 1] (sharpPoint x)
    have hsub : Set.range seq ⊆ forwardOrbit fA.toFun (sharpPoint x) := by
      rintro _ ⟨m, rfl⟩
      exact ⟨m + 1, rfl⟩
    have hinj : Function.Injective seq := by
      intro m1 m2 heq
      dsimp only [seq] at heq
      rw [sharpFamily_orbit d hd A fA hfA x (m1 + 1) (by omega),
        sharpFamily_orbit d hd A fA hfA x (m2 + 1) (by omega)] at heq
      have hnat := invLinePoint_injective heq
      have hsm := pow_pow_strictMono (ℓ := 1) hx hd le_rfl
      exact hsm.injective (by simpa [mul_one] using hnat)
    exact Set.infinite_range_of_injective hinj (hpre.subset hsub)
  refine ⟨hwand, ?_, ?_⟩
  · intro L _ _ x hx G hGirr ⟨e, hGhom⟩ ℓ hℓ hvan
    classical
    let p : Polynomial L :=
      MvPolynomial.eval₂ Polynomial.C (![Polynomial.X, 0, 1] : Fin 3 → Polynomial L) G
    have hp_root : ∀ m : ℕ, p.IsRoot (((x ^ (d ^ ((m + 1) * ℓ)) : ℕ) : L)) := by
      intro m
      rw [Polynomial.IsRoot.def]
      have heval : Polynomial.eval (((x ^ (d ^ ((m + 1) * ℓ)) : ℕ) : L)) p =
          MvPolynomial.eval ![(x ^ (d ^ ((m + 1) * ℓ)) : L), 0, 1] G := by
        dsimp only [p]
        change Polynomial.evalRingHom (((x ^ (d ^ ((m + 1) * ℓ)) : ℕ) : L))
            (MvPolynomial.eval₂ Polynomial.C (![Polynomial.X, 0, 1] : Fin 3 → Polynomial L) G) = _
        rw [MvPolynomial.hom_eval₂]
        have hcomp : (Polynomial.evalRingHom (((x ^ (d ^ ((m + 1) * ℓ)) : ℕ) : L))).comp
            Polynomial.C = RingHom.id L := by
          ext a; simp
        have hfun : (fun i : Fin 3 =>
            Polynomial.evalRingHom (((x ^ (d ^ ((m + 1) * ℓ)) : ℕ) : L))
              ((![Polynomial.X, 0, 1] : Fin 3 → Polynomial L) i)) =
            ![(x ^ (d ^ ((m + 1) * ℓ)) : L), 0, 1] := by
          ext i
          fin_cases i <;> simp
        rw [hcomp, hfun]
        rfl
      rw [heval]
      exact hvan (m + 1) (by omega)
    have hp0 : p = 0 := by
      by_contra hpne
      let seq : ℕ → L := fun m => ((x ^ (d ^ ((m + 1) * ℓ)) : ℕ) : L)
      have hinj : Function.Injective seq := by
        intro m1 m2 heq
        have hnat : x ^ (d ^ ((m1 + 1) * ℓ)) = x ^ (d ^ ((m2 + 1) * ℓ)) :=
          Nat.cast_injective heq
        exact (pow_pow_strictMono hx hd hℓ).injective hnat
      have hsub : Set.range seq ⊆ (p.roots.toFinset : Set L) := by
        rintro _ ⟨m, rfl⟩
        simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hpne]
        exact hp_root m
      exact Set.infinite_range_of_injective hinj (p.roots.toFinset.finite_toSet.subset hsub)
    rcases x1_dvd_of_eval_zero_homog G hGhom hp0 with ⟨Q, rfl⟩
    have hX1_not_unit : ¬ IsUnit (MvPolynomial.X (R := L) (1 : Fin 3)) := by
      intro hu
      have h0 : IsUnit (MvPolynomial.eval (0 : Fin 3 → L) (MvPolynomial.X 1)) :=
        hu.map (MvPolynomial.eval 0)
      simp at h0
    have hQ_unit : IsUnit Q := by
      rcases hGirr.isUnit_or_isUnit rfl with hu | hu
      · exact absurd hu hX1_not_unit
      · exact hu
    have hQ_eval_unit : IsUnit (MvPolynomial.eval ![(x : L), 1, 1] Q) :=
      hQ_unit.map (MvPolynomial.eval ![(x : L), 1, 1])
    simp only [map_mul, MvPolynomial.eval_X, Matrix.cons_val_one, Matrix.cons_val_zero, one_mul]
    exact hQ_eval_unit.ne_zero
  · intro c' hc' K_cnt fFam hfFam hUnb
    classical
    let B : ℝ := Real.log ((2 + K_cnt : ℕ) : ℝ) / c'
    rcases hUnb B with ⟨A, hA, hMB⟩
    let S : Finset (ProjSpace ℚ 2) := (Finset.Ico 2 (2 + K_cnt)).image sharpPoint
    refine ⟨A, hA, S, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ sharpPoint_injective, Nat.card_Ico]
      omega
    · intro P hP
      simp only [S, Finset.mem_image, Finset.mem_Ico] at hP
      rcases hP with ⟨x, ⟨hx2, hxlt⟩, rfl⟩
      refine ⟨hwand A hA (fFam A hA) (hfFam A hA) x hx2, ?_, ⟨x, hx2, rfl⟩⟩
      rw [sharpFamily_canonicalHeight d hd A (fFam A hA) (hfFam A hA) x hx2]
      have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
      have hlog_le : Real.log (x : ℝ) ≤ Real.log ((2 + K_cnt : ℕ) : ℝ) :=
        Real.log_le_log hx_pos (by exact_mod_cast (le_of_lt hxlt))
      have hB_eq : c' * B = Real.log ((2 + K_cnt : ℕ) : ℝ) := by
        dsimp only [B]
        exact mul_div_cancel₀ _ (ne_of_gt hc')
      calc
        Real.log (x : ℝ) ≤ Real.log ((2 + K_cnt : ℕ) : ℝ) := hlog_le
        _ = c' * B := hB_eq.symm
        _ ≤ c' * minimalModelHeight (fFam A hA) :=
              mul_le_mul_of_nonneg_left hMB (le_of_lt hc')

end MortonSilvermanPlane.Proofs
