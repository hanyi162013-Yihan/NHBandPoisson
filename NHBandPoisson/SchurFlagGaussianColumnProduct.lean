module

public import NHBandPoisson.SchurFlagGaussianColumnMoment
public import NHBandPoisson.SchurFlagOrthonormalFrame
public import NHBandPoisson.DependentDensityProduct
public import Mathlib.Order.Interval.Finset.Fin

/-! Integrating the independent triangular columns in the flag chart. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped Matrix.Norms.Elementwise ENNReal BigOperators

namespace NHBandPoisson

variable {k m : ℕ}
local notation "R" => Fin k ⊕ Fin m
local notation "E" => SchurFlagChartCoordinates k m

abbrev SchurFlagPrefixColumns (k : ℕ) := ∀ j : Fin k, Fin (j.val+1) → ℂ

def schurFlagPrefixUpper (t : SchurFlagPrefixColumns k) : Matrix (Fin k) (Fin k) ℂ :=
  .of fun i j ↦ if h : i ≤ j then t j ⟨i.val, Nat.lt_succ_of_le h⟩ else 0

theorem schurFlagPrefixUpper_isUpperTriangular (t : SchurFlagPrefixColumns k) :
    (schurFlagPrefixUpper t).IsUpperTriangular := by
  intro i j hij
  exact dite_eq_right (not_le_of_gt hij)

@[simp] theorem schurFlagPrefixUpper_diag (t : SchurFlagPrefixColumns k) (j : Fin k) :
    schurFlagPrefixUpper t j j = t j (Fin.last j.val) :=
  dite_eq_left le_rfl

theorem schurFlagPrefixUpper_mul_col (V : Matrix R (Fin k) ℂ)
    (t : SchurFlagPrefixColumns k) (j : Fin k) :
    (fun r ↦ (V * schurFlagPrefixUpper t) r j) =
      (V.submatrix id (flagPrefixIndex j)) *ᵥ t j := by
  funext r
  rw [Matrix.mul_apply,sum_eq_sum_embedding_of_zero_outside (flagPrefixIndex j) _
    (fun l hl ↦ by
      rw [schurFlagPrefixUpper_isUpperTriangular t (lt_of_not_ge
        (mt mem_range_flagPrefixIndex_iff.mpr hl)),mul_zero])]
  apply Finset.sum_congr rfl
  intro l _
  have hle : flagPrefixIndex j l ≤ j := mem_range_flagPrefixIndex_iff.mp ⟨l,rfl⟩
  change V r (flagPrefixIndex j l) *
    (if h : flagPrefixIndex j l ≤ j then t j ⟨l.val,Nat.lt_succ_of_le h⟩ else 0) =
      V r (flagPrefixIndex j l) * t j l
  rw [dite_eq_left hle]

def schurFlagColumnExponent {k m : ℕ} (j : Fin k) : ℕ := m + (k-1-j.val)

theorem abs_det_fderiv_schurFlagGaussianFrame_prefix (x : E)
    (t : SchurFlagPrefixColumns k) (ht : schurFlagUpperDirection k m x = schurFlagPrefixUpper t) :
    |(fderiv ℝ (fun z : E ↦ schurFlagChartReadout k m (schurFlagGaussianFrame z)) x).det| =
      ∏ j : Fin k, (‖t j (Fin.last j.val)‖ ^ 2) ^ schurFlagColumnExponent (m := m) j := by
  rw [abs_det_fderiv_schurFlagGaussianFrame_coordinates,ht,Fintype.prod_sigma,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  simp only [schurFlagPrefixUpper_diag,Finset.prod_const,Finset.card_univ]
  have hcard : Fintype.card {i : Fin k // j < i} = k-1-j.val := by
    calc
      Fintype.card {i : Fin k // j < i} = Fintype.card (Set.Ioi j) :=
        @Fintype.card_congr {i : Fin k // j < i} (Set.Ioi j) inferInstance
          (instFintypeIoi j) (Equiv.refl _)
      _ = (Finset.Ioi j).card := Fintype.card_Ioi j
      _ = _ := Fin.card_Ioi j
  rw [hcard,schurFlagColumnExponent,pow_add,pow_mul]
  ac_rfl

def schurFlagColumnIntegral {k m : ℕ} (V : Matrix (Fin k ⊕ Fin m) (Fin k) ℂ)
    (j : Fin k) (t : Fin (j.val+1) → ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal ((‖t (Fin.last j.val)‖ ^ 2) ^ schurFlagColumnExponent (m := m) j) *
    ENNReal.ofReal (Real.exp (-directionLengthSq ((V.submatrix id (flagPrefixIndex j)) *ᵥ t)))

theorem measurable_schurFlagColumnIntegral (V : Matrix R (Fin k) ℂ) (j : Fin k) :
    Measurable (schurFlagColumnIntegral V j) := by
  have hP : Measurable (fun t : Fin (j.val+1) → ℂ ↦
      ENNReal.ofReal ((‖t (Fin.last j.val)‖ ^ 2) ^ schurFlagColumnExponent (m := m) j)) :=
    ENNReal.measurable_ofReal.comp (((measurable_pi_apply _).norm.pow_const _).pow_const _)
  have hE : Measurable (fun t : Fin (j.val+1) → ℂ ↦
      ENNReal.ofReal (Real.exp (-directionLengthSq ((V.submatrix id (flagPrefixIndex j)) *ᵥ t)))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      ((continuous_directionLengthSq.measurable.comp (continuous_const.matrix_mulVec continuous_id).measurable).neg))
  exact hP.mul hE

theorem lintegral_schurFlagColumnProduct
    (U : ComplexUnitary R) (T : Matrix (Fin k) (Fin k) ℂ)
    (hT : T.IsUpperTriangular) (hD : T.det ≠ 0) :
    let V := schurFlagUnitaryColumns U * T
    let P (j : Fin k) := T.submatrix (flagPrefixIndex j) (flagPrefixIndex j)
    (∫⁻ t : SchurFlagPrefixColumns k, ∏ j : Fin k, schurFlagColumnIntegral V j (t j)) =
      ∏ j : Fin k, ENNReal.ofReal (Real.pi ^ (j.val+1) /
        (‖(P j).det‖ ^ 2 * (‖T j j‖ ^ 2) ^ schurFlagColumnExponent (m := m) j)) *
        ((schurFlagColumnExponent (k := k) (m := m) j).factorial : ℝ≥0∞) := by
  intro V P
  rw [lintegral_dependent_pi_prod
    (fun j ↦ schurFlagColumnIntegral V j) (measurable_schurFlagColumnIntegral V)]
  apply Finset.prod_congr rfl
  intro j _
  let Q := (schurFlagUnitaryColumns U).submatrix id (flagPrefixIndex j)
  have hP : (P j).IsUpperTriangular := by
    intro a b h
    exact hT (show flagPrefixIndex j b < flagPrefixIndex j a from h)
  have hp : (P j).det ≠ 0 := hP.det_ne_zero_iff.mpr
    (fun i ↦ hT.det_ne_zero_iff.mp hD (flagPrefixIndex j i))
  have hF : V.submatrix id (flagPrefixIndex j) = Q * P j := by
    ext r c
    change ((schurFlagUnitaryColumns U) * T) r (flagPrefixIndex j c) =
      (Q * P j) r c
    rw [Matrix.mul_apply,sum_eq_sum_embedding_of_zero_outside (flagPrefixIndex j) _
      (fun l hl ↦ by
        have h := lt_of_not_ge (mt mem_range_flagPrefixIndex_iff.mpr hl)
        rw [hT ((mem_range_flagPrefixIndex_iff.mp ⟨c,rfl⟩).trans_lt h),mul_zero])]
    rfl
  simp only [schurFlagColumnIntegral,hF]
  have h := lintegral_schurFlagGaussianColumnMoment Q (schurFlagUnitaryColumns_prefix_gram U j)
    (P j) hP hp (Fin.last j.val) Fin.le_last (schurFlagColumnExponent (m := m) j)
  have hDiag : (P j) (Fin.last j.val) (Fin.last j.val) = T j j := by
    change T (flagPrefixIndex j (Fin.last j.val)) (flagPrefixIndex j (Fin.last j.val)) = T j j
    rw [flagPrefixIndex_last]
  simpa only [Fintype.card_fin,hDiag] using h

end NHBandPoisson
