module

public import NHBandPoisson.RevisedCoreEntryTail
public import NHBandPoisson.RevisedCoreWeightedTail
public import NHBandPoisson.RevisedCoreEvaluatorMean

/-! The lower bound for the conditional probability, first for a
normalized pair of traces, then in the original coordinates. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

variable {W : ℕ} {I : Type*} [Fintype I]
local notation "R" => Site W 2
local notation "M" => BandMatrix W 2

theorem revisedCore_completion_tail (hW : 0 < W) (μ : Measure M) [IsProbabilityMeasure μ]
    (h : RevisedCoreColumnMoment W μ) (hd : ∀ᵐ X ∂μ, X.det ≠ 0)
    (hU : RevisedCoreEndRotations (revisedCoreInverseLaw μ))
    (hS : RevisedCoreRowSigns (revisedCoreInverseLaw μ))
    (P : Matrix I R ℂ) (hP : 0 < matrixSquareMass P) :
    (W:ℝ)/512 ≤ ∑ i, (revisedCoreInverseLaw μ).real
      {Y | matrixSquareMass P/512 ≤ ‖revisedCoreImage P i Y‖^2} := by
  let ν := revisedCoreInverseLaw μ
  let : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff measurable_complexMatrixInverse.aemeasurable).mpr inferInstance
  let w (j) := ∑ k, ‖P k j‖^2
  have hw : ∀ j, 0 ≤ w j := fun _ ↦ by unfold w; positivity
  have h₀ : matrixSquareMass P * ((W:ℝ)/18) ≤
      ∑ i, ∑ j, w j * ν.real {Y | 1/4 ≤ ‖Y j i‖^2} := by
    rw [matrixSquareMass,Finset.sum_mul,Finset.sum_comm (f:=fun i j ↦
      w j * ν.real {Y | 1/4 ≤ ‖Y j i‖^2})]
    apply Finset.sum_le_sum
    intro j _
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (revisedCore_entry_tail hW μ h hd hU j) (hw _)
  have h₁ := h₀.trans (Finset.sum_le_sum fun i _ ↦ revisedCoreImage_tail ν hS P hP i)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h₁
  have hc : (Fintype.card (Site W 2):ℝ) = 2*W := by simp [Site]
  rw [hc] at h₁
  apply le_of_mul_le_mul_left _ hP
  change matrixSquareMass P * ((W:ℝ)/512) ≤ matrixSquareMass P *
    ∑ i, ν.real {Y | matrixSquareMass P/512 ≤ ‖revisedCoreImage P i Y‖^2}
  linarith [show 0 ≤ matrixSquareMass P * (W:ℝ) by positivity]

theorem revisedCore_restricted_tail (hW : 0 < W) (V : Fin 2 → M)
    (d : Fin 2 → R → ℂ) (hd : ∀ b j, ‖d b j‖ ≤ 1)
    (h : ∀ b, (V b)ᴴ * V b = (Matrix.diagonal (d b))ᴴ * Matrix.diagonal (d b))
    (hdet : ∀ᵐ X ∂revisedCoreEndLaw W, (revisedCoreRestrict V X).det ≠ 0)
    (P : Matrix I R ℂ) (hP : 0 < matrixSquareMass P) :
    (W:ℝ)/512 ≤ ∑ i, (revisedCoreEndLaw W).real
      {X | matrixSquareMass P/512 ≤ ‖revisedCoreImage P i (revisedCoreRestrict V X)⁻¹‖^2} := by
  have hp := revisedCore_restrict_preserving V d h
  have hdet' : ∀ᵐ X ∂revisedCoreGaussianLaw d, X.det ≠ 0 := by
    have hm : MeasurableSet {X : M | X.det ≠ 0} :=
      (isOpen_ne_fun continuous_id.matrix_det continuous_const).measurableSet
    rw [← hp.map_eq]
    exact (ae_map_iff hp.measurable.aemeasurable hm).mpr hdet
  have hi : MeasurePreserving (fun X : M ↦ X⁻¹) (revisedCoreGaussianLaw d)
      (revisedCoreInverseLaw (revisedCoreGaussianLaw d)) := ⟨measurable_complexMatrixInverse,rfl⟩
  refine (revisedCore_completion_tail hW _ (revisedCore_gaussian_columnMoment d hd)
    hdet' (revisedCore_gaussian_rotations d) (revisedCore_gaussian_signs d) P hP).trans_eq ?_
  apply Finset.sum_congr rfl
  intro i _
  have hs : MeasurableSet {Y | matrixSquareMass P/512 ≤ ‖revisedCoreImage P i Y‖^2} :=
    measurableSet_le measurable_const ((continuous_revisedCoreImage P i).measurable.norm.pow_const 2)
  exact congrArg ENNReal.toReal ((hi.comp hp).measure_preimage hs.nullMeasurableSet).symm

theorem revisedCoreEvaluator_tail (hW : 0 < W) (P : Matrix I R ℂ)
    (V : Fin 2 → M) (hdet : ∀ᵐ X ∂revisedCoreEndLaw W, (revisedCoreRestrict V X).det ≠ 0)
    (b : Fin 2) {A : ℝ} (ha : 0 < A) (hb : A ≤ matrixSquareMass (revisedCoreEvaluator P V b)) :
    (W:ℝ)/512 ≤ ∑ i, (revisedCoreEndLaw W).real
      {X | A/512 ≤ ‖revisedCoreImage P i (revisedCoreRestrict V X)⁻¹‖^2} := by
  obtain ⟨X,hX⟩ := hdet.exists
  have hg := revisedCoreGram_unit V X hX
  obtain ⟨T,hT,hT',ho⟩ := revisedCoreGram_diagonalize V hg
  obtain ⟨d,hd,hD⟩ := revisedCoreGram_scales _ hT ho
  have hu : IsUnit T.det := Matrix.isUnit_det_of_left_inverse
    ((revisedCoreGram_mul V T).symm.trans hT)
  have hdet' : ∀ᵐ Z ∂revisedCoreEndLaw W,
      (revisedCoreRestrict (fun k ↦ V k * T) Z).det ≠ 0 := by
    filter_upwards [hdet] with Z hZ
    rw [revisedCoreRestrict_mul,Matrix.det_mul]
    exact mul_ne_zero hZ hu.ne_zero
  have he (i : R) (Z : M) :
      revisedCoreImage (P*T) i (revisedCoreRestrict (fun k ↦ V k * T) Z)⁻¹ =
      revisedCoreImage P i (revisedCoreRestrict V Z)⁻¹ := by
    unfold revisedCoreImage
    rw [revisedCoreRestrict_mul,Matrix.mul_inv_rev,← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv_cancel_right _ _ hu]
  have hl := hb.trans (revisedCoreEvaluator_mass P V T hT hT' b)
  refine (revisedCore_restricted_tail hW _ d hd hD hdet' (P*T) (ha.trans_le hl)).trans ?_
  refine Finset.sum_le_sum fun i _ ↦ measureReal_mono ?_
  intro Z
  simp only [mem_ofPred_eq,he]
  exact le_trans (div_le_div_of_nonneg_right hl (by norm_num))

end NHBandPoisson
