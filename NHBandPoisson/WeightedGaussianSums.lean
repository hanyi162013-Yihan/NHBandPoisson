module

public import NHBandPoisson.CenteredSphericalParticipationCLT
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-! Independent weighted sums preserve means and add variances.
A unit Euclidean norm of Gaussian weights preserves the Gaussian law. -/

@[expose] public section

noncomputable section

open Function MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace NHBandPoisson

variable {I Ω : Type*} [Fintype I] [MeasurableSpace Ω]

def weightedProductSum (w : I → ℝ) (Z : Ω → ℝ) (x : I → Ω) : ℝ :=
  ∑ i, w i * Z (x i)

theorem measurable_weightedProductSum (w : I → ℝ) {Z : Ω → ℝ} (hZ : Measurable Z) :
    Measurable (weightedProductSum w Z) :=
  Finset.measurable_fun_sum _ fun i _ ↦ (hZ.comp (measurable_pi_apply i)).const_mul _

def weightedProductSumLaw (μ : Measure Ω) [IsProbabilityMeasure μ]
    (w : I → ℝ) {Z : Ω → ℝ} (hZ : Measurable Z) : ProbabilityMeasure ℝ :=
  observationLaw (Measure.pi fun _ : I ↦ μ) (measurable_weightedProductSum w hZ)

theorem memLp_weightedProductSum_two (μ : Measure Ω) [IsProbabilityMeasure μ]
    (w : I → ℝ) {Z : Ω → ℝ} (hZ : MemLp Z 2 μ) :
    MemLp (weightedProductSum w Z) 2 (Measure.pi (fun _ : I ↦ μ)) :=
  memLp_finsetSum _ fun i _ ↦ (hZ.comp_measurePreserving
    (measurePreserving_eval (fun _ : I ↦ μ) i)).const_mul _

theorem integral_weightedProductSum (μ : Measure Ω) [IsProbabilityMeasure μ]
    (w : I → ℝ) {Z : Ω → ℝ} (hZ : MemLp Z 2 μ) :
    (∫ x, weightedProductSum w Z x ∂Measure.pi (fun _ : I ↦ μ)) =
      (∑ i, w i) * ∫ y, Z y ∂μ := by
  let ν := Measure.pi (fun _ : I ↦ μ)
  have hI (i : I) : Integrable (fun x : I → Ω ↦ w i * Z (x i)) ν :=
    ((hZ.comp_measurePreserving (measurePreserving_eval (fun _ : I ↦ μ) i)).integrable (by norm_num)).const_mul _
  have hTerm (i : I) : (∫ x : I → Ω, Z (x i) ∂ν) = ∫ y, Z y ∂μ := by
    have hMP : MeasurePreserving (fun x : I → Ω ↦ x i) ν μ := measurePreserving_eval _ i
    have hM : AEStronglyMeasurable Z (ν.map (fun x : I → Ω ↦ x i)) :=
      hMP.map_eq.symm ▸ hZ.aestronglyMeasurable
    have h := integral_map hMP.aemeasurable hM
    rw [hMP.map_eq] at h
    exact h.symm
  change (∫ x, ∑ i, w i * Z (x i) ∂ν) = _
  simp_rw [integral_finsetSum _ (fun i _ ↦ hI i), integral_const_mul, hTerm, Finset.sum_mul]

theorem variance_weightedProductSum (μ : Measure Ω) [IsProbabilityMeasure μ]
    (w : I → ℝ) {Z : Ω → ℝ} (hZ : MemLp Z 2 μ) :
    variance (weightedProductSum w Z) (Measure.pi (fun _ : I ↦ μ)) =
      (∑ i, (w i) ^ 2) * variance Z μ := by
  let X (i : I) (y : Ω) := w i * Z y
  have hEq : weightedProductSum w Z = ∑ i : I, fun x : I → Ω ↦ X i (x i) := by
    funext x
    rw [Finset.sum_apply]
    rfl
  have hX (i : I) : MemLp (X i) 2 μ := hZ.const_mul _
  rw [hEq, variance_sum_pi hX]
  have hTerm (i : I) : variance (X i) μ = (w i) ^ 2 * variance Z μ := variance_const_mul _ _ _
  simp_rw [hTerm, Finset.sum_mul]

def zeroMeanGaussianLaw (v : ℝ≥0) : ProbabilityMeasure ℝ :=
  ⟨gaussianReal 0 v, inferInstance⟩

set_option maxHeartbeats 850000 in
theorem weightedProductSumLaw_zeroMeanGaussian (v : ℝ≥0) (w : I → ℝ)
    (hW : (∑ i, (w i) ^ 2) = 1) :
    weightedProductSumLaw (zeroMeanGaussianLaw v : Measure ℝ) w measurable_id =
      zeroMeanGaussianLaw v := by
  let μ := (zeroMeanGaussianLaw v : Measure ℝ)
  let ν := Measure.pi (fun _ : I ↦ μ)
  let Y (i : I) (x : I → ℝ) := x i
  have hMP (i : I) : MeasurePreserving (Y i) ν μ := measurePreserving_eval _ i
  have hG (i : I) : HasGaussianLaw (Y i) ν := by
    refine ⟨(hMP i).aemeasurable, ?_⟩
    rw [(hMP i).map_eq]
    change IsGaussian (gaussianReal 0 v)
    infer_instance
  let Z (i : I) (x : I → ℝ) := w i * Y i x
  have hZ (i : I) : HasGaussianLaw (Z i) ν := (hG i).fun_smul (w i)
  have hInd : iIndepFun Z ν :=
    iIndepFun_pi (X := fun i (x : ℝ) ↦ w i * x) (fun _ ↦ (measurable_id.const_mul _).aemeasurable)
  have hSum : HasGaussianLaw (weightedProductSum w (id : ℝ → ℝ)) ν :=
    hInd.hasGaussianLaw_fun_sum hZ
  have hMean : (∫ x, weightedProductSum w (id : ℝ → ℝ) x ∂ν) = 0 := by
    have h := integral_weightedProductSum μ w (memLp_id_gaussianReal 2 : MemLp (id : ℝ → ℝ) 2 μ)
    change _ = (∑ i, w i) * ∫ y : ℝ, y ∂μ at h
    have h0 : (∫ y : ℝ, y ∂μ) = 0 := integral_id_gaussianReal
    rw [h0, mul_zero] at h
    exact h
  have hVar := variance_weightedProductSum μ w (memLp_id_gaussianReal 2 : MemLp (id : ℝ → ℝ) 2 μ)
  rw [hW, one_mul] at hVar
  have hVariance : variance id μ = (v : ℝ) := variance_id_gaussianReal
  apply ProbabilityMeasure.toMeasure_injective
  change ν.map (weightedProductSum w (id : ℝ → ℝ)) = μ
  rw [hSum.map_eq_gaussianReal, hMean, hVar, hVariance]
  simp [μ, zeroMeanGaussianLaw]

theorem weightedProductSumLaw_participationGaussian (w : I → ℝ) (hW : (∑ i, (w i) ^ 2) = 1) :
    weightedProductSumLaw (participationGaussianLaw : Measure ℝ) w measurable_id =
      participationGaussianLaw :=
  weightedProductSumLaw_zeroMeanGaussian 4 w hW

end NHBandPoisson
