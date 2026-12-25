module

public import NHBandPoisson.NondegenerateGaussianSupport
public import NHBandPoisson.FiniteProductAbsoluteContinuity
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Nondegenerate Euclidean Gaussian laws assign zero mass to every
Lebesgue null set. -/

@[expose] public section

noncomputable section

open Function MeasureTheory ProbabilityTheory Set WithLp
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem absolutelyContinuous_stdGaussian_euclideanSpace :
    stdGaussian (EuclideanSpace ℝ I) ≪ volume := by
  let e := MeasurableEquiv.toLp 2 (I → ℝ)
  have hπ : Measure.pi (fun _ : I ↦ gaussianReal 0 1) ≪ (volume : Measure (I → ℝ)) :=
    absolutelyContinuous_pi_fintype _ _ (fun _ ↦ gaussianReal_absolutelyContinuous 0 one_ne_zero)
  rw [← map_pi_eq_stdGaussian, ← (PiLp.volume_preserving_toLp I).map_eq]
  exact e.measurableEmbedding.absolutelyContinuous_map hπ

omit [DecidableEq I] in
theorem volume_absolutelyContinuous_stdGaussian_euclideanSpace :
    volume ≪ stdGaussian (EuclideanSpace ℝ I) := by
  let e := MeasurableEquiv.toLp 2 (I → ℝ)
  have hπ : (volume : Measure (I → ℝ)) ≪ Measure.pi (fun _ : I ↦ gaussianReal 0 1) :=
    absolutelyContinuous_pi_fintype _ _ (fun _ ↦ gaussianReal_absolutelyContinuous' 0 one_ne_zero)
  rw [← map_pi_eq_stdGaussian, ← (PiLp.volume_preserving_toLp I).map_eq]
  exact e.measurableEmbedding.absolutelyContinuous_map hπ

set_option maxHeartbeats 1200000 in
theorem multivariateGaussian_zero_equivalent_volume_of_posDef {K : GaussianCovarianceCone I}
    (hK : K.val.PosDef) : multivariateGaussian (0 : EuclideanSpace ℝ I) K.val ≪ volume ∧
        volume ≪ multivariateGaussian (0 : EuclideanSpace ℝ I) K.val := by
  let V := EuclideanSpace ℝ I
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt K.val)
  have hL : Surjective L := surjective_sampleGaussianAtCovariance hK
  have hDet : L.det ≠ 0 := by
    intro hd
    exact (LinearMap.range_lt_top_of_det_eq_zero hd).ne (LinearMap.range_eq_top.mpr hL)
  rw [← map_stdGaussian_sampleGaussianAtCovariance K]
  change (stdGaussian V).map L ≪ volume ∧ volume ≪ (stdGaussian V).map L
  have hVol := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure V) hDet
  have hf := absolutelyContinuous_stdGaussian_euclideanSpace.map L.continuous.measurable
  have hr := volume_absolutelyContinuous_stdGaussian_euclideanSpace.map L.continuous.measurable
  change (volume : Measure V).map L = ENNReal.ofReal |(L.det)⁻¹| • volume at hVol
  rw [hVol] at hf hr
  exact ⟨hf.trans Measure.smul_absolutelyContinuous, (Measure.absolutelyContinuous_smul
    (ENNReal.ofReal_ne_zero_iff.mpr (abs_pos.mpr (inv_ne_zero hDet)))).trans hr⟩

end NHBandPoisson
