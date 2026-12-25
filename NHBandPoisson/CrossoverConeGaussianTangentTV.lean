module

public import NHBandPoisson.GaussianPrecisionDensity
public import NHBandPoisson.NormalizedDensityTotalVariationLimit

/-! Positive definite Gaussian laws depend continuously on covariance
in total variation. -/

public noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory WithLp
open scoped ENNReal Topology Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

local notation "V" => EuclideanSpace ℝ I
local notation "K" => {A : Matrix I I ℝ // Matrix.PosDef A}

private def crossoverConeGaussianDensity (A : K) (x : V) : ℝ≥0∞ :=
  ENNReal.ofReal (((Real.sqrt A.val.det)⁻¹*(Real.sqrt (2*Real.pi))⁻¹^Fintype.card I)*
    Real.exp (-(x ⬝ᵥ A.val⁻¹ *ᵥ x)/2))

private theorem measurable_crossoverConeGaussianDensity (A : K) :
    Measurable (crossoverConeGaussianDensity A) := by
  unfold crossoverConeGaussianDensity dotProduct Matrix.mulVec
  fun_prop

private theorem continuous_crossoverConeGaussianDensity_covariance (x : V) :
    Continuous (fun A : K ↦ crossoverConeGaussianDensity A x) := by
  have hR (A : K) : ContinuousAt Ring.inverse A.val.det := by
    simpa only [Ring.inverse_eq_inv'] using (continuousAt_inv₀ A.property.det_pos.ne')
  have hInv : Continuous (fun A : K ↦ A.val⁻¹) := by
    apply continuous_iff_continuousAt.mpr
    intro A
    exact (continuousAt_matrix_inv A.val (hR A)).comp continuous_subtype_val.continuousAt
  have hD : Continuous (fun A : K ↦ (Real.sqrt A.val.det)⁻¹) :=
    (Real.continuous_sqrt.comp continuous_subtype_val.matrix_det).inv₀
      (fun A ↦ (Real.sqrt_pos.mpr A.property.det_pos).ne')
  have hQ : Continuous (fun A : K ↦ x ⬝ᵥ A.val⁻¹ *ᵥ x) := by
    unfold dotProduct Matrix.mulVec
    exact continuous_finsetSum _ fun i _ ↦ continuous_const.mul
      (continuous_finsetSum _ fun j _ ↦ (hInv.matrix_elem i j).mul continuous_const)
  exact ENNReal.continuous_ofReal.comp
    ((hD.mul_const _).mul (Real.continuous_exp.comp (hQ.neg.div_const 2)))

/-- Centered nondegenerate multivariate Gaussian laws converge in total variation
when their covariance matrices converge to a positive definite matrix. -/
theorem tendsto_tvDist_multivariateGaussian_zero_covariance (A₀ : K) :
    Tendsto (fun A : K ↦ tvDist (multivariateGaussian (0:V) A.val)
      (multivariateGaussian (0:V) A₀.val)) (𝓝 A₀) (𝓝 0) := by
  let hM : FirstCountableTopology (Matrix I I ℝ) := by
    change FirstCountableTopology (I → I → ℝ)
    infer_instance
  let hK : FirstCountableTopology K :=
    @TopologicalSpace.firstCountableTopology_induced K (Matrix I I ℝ) _ hM Subtype.val
  have hC : (𝓝 A₀).IsCountablyGenerated := hK.nhds_generated_countable A₀
  apply (@Filter.tendsto_iff_seq_tendsto _ _ _ _ _ hC).mpr
  intro a ha
  let f := crossoverConeGaussianDensity A₀
  let F (n : ℕ) := crossoverConeGaussianDensity (a n)
  have hEq (A : K) : multivariateGaussian (0:V) A.val =
      volume.withDensity (crossoverConeGaussianDensity A) :=
    multivariateGaussian_zero_eq_precisionDensity A.property
  have hM (A : K) : (∫⁻ x, crossoverConeGaussianDensity A x ∂(volume : Measure V)) = 1 := by
    rw [← Measure.restrict_univ (μ := (volume : Measure V)),← withDensity_apply _ MeasurableSet.univ,← hEq,measure_univ]
  have hP (x : V) : Tendsto (fun n ↦ F n x) atTop (𝓝 (f x)) :=
    ((continuous_crossoverConeGaussianDensity_covariance x).continuousAt (x := A₀)).tendsto.comp ha
  have h := tendsto_tvDist_withDensity_of_ae_tendsto_of_mass_one (volume : Measure V) F f
    (fun n ↦ measurable_crossoverConeGaussianDensity (a n))
    (measurable_crossoverConeGaussianDensity A₀) (fun n ↦ hM (a n)) (hM A₀)
    (ae_of_all _ hP)
  simpa only [Function.comp_def,hEq] using h

end NHBandPoisson
