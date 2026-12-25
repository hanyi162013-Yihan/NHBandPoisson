module

public import NHBandPoisson.WeightedPowerGaussianLaw
public import Mathlib.MeasureTheory.Measure.LevyConvergence

/-! The fluctuations of weighted spherical power sums converge whenever
the overlaps of the coordinate-specific weight rows converge. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory
open scoped Topology Matrix RealInnerProductSpace

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

def zeroMeanMultivariateGaussianLaw (A : Matrix I I ℝ) : ProbabilityMeasure (EuclideanSpace ℝ I) :=
  ⟨multivariateGaussian (0 : EuclideanSpace ℝ I) A, inferInstance⟩

theorem tendsto_zeroMeanMultivariateGaussian_of_entrywise
    (A : ℕ → Matrix I I ℝ) (B : Matrix I I ℝ)
    (hA : ∀ n, (A n).PosSemidef) (hB : B.PosSemidef)
    (h : ∀ i j, Tendsto (fun n ↦ A n i j) atTop (𝓝 (B i j))) :
    Tendsto (fun n ↦ zeroMeanMultivariateGaussianLaw (A n)) atTop
      (𝓝 (zeroMeanMultivariateGaussianLaw B)) := by
  apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
  intro v
  change Tendsto (fun n ↦ charFun (multivariateGaussian (0 : EuclideanSpace ℝ I) (A n)) v) atTop
    (𝓝 (charFun (multivariateGaussian (0 : EuclideanSpace ℝ I) B) v))
  simp_rw [charFun_multivariateGaussian (hA _), charFun_multivariateGaussian hB, inner_zero_right,
    Complex.ofReal_zero, zero_mul, zero_sub]
  have hQ : Tendsto (fun n ↦ v ⬝ᵥ (A n) *ᵥ v) atTop (𝓝 (v ⬝ᵥ B *ᵥ v)) := by
    simp only [dotProduct, Matrix.mulVec]
    exact tendsto_finsetSum _ fun i _ ↦
      (tendsto_finsetSum _ fun j _ ↦ (h i j).mul_const (v j)).const_mul (v i)
  have hE : Continuous (fun x : ℝ ↦ Complex.exp (- ((x : ℂ) / 2))) := by fun_prop
  simpa only [Function.comp_def] using hE.continuousAt.tendsto.comp hQ

theorem tendsto_weightedSphericalPowerMomentLaw_of_weightGram (p : I → ℕ)
    (N L : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (w : ∀ n, I → Fin (L n) → ℝ) (hw : ∀ n i, (∑ j, (w n i j) ^ 2) = 1)
    (K : Matrix I I ℝ) (hK : ∀ i k, Tendsto (fun n ↦ powerWeightGram (w n) i k) atTop (𝓝 (K i k))) :
    Tendsto (fun n ↦ coordinateWeightedProductSumLaw (sphericalCoordinateShareLaw (N n + 1)) (w n)
      (continuous_centeredSphericalPowerMomentFluctuation p (N n)).measurable) atTop
      (𝓝 (zeroMeanMultivariateGaussianLaw (sphericalPowerMomentCovariance p ⊙ K))) := by
  apply tendsto_weightedSphericalPowerMomentLaw_of_gaussianLaw p N L hN w hw
  simp_rw [coordinateWeightedProductSumLaw_sphericalPowerGaussian]
  have hKG : Tendsto (fun n ↦ powerWeightGram (w n)) atTop (𝓝 K) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun k ↦ hK i k
  have hKP : K.PosSemidef :=
    Matrix.posSemidef_is_closed.mem_of_tendsto hKG
      (Eventually.of_forall fun n ↦ posSemidef_powerWeightGram (w n))
  refine tendsto_zeroMeanMultivariateGaussian_of_entrywise _ _ (fun n ↦ posSemidef_weightedPowerMomentCovariance p (w n))
    ((posSemidef_sphericalPowerMomentCovariance p).hadamard hKP) fun i k ↦ ?_
  exact (hK i k).const_mul (sphericalPowerMomentCovariance p i k)

end NHBandPoisson
