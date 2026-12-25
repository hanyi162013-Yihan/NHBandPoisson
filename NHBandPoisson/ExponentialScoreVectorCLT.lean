module

public import NHBandPoisson.ExponentialScoreVectorCovariance
public import Mathlib.Probability.CentralLimitTheorem
public import Mathlib.Probability.CramerWold
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! Joint Gaussian limit for any finite family of centered exponential scores. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory RealInnerProductSpace
open scoped Matrix Topology

namespace NHBandPoisson

variable {I : Type*} [Fintype I]

def exponentialScoreLinearFluctuation (f : I → ℝ → ℝ) (W : ℕ) (x : Fin W → ℝ) : EuclideanSpace ℝ I :=
  WithLp.toLp 2 (fun i ↦ (Real.sqrt W)⁻¹ * ∑ j, f i (x j))

omit [Fintype I] in
theorem continuous_exponentialScoreLinearFluctuation {f : I → ℝ → ℝ}
    (hf : ∀ i, Continuous (f i)) (W : ℕ) :
    Continuous (exponentialScoreLinearFluctuation f W) := by
  apply (PiLp.continuous_toLp 2 (fun _ : I ↦ ℝ)).comp
  apply continuous_pi
  intro i
  exact (continuous_finsetSum _ fun j _ ↦
    (hf i).comp (continuous_apply j)).const_mul _

def exponentialScoreLinearFluctuationLaw {f : I → ℝ → ℝ}
    (hf : ∀ i, Continuous (f i)) (W : ℕ) : ProbabilityMeasure (EuclideanSpace ℝ I) :=
  observationLaw (unitExpSample W) (continuous_exponentialScoreLinearFluctuation hf W).measurable

def exponentialScoreGaussianLaw [DecidableEq I] (f : I → ℝ → ℝ) : ProbabilityMeasure (EuclideanSpace ℝ I) :=
  ⟨multivariateGaussian 0 (exponentialScoreCovariance f), inferInstance⟩

theorem inner_exponentialScoreLinearFluctuation (f : I → ℝ → ℝ) (W : ℕ) (x : Fin W → ℝ)
    (v : EuclideanSpace ℝ I) :
    ⟪v, exponentialScoreLinearFluctuation f W x⟫ =
      (Real.sqrt W)⁻¹ * ∑ j, exponentialScoreProjection f (fun i ↦ v i) (x j) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, exponentialScoreLinearFluctuation,
    exponentialScoreProjection, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem hasLaw_exponentialScoreGaussian_inner [DecidableEq I] {f : I → ℝ → ℝ}
    (hLp : ∀ i, MemLp (f i) 2 (expMeasure 1)) (v : EuclideanSpace ℝ I) :
    HasLaw (fun x : EuclideanSpace ℝ I ↦ ⟪v, x⟫)
      (gaussianReal 0 (v ⬝ᵥ exponentialScoreCovariance f *ᵥ v).toNNReal)
      (exponentialScoreGaussianLaw f : Measure (EuclideanSpace ℝ I)) := by
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ I) (exponentialScoreCovariance f)
  let L := innerSL ℝ v
  have hMean : (∫ x, L x ∂μ) = 0 := by
    rw [L.integral_comp_id_comm IsGaussian.integrable_id]
    change L (∫ x, x ∂multivariateGaussian (0 : EuclideanSpace ℝ I) (exponentialScoreCovariance f)) = 0
    rw [integral_id_multivariateGaussian, map_zero]
  have hVar : variance L μ = v ⬝ᵥ exponentialScoreCovariance f *ᵥ v := by
    change variance (fun x ↦ ⟪v, x⟫) μ = _
    rw [← covarianceBilin_self IsGaussian.memLp_two_id]
    exact covarianceBilin_multivariateGaussian (posSemidef_exponentialScoreCovariance hLp) v v
  refine ⟨L.continuous.measurable.aemeasurable, ?_⟩
  change μ.map L = _
  rw [IsGaussian.map_eq_gaussianReal L, hMean, hVar]

set_option maxHeartbeats 1500000 in
theorem tendsto_exponentialScoreLinearFluctuationLaw [DecidableEq I] (f : I → ℝ → ℝ)
    (hf : ∀ i, Continuous (f i)) (hLp : ∀ i, MemLp (f i) 2 (expMeasure 1))
    (hMean : ∀ i, (∫ x, f i x ∂expMeasure 1) = 0) :
    Tendsto (exponentialScoreLinearFluctuationLaw hf) atTop (𝓝 (exponentialScoreGaussianLaw f)) := by
  let μ := unitExpInfiniteLaw
  let ν := (exponentialScoreGaussianLaw f : Measure (EuclideanSpace ℝ I))
  let G n (x : ℕ → ℝ) := exponentialScoreLinearFluctuation f n (unitExpPrefix n x)
  have hG n : Measurable (G n) := (continuous_exponentialScoreLinearFluctuation hf n).measurable.comp
    (measurable_unitExpPrefix n)
  have hCLT : TendstoInDistribution G atTop (id : EuclideanSpace ℝ I → _) (fun _ ↦ μ) ν := by
    apply TendstoInDistribution.of_inner measurable_id.aemeasurable (fun n ↦ (hG n).aemeasurable)
    intro v
    let g := exponentialScoreProjection f (fun i ↦ v i)
    let X (j : ℕ) (x : ℕ → ℝ) := g (x j)
    have hg : Measurable g := (continuous_exponentialScoreProjection hf _).measurable
    have hX j : Measurable (X j) := hg.comp (measurable_pi_apply j)
    have hI : iIndepFun X μ := iIndepFun_infinitePi (X := fun _ ↦ g) (fun _ ↦ hg)
    have hMP j : MeasurePreserving (fun x : ℕ → ℝ ↦ x j) μ (expMeasure 1) :=
      ⟨measurable_pi_apply j, Measure.infinitePi_map_eval (fun _ ↦ expMeasure 1) j⟩
    have hMap j : μ.map (X j) = (expMeasure 1).map g := by
      change μ.map (g ∘ fun x : ℕ → ℝ ↦ x j) = _
      rw [← Measure.map_map hg (hMP j).measurable, (hMP j).map_eq]
    have hIdent j : IdentDistrib (X j) (X 0) μ μ :=
      ⟨(hX j).aemeasurable, (hX 0).aemeasurable, (hMap j).trans (hMap 0).symm⟩
    have hProj := memLp_exponentialScoreProjection_two hLp (fun i ↦ v i)
    have hLp₀ : MemLp (X 0) 2 μ := hProj.comp_measurePreserving (hMP 0)
    have hMean₀ : (∫ x, X 0 x ∂μ) = 0 := by
      calc
        _ = ∫ x, g x ∂expMeasure 1 :=
          by
            have he := integral_map (hMP 0).aemeasurable hg.aestronglyMeasurable
            rw [(hMP 0).map_eq] at he
            exact he.symm
        _ = _ := integral_exponentialScoreProjection hLp hMean _
    have hVar : variance (X 0) μ = v ⬝ᵥ exponentialScoreCovariance f *ᵥ v := by
      change variance (g ∘ fun x : ℕ → ℝ ↦ x 0) μ = _
      rw [← variance_map hg.aemeasurable (hMP 0).aemeasurable, (hMP 0).map_eq, variance_eq_sub hProj]
      change (∫ x, g x ^ 2 ∂expMeasure 1) - (∫ x, g x ∂expMeasure 1) ^ 2 = _
      rw [integral_exponentialScoreProjection_sq hLp, integral_exponentialScoreProjection hLp hMean, zero_pow (by decide),
        sub_zero]
    have hY : HasLaw (fun x : EuclideanSpace ℝ I ↦ ⟪v, x⟫)
        (gaussianReal 0 (variance (X 0) μ).toNNReal) ν := by
      rw [hVar]
      exact hasLaw_exponentialScoreGaussian_inner hLp v
    have h := tendstoInDistribution_inv_sqrt_mul_sum_sub hY hLp₀ hI hIdent
    have hEq (n : ℕ) : (fun x : ℕ → ℝ ↦ (Real.sqrt n)⁻¹ *
        ((∑ k ∈ Finset.range n, X k x) - (n : ℝ) * ∫ y, X 0 y ∂μ)) =
        fun x ↦ ⟪G n x, v⟫ := by
      funext x
      rw [real_inner_comm, show G n x = exponentialScoreLinearFluctuation f n (unitExpPrefix n x) from rfl,
        inner_exponentialScoreLinearFluctuation, hMean₀, mul_zero, sub_zero]
      congr 1
      exact Fin.sum_univ_eq_sum_range (fun k ↦ g (x k)) n |>.symm
    have hEqu : (fun (n : ℕ) (x : ℕ → ℝ) ↦ (Real.sqrt n)⁻¹ *
        ((∑ k ∈ Finset.range n, X k x) - (n : ℝ) * ∫ y, X 0 y ∂μ)) =
        fun n x ↦ ⟪G n x, v⟫ := funext hEq
    rw [hEqu] at h
    simpa only [id_eq, real_inner_comm v] using h
  have hLaw n : observationLaw μ (hG n) = exponentialScoreLinearFluctuationLaw hf n := by
    apply ProbabilityMeasure.toMeasure_injective
    change μ.map (exponentialScoreLinearFluctuation f n ∘ unitExpPrefix n) =
      (unitExpSample n).map (exponentialScoreLinearFluctuation f n)
    rw [← Measure.map_map (continuous_exponentialScoreLinearFluctuation hf n).measurable (measurable_unitExpPrefix n),
      map_unitExpInfiniteLaw_prefix]
  have h := hCLT.tendsto
  change Tendsto (fun n ↦ observationLaw μ (hG n)) atTop (𝓝 ((exponentialScoreGaussianLaw f).map id)) at h
  have hId : (exponentialScoreGaussianLaw f).map id = exponentialScoreGaussianLaw f :=
    ProbabilityMeasure.toMeasure_injective Measure.map_id
  simpa only [hLaw, hId] using h

end NHBandPoisson
