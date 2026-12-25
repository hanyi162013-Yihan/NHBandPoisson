module

public import NHBandPoisson.MultivariateGaussianRankOneConv
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! Independent Gaussian padding compares expectations of nonnegative convex functions. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Matrix

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "E" => EuclideanSpace ℝ I
local notation "M" => Matrix I I ℝ

theorem multivariateGaussian_zero_conv_add {S T : M} (hS : S.PosSemidef) (hT : T.PosSemidef) :
    (multivariateGaussian (0:E) S) ∗ (multivariateGaussian (0:E) T) =
      multivariateGaussian (0:E) (S+T) := by
  apply Measure.ext_of_charFun
  funext x
  rw [charFun_conv,charFun_multivariateGaussian hS,charFun_multivariateGaussian hT,
    charFun_multivariateGaussian (hS.add hT),← Complex.exp_add]
  congr 1
  simp only [inner_zero_right,Complex.ofReal_zero,zero_mul,zero_sub,
    Matrix.add_mulVec,dotProduct_add,Complex.ofReal_add]
  ring

theorem integral_le_of_multivariateGaussian_covariance_add
    {S T : M} (hS : S.PosSemidef) (hT : T.PosSemidef)
    {f : E → ℝ} (hf : Continuous f) (hC : ConvexOn ℝ univ f) (hN : ∀ x, 0≤f x)
    (hInt : Integrable f (multivariateGaussian (0:E) (S+T))) :
    Integrable f (multivariateGaussian (0:E) S) ∧
      (∫ x, f x ∂multivariateGaussian (0:E) S) ≤
      ∫ x, f x ∂multivariateGaussian (0:E) (S+T) := by
  let μ := multivariateGaussian (0:E) S
  let ν := multivariateGaussian (0:E) T
  let D (p : E × E) := p.1+p.2
  let F := f ∘ D
  have hD : Continuous D := continuous_fst.add continuous_snd
  have hMap : (μ.prod ν).map D = multivariateGaussian (0:E) (S+T) :=
    multivariateGaussian_zero_conv_add hS hT
  rw [← hMap] at hInt
  have hI : Integrable F (μ.prod ν) := hInt.comp_aemeasurable hD.measurable.aemeasurable
  have hMean : ∫ y, y ∂ν = 0 := integral_id_multivariateGaussian
  have hY : Integrable (fun y : E ↦ y) ν := IsGaussian.integrable_id
  have hLe : ∀ᵐ x ∂μ, f x ≤ ∫ y, F (x,y) ∂ν := by
    filter_upwards [hI.prod_right_ae] with x hx
    let v (y : E) := x+y
    have hV : Integrable v ν := (integrable_const _).add hY
    have hVM : ∫ y, v y ∂ν = x := by
      unfold v
      rw [integral_add (integrable_const _) hY,integral_const,hMean,add_zero]
      simp
    have hAux := hC.map_integral_le hf.continuousOn isClosed_univ
      (ae_of_all ν fun y ↦ mem_univ (v y)) hV hx
    rwa [hVM] at hAux
  have hFI : Integrable (fun x ↦ ∫ y, F (x,y) ∂ν) μ := hI.integral_prod_left
  have hμI : Integrable f μ := hFI.mono' hf.aestronglyMeasurable
    (hLe.mono fun x hx ↦ by rw [Real.norm_of_nonneg (hN _)]; exact hx)
  refine ⟨hμI,(integral_mono_ae hμI hFI hLe).trans_eq ?_⟩
  rw [← integral_prod F hI,← hMap,integral_map hD.measurable.aemeasurable hf.aestronglyMeasurable]
  rfl

end NHBandPoisson
