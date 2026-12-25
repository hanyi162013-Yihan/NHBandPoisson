module

public import NHBandPoisson.CrossoverBrownianShearIntervalRescaling
public import NHBandPoisson.CrossoverCholeskyDiagonalDriver

/-! The diagonal log drivers restrict to Brownian drivers with
the rescaled time and the same drift per unit time. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)

theorem crossoverBrownianFreeDriverLaw_affine_restriction {T : ℝ} (hT : 0≤T)
    (a b : unitInterval) (hab : a≤b) :
    (crossoverBrownianFreeDriverLaw T).map (crossoverRebasedIntervalPath a (crossoverAffineTime a b hab))=
      crossoverBrownianFreeDriverLaw (T*((b:ℝ)-(a:ℝ))) := by
  let φ := crossoverAffineTime a b hab
  let L : P→L[ℝ]P := crossoverRebasedIntervalPath a φ
  let c := (b:ℝ)-(a:ℝ)
  let μ := crossoverBrownianFreeDriverLaw T
  let ν := crossoverBrownianFreeDriverLaw (T*c)
  have hc : 0≤c := sub_nonneg.mpr hab
  let : IsGaussian (μ:Measure P) := isGaussian_crossoverBrownianFreeDriverLaw T
  let : IsGaussian (ν:Measure P) := isGaussian_crossoverBrownianFreeDriverLaw (T*c)
  let : IsGaussian (μ.map L:Measure P) := by
    rw [ProbabilityMeasure.toMeasure_map]
    exact ((IsGaussian.hasGaussianLaw_id (μ:=(μ:Measure P))).map L).isGaussian_map
  apply probabilityMeasure_unitInterval_gaussian_eq_of_covariances (μ.map L) ν
  · intro s
    rw [ProbabilityMeasure.toMeasure_map,integral_map L.continuous.measurable.aemeasurable
      (continuous_eval_const s).aestronglyMeasurable]
    change (∫ f : P,f (φ s)-f a ∂(μ:Measure P))=0
    rw [integral_sub ((memLp_crossoverBrownianFreeDriver_eval T (φ s)).integrable (by norm_num))
      ((memLp_crossoverBrownianFreeDriver_eval T a).integrable (by norm_num)),
      integral_crossoverBrownianFreeDriver_eval hT,integral_crossoverBrownianFreeDriver_eval hT,sub_self]
  · exact integral_crossoverBrownianFreeDriver_eval (mul_nonneg hT hc)
  · intro s t
    rw [ProbabilityMeasure.toMeasure_map,covariance_map_fun (continuous_eval_const s).aestronglyMeasurable
      (continuous_eval_const t).aestronglyMeasurable L.continuous.measurable.aemeasurable]
    change cov[fun f : P ↦ f (φ s)-f a,fun f ↦ f (φ t)-f a;(μ:Measure P)]=_
    have hφ (r : unitInterval) : a≤φ r := by
      have h := monotone_crossoverAffineTime a b hab (show (0:unitInterval)≤r from r.2.1)
      simpa only [crossoverAffineTime_zero,φ] using h
    rw [covariance_crossoverBrownianFreeDriver_increment hT,covariance_crossoverBrownianFreeDriver_eval (mul_nonneg hT hc),
      min_eq_right (show (a:ℝ)≤(φ s:ℝ) from hφ s),min_eq_left (show (a:ℝ)≤(φ t:ℝ) from hφ t),min_self]
    change T*(min (c*(s:ℝ)+(a:ℝ)) (c*(t:ℝ)+(a:ℝ))-(a:ℝ)-(a:ℝ)+(a:ℝ))=T*c*min (s:ℝ) (t:ℝ)
    rcases le_total s t with h | h
    · rw [min_eq_left (show (s:ℝ)≤(t:ℝ) from h),min_eq_left
        (add_le_add (mul_le_mul_of_nonneg_left (show (s:ℝ)≤(t:ℝ) from h) hc) le_rfl)]
      ring
    · rw [min_eq_right (show (t:ℝ)≤(s:ℝ) from h),min_eq_right
        (add_le_add (mul_le_mul_of_nonneg_left (show (t:ℝ)≤(s:ℝ) from h) hc) le_rfl)]
      ring

theorem crossoverCholeskyDiagonalFreePathLaw_affine_restriction {T : ℝ} (hT : 0≤T)
    (v : ℝ) (a b : unitInterval) (hab : a≤b) :
    (crossoverCholeskyDiagonalFreePathLaw T v).map
      (crossoverRebasedIntervalPath a (crossoverAffineTime a b hab))=
      crossoverCholeskyDiagonalFreePathLaw (T*((b:ℝ)-(a:ℝ))) v := by
  let φ := crossoverAffineTime a b hab
  let L : P→L[ℝ]P := crossoverRebasedIntervalPath a φ
  let c := (b:ℝ)-(a:ℝ)
  let F (f : P) := (1/2:ℝ) • f+(T*v) • unitIntervalTime
  let G (f : P) := (1/2:ℝ) • f+(T*c*v) • unitIntervalTime
  have hF : Measurable F := by unfold F; fun_prop
  have hG : Measurable G := by unfold G; fun_prop
  apply ProbabilityMeasure.toMeasure_injective
  unfold crossoverCholeskyDiagonalFreePathLaw
  rw [← crossoverBrownianFreeDriverLaw_affine_restriction hT a b hab]
  simp only [ProbabilityMeasure.toMeasure_map]
  change (((crossoverBrownianFreeDriverLaw T:Measure P).map F).map L)=
    (((crossoverBrownianFreeDriverLaw T:Measure P).map L).map G)
  rw [Measure.map_map L.continuous.measurable hF,Measure.map_map hG L.continuous.measurable]
  congr 1
  funext f
  apply ContinuousMap.ext
  intro s
  change (1/2:ℝ)*f (φ s)+(T*v)*(φ s:ℝ)-((1/2:ℝ)*f a+(T*v)*(a:ℝ))=
    (1/2:ℝ)*(f (φ s)-f a)+(T*c*v)*(s:ℝ)
  change _ + (T*v)*(c*(s:ℝ)+(a:ℝ)) - _ = _
  ring

theorem indepFun_crossoverBrownianFreeDriverLaw_disjoint_paths {T : ℝ} (hT : 0≤T)
    (s u : unitInterval) (φ ψ : C(unitInterval,unitInterval))
    (hφ : ∀ t,s≤φ t ∧ φ t≤u) (hψ : ∀ t,u≤ψ t) :
    IndepFun (crossoverRebasedIntervalPath s φ) (crossoverRebasedIntervalPath u ψ)
      (crossoverBrownianFreeDriverLaw T:Measure P) := by
  let : IsGaussian (crossoverBrownianFreeDriverLaw T:Measure P) := isGaussian_crossoverBrownianFreeDriverLaw T
  apply indepFun_gaussian_unitIntervalPaths_of_covariance_eval_zero
  intro r t
  exact covariance_crossoverBrownianFreeDriver_disjoint_increments hT (hφ r).1 (hψ t) (Or.inl (hφ r).2)

end NHBandPoisson
