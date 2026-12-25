module

public import NHBandPoisson.CrossoverRankOnePalmIntegral
public import NHBandPoisson.CrossoverRankOneSpatialOverlap
public import NHBandPoisson.QuadraticRingBrownianBridgeScaling
public import NHBandPoisson.PoissonSwitchBridgeEndpoint

/-! The continuum normal overlap is a two-time kernel on the
circle, dominated by an exponential of the Gaussian path norm. -/

@[expose] public noncomputable section

open AddCircle MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace NHBandPoisson

open PlanarPoissonSample

local notation "P" => C(unitInterval,ℝ)
local notation "A" => AddCircle (1:ℝ)
local instance : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩

theorem crossoverRankOneMarkTime_coe_circle (s : A) :
    ((crossoverRankOneMarkTime s:ℝ):A)=s :=
  (AddCircle.measurableEquivIoc (1:ℝ) 0).symm_apply_apply s

theorem crossoverRankOneMarkTime_coe_of_mem_Ioc {s : ℝ} (hs : s∈Ioc (0:ℝ) 1) :
    (crossoverRankOneMarkTime (s:A):ℝ)=s := by
  have hs' : s∈Ioc (0:ℝ) (0+1) := by simpa only [zero_add] using hs
  exact congrArg Subtype.val (AddCircle.equivIoc_coe_eq hs')

theorem complexPathMean_unitIntervalPathMean_eq_markTime (f : C(unitInterval,ℂ)) :
    complexPathMean unitIntervalPathMean f =
      ∫ s : A, f (crossoverRankOneMarkTime s) ∂AddCircle.haarAddCircle := by
  rw [complexPathMean_unitIntervalPathMean_eq_integral,integral_haarAddCircle,
    inv_one,one_smul,← AddCircle.integral_preimage (1:ℝ) 0]
  change (∫ s in Icc (0:ℝ) 1, f (projIcc 0 1 zero_le_one s)) =
    ∫ s in Ioc (0:ℝ) (0+1), f (crossoverRankOneMarkTime (s:A))
  rw [zero_add,integral_Icc_eq_integral_Ico,integral_Ico_eq_integral_Ioc]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with s hs
  congr 1
  apply Subtype.ext
  have hs' : s∈Icc (0:ℝ) 1 := ⟨hs.1.le,hs.2⟩
  rw [projIcc_of_mem _ hs']
  exact (crossoverRankOneMarkTime_coe_of_mem_Ioc hs).symm

theorem isGaussian_crossoverBrownianBridgePathLaw (T : ℝ) :
    IsGaussian (crossoverBrownianBridgePathLaw T : Measure P) := by
  let μ := (poissonSwitchBrownianBridgePathLaw : Measure P)
  let S (c : ℝ) : P →L[ℝ] P := c • ContinuousLinearMap.id ℝ P
  let : IsGaussian μ := isGaussian_poissonSwitchBrownianBridgePathLaw
  unfold crossoverBrownianBridgePathLaw
  rw [quadraticRingBrownianBridgePathLaw_eq_scaled_switchBridge, ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_map]
  change IsGaussian ((μ.map (S (quadraticRingBridgeScale 0))).map (S (Real.sqrt (2*T/3))))
  have : IsGaussian (μ.map (S (quadraticRingBridgeScale 0))) :=
    ((IsGaussian.hasGaussianLaw_id (μ:=μ)).map _).isGaussian_map
  exact ((IsGaussian.hasGaussianLaw_id (μ:=μ.map (S (quadraticRingBridgeScale 0)))).map _).isGaussian_map

theorem integrable_exp_norm_crossoverBrownianBridgePathLaw (T a : ℝ) :
    Integrable (fun f : P ↦ Real.exp (a*‖f‖)) (crossoverBrownianBridgePathLaw T : Measure P) := by
  let μ := (crossoverBrownianBridgePathLaw T : Measure P)
  let : IsGaussian μ := isGaussian_crossoverBrownianBridgePathLaw T
  obtain ⟨c,hc,hI⟩ := IsGaussian.exists_integrable_exp_sq μ
  let C := a^2/(4*c)
  have h (x : ℝ) : a*x≤C+c*x^2 := by
    refine le_of_mul_le_mul_left ?_ (show 0<4*c by positivity)
    have h' : (4*c)*C=a^2 := by unfold C; field_simp
    rw [mul_add,h']
    nlinarith only [sq_nonneg (2*c*x-a)]
  have hCont : Continuous (fun f : P ↦ Real.exp (a*‖f‖)) := by fun_prop
  refine (hI.const_mul (Real.exp C)).mono' hCont.aestronglyMeasurable (ae_of_all _ fun f ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _),← Real.exp_add]
  exact Real.exp_le_exp.mpr (h ‖f‖)

def crossoverRankOneOverlapTimeKernel (p : P × P) (s t : unitInterval) : ℂ :=
  (Real.exp (p.1 s-p.1 t):ℂ)*Complex.exp (-((p.2 s-p.2 t:ℝ):ℂ)*Complex.I)

theorem norm_crossoverRankOneOverlapTimeKernel_le (p : P × P) (s t : unitInterval) :
    ‖crossoverRankOneOverlapTimeKernel p s t‖≤Real.exp (2*‖p.1‖) := by
  unfold crossoverRankOneOverlapTimeKernel
  rw [norm_mul,Complex.norm_exp,Complex.norm_real,Real.norm_of_nonneg (Real.exp_nonneg _)]
  simp only [Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,
    Complex.ofReal_im,neg_zero,mul_zero,sub_zero,Real.exp_zero,mul_one]
  apply Real.exp_le_exp.mpr
  have hs : p.1 s≤‖p.1‖ := (le_abs_self _).trans
    (by simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm p.1 s)
  have ht : -p.1 t≤‖p.1‖ := (neg_le_abs _).trans
    (by simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm p.1 t)
  linarith only [hs,ht]

theorem continuous_crossoverRankOneOverlapTimeKernel :
    Continuous (fun p : (P × P) × (unitInterval × unitInterval) ↦
      crossoverRankOneOverlapTimeKernel p.1 p.2.1 p.2.2) := by
  have hEval : Continuous (fun p : P × unitInterval ↦ p.1 p.2) := continuous_eval
  let D := (P × P) × (unitInterval × unitInterval)
  have h₁ : Continuous (fun p : D ↦ p.1.1 p.2.1) :=
    hEval.comp (continuous_fst.fst.prodMk continuous_snd.fst)
  have h₂ : Continuous (fun p : D ↦ p.1.1 p.2.2) :=
    hEval.comp (continuous_fst.fst.prodMk continuous_snd.snd)
  have h₃ : Continuous (fun p : D ↦ p.1.2 p.2.1) :=
    hEval.comp (continuous_fst.snd.prodMk continuous_snd.fst)
  have h₄ : Continuous (fun p : D ↦ p.1.2 p.2.2) :=
    hEval.comp (continuous_fst.snd.prodMk continuous_snd.snd)
  unfold crossoverRankOneOverlapTimeKernel
  exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (h₁.sub h₂))).mul
    (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (h₃.sub h₄)).neg.mul_const _))

theorem crossoverSpatialOverlapReadout_eq_integral_timeKernel (p : P × P) :
    let ν := (AddCircle.haarAddCircle : Measure A)
    crossoverSpatialOverlapReadout unitIntervalPathMean p =
      ∫ s : A × A, crossoverRankOneOverlapTimeKernel p (crossoverRankOneMarkTime s.1)
        (crossoverRankOneMarkTime s.2) ∂ν.prod ν := by
  intro ν
  let f := crossoverComplexLogPath p.1 p.2
  let F (s : A) := Complex.exp (f (crossoverRankOneMarkTime s))
  let G (t : A) := Complex.exp (-f (crossoverRankOneMarkTime t))
  unfold crossoverSpatialOverlapReadout
  dsimp only
  rw [complexPathMean_unitIntervalPathMean_eq_markTime,complexPathMean_unitIntervalPathMean_eq_markTime]
  change (∫ s, F s ∂ν)*(∫ t, G t ∂ν)=_
  rw [← integral_prod_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun u ↦ by
    unfold F G f crossoverComplexLogPath crossoverRankOneOverlapTimeKernel
    simp only [ContinuousMap.sub_apply,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
      ContinuousMap.mul_apply,ContinuousMap.const_apply,Complex.ofReal_exp,← Complex.exp_add]
    congr 1
    push_cast
    ring

end NHBandPoisson
