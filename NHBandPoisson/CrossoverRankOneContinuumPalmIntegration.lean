module

public import NHBandPoisson.CrossoverRankOneRegularWindingIntegral
public import NHBandPoisson.CrossoverContinuumOverlapKernel
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Fubini and absolute winding summability identify the signed
continuum overlap with the normalized rank-one Palm profile law. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "A" => AddCircle (1:ℝ)
local instance : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩

def crossoverRankOneWindingTimeKernel (T : ℝ) (m : ℤ) (g : P → ℂ) (s : A×A) (p : P×P) : ℂ :=
  ((crossoverGaussianWindingWeight T m:ℂ)*(-1:ℂ)^m)*
    (crossoverRankOneOverlapTimeKernel (p.1,p.2+crossoverWindingPath m)
      (crossoverRankOneMarkTime s.1) (crossoverRankOneMarkTime s.2)*g p.1)

theorem measurable_crossoverRankOneWindingTimeKernel (T : ℝ) (m : ℤ) {g : P → ℂ} (hg : Measurable g) :
    Measurable (Function.uncurry (crossoverRankOneWindingTimeKernel T m g)) := by
  let D := (A×A)×(P×P)
  have hT : Measurable (fun x : D ↦ (crossoverRankOneMarkTime x.1.1,crossoverRankOneMarkTime x.1.2)) :=
    (measurable_crossoverRankOneMarkTime.comp measurable_fst.fst).prodMk
      (measurable_crossoverRankOneMarkTime.comp measurable_fst.snd)
  have hP : Measurable (fun x : D ↦ (x.2.1,x.2.2+crossoverWindingPath m)) :=
    measurable_snd.fst.prodMk (measurable_snd.snd.add_const _)
  exact ((continuous_crossoverRankOneOverlapTimeKernel.measurable.comp (hP.prodMk hT)).mul
    (hg.comp measurable_snd.fst)).const_mul _

theorem norm_crossoverRankOneWindingTimeKernel_le (T : ℝ) (m : ℤ) {g : P → ℂ} {M : ℝ}
    (hM : 0≤M) (hg : ∀ p, ‖g p‖≤M) (s : A×A) (p : P×P) :
    ‖crossoverRankOneWindingTimeKernel T m g s p‖≤
      crossoverGaussianWindingWeight T m*(M*Real.exp (2*‖p.1‖)) := by
  unfold crossoverRankOneWindingTimeKernel
  simp only [norm_mul,norm_zpow,norm_neg,norm_one,one_zpow,mul_one,Complex.norm_real,
    Real.norm_of_nonneg (show 0≤crossoverGaussianWindingWeight T m from Real.exp_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (show 0≤crossoverGaussianWindingWeight T m from Real.exp_nonneg _)
  rw [mul_comm ‖crossoverRankOneOverlapTimeKernel _ _ _‖ ‖g p.1‖]
  exact mul_le_mul (hg _) (norm_crossoverRankOneOverlapTimeKernel_le _ _ _) (norm_nonneg _) hM

theorem crossoverRankOneWindingTimeKernel_eq (T : ℝ≥0) (m : ℤ) (g : P → ℂ)
    (t : A×A) (p : P×P) :
    let s₁ := crossoverRankOneMarkTime t.1
    let s₂ := crossoverRankOneMarkTime t.2
    crossoverRankOneWindingTimeKernel T m g t p =
      (-1:ℂ)^m*Complex.exp (-2*(Real.pi:ℂ)^2*(m:ℂ)^2/(T:ℂ)+
        2*(Real.pi:ℂ)*Complex.I*(m:ℂ)*(((s₂:ℝ)-(s₁:ℝ):ℝ):ℂ))*
      (((Real.exp (p.1 s₁-p.1 s₂):ℂ)*g p.1)*
        Complex.exp (-((p.2 s₁-p.2 s₂:ℝ):ℂ)*Complex.I)) := by
  intro s₁ s₂
  let Y := fun u : unitInterval ↦ crossoverWindingPath m u
  have hY (u : unitInterval) : Y u=2*Real.pi*(m:ℝ)*(u:ℝ) := rfl
  unfold crossoverRankOneWindingTimeKernel crossoverRankOneOverlapTimeKernel
  change ((crossoverGaussianWindingWeight T m:ℂ)*(-1:ℂ)^m)*
    (((Real.exp (p.1 s₁-p.1 s₂):ℂ)*Complex.exp
      (-(((p.2 s₁+Y s₁)-(p.2 s₂+Y s₂):ℝ):ℂ)*Complex.I))*g p.1)=_
  have hAngle : -(((p.2 s₁+Y s₁)-(p.2 s₂+Y s₂):ℝ):ℂ)*Complex.I =
      -((p.2 s₁-p.2 s₂:ℝ):ℂ)*Complex.I+
        2*(Real.pi:ℂ)*Complex.I*(m:ℂ)*(((s₂:ℝ)-(s₁:ℝ):ℝ):ℂ) := by
    rw [hY,hY]
    push_cast
    ring
  have hWeight : (crossoverGaussianWindingWeight T m:ℂ)=
      Complex.exp (-2*(Real.pi:ℂ)^2*(m:ℂ)^2/(T:ℂ)) := by
    unfold crossoverGaussianWindingWeight
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [hAngle,hWeight,Complex.exp_add,Complex.exp_add]
  ring

set_option maxHeartbeats 3500000 in
theorem crossoverRankOneContinuumWindingIntegral_eq_palmProfileLaw
    (T : ℝ≥0) (hT : 0<T) (g : P → ℂ) (hg : Continuous g) {M : ℝ} (hM : 0≤M)
    (hgM : ∀ f, ‖g f‖≤M) :
    crossoverRankOneContinuumWindingIntegral T
      (fun p ↦ g (unitIntervalNormalizedExponentialPath 1 p.1)) =
        ∫ f, g f ∂crossoverRankOnePalmProfileLaw T := by
  let B := crossoverBrownianBridgePathLaw T
  let μ := (B : Measure P)
  let ν := (AddCircle.haarAddCircle : Measure A)
  let timeLaw := ν.prod ν
  let ĝ (f : P) := g (unitIntervalNormalizedExponentialPath 1 f)
  let K (m : ℤ) := crossoverRankOneWindingTimeKernel T m ĝ
  let H (m : ℤ) (s : A×A) := ∫ p, K m s p ∂μ.prod μ
  let b := M*(∫ f : P, Real.exp (2*‖f‖) ∂μ)
  have hĝ : Continuous ĝ := hg.comp (continuous_unitIntervalNormalizedExponentialPath 1)
  have hĝM (f : P) : ‖ĝ f‖≤M := hgM _
  have hi := integrable_exp_norm_crossoverBrownianBridgePathLaw (T:ℝ) 2
  have hDom (m : ℤ) :
      Integrable (fun p : P × P ↦ crossoverGaussianWindingWeight T m*(M*Real.exp (2*‖p.1‖))) (μ.prod μ) :=
    (hi.const_mul M |>.const_mul _).comp_fst μ
  have hKMeas (m : ℤ) : Measurable (Function.uncurry (K m)) :=
    measurable_crossoverRankOneWindingTimeKernel _ _ hĝ.measurable
  have hKi (m : ℤ) : Integrable (Function.uncurry (K m)) (timeLaw.prod (μ.prod μ)) :=
    ((hDom m).comp_snd timeLaw).mono' (hKMeas m).aestronglyMeasurable
      (ae_of_all _ fun u ↦ norm_crossoverRankOneWindingTimeKernel_le _ _ hM hĝM u.1 u.2)
  have hHi (m : ℤ) : Integrable (H m) timeLaw := (hKi m).integral_prod_left
  have hHDom (m : ℤ) (s : A×A) : ‖H m s‖≤b*crossoverGaussianWindingWeight T m := by
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (hDom m)
      (ae_of_all _ fun p ↦ norm_crossoverRankOneWindingTimeKernel_le _ _ hM hĝM s p)).trans_eq ?_
    rw [integral_fun_fst (μ:=μ) (ν:=μ) (fun p : P ↦
      crossoverGaussianWindingWeight T m*(M*Real.exp (2*‖p‖))),probReal_univ,one_smul,
      integral_const_mul,integral_const_mul]
    exact mul_comm _ _
  have hSumm : Summable (fun m : ℤ ↦ ∫ s, ‖H m s‖ ∂timeLaw) := by
    apply ((summable_crossoverGaussianWindingWeight (show (0:ℝ)<T from hT)).mul_left b).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
    intro m
    exact (integral_mono (hHi m).norm (integrable_const _) (hHDom m)).trans_eq
      (by rw [integral_const,probReal_univ,one_smul])
  have hWind (m : ℤ) :
      (crossoverGaussianWindingWeight T m:ℂ)*(-1:ℂ)^m*
        (∫ p : P×P, crossoverSpatialOverlapReadout unitIntervalPathMean p*ĝ p.1
          ∂(B.prod (B.map (fun f : P ↦ f+crossoverWindingPath m))).toMeasure) =
        ∫ s, H m s ∂timeLaw := by
    let S (p : P×P) := (p.1,p.2+crossoverWindingPath m)
    let F (p : P×P) := crossoverSpatialOverlapReadout unitIntervalPathMean p*ĝ p.1
    let w := (crossoverGaussianWindingWeight T m:ℂ)*(-1:ℂ)^m
    have hS₂ : Measurable (fun f : P ↦ f+crossoverWindingPath m) :=
      (continuous_id.add_const _).measurable
    have hS : Measurable S := measurable_fst.prodMk (hS₂.comp measurable_snd)
    have hF : Measurable F := ((continuous_crossoverSpatialOverlapReadout _).mul (hĝ.comp continuous_fst)).measurable
    have hMap : (B.prod (B.map (fun f : P ↦ f+crossoverWindingPath m))).toMeasure=(μ.prod μ).map S := by
      rw [ProbabilityMeasure.toMeasure_prod,ProbabilityMeasure.toMeasure_map]
      change μ.prod (μ.map (fun f : P ↦ f+crossoverWindingPath m))=(μ.prod μ).map S
      rw [← Measure.map_id (μ:=μ),Measure.map_prod_map _ _ measurable_id hS₂]
      simp only [Measure.map_id,S]
      rfl
    have hInner (p : P×P) : w*F (S p)=∫ s, K m s p ∂timeLaw := by
      unfold F
      rw [crossoverSpatialOverlapReadout_eq_integral_timeKernel]
      rw [← integral_mul_const,← integral_const_mul]
      rfl
    change w*(∫ p, F p ∂(B.prod (B.map (fun f : P ↦ f+crossoverWindingPath m))).toMeasure)=_
    rw [hMap]
    have he : (∫ p, F p ∂(μ.prod μ).map S)=(∫ p, F (S p) ∂μ.prod μ) :=
      integral_map hS.aemeasurable hF.aestronglyMeasurable
    rw [he,← integral_const_mul]
    calc
      _ = ∫ p, ∫ s, K m s p ∂timeLaw ∂μ.prod μ := integral_congr_ae (ae_of_all _ hInner)
      _ = _ := (integral_integral_swap (hKi m)).symm
  have hTsum : crossoverRankOneContinuumWindingIntegral T
      (fun p : P × P ↦ ĝ p.1) = ∑' m : ℤ, (∫ s, H m s ∂timeLaw) := by
    unfold crossoverRankOneContinuumWindingIntegral
    apply tsum_congr
    exact hWind
  rw [hTsum,integral_tsum_of_summable_integral_norm hHi hSumm]
  let F (p : P×(A×A)) := ĝ (p.1+crossoverBridgeDrift T
    (crossoverRankOneMarkTime p.2.1) (crossoverRankOneMarkTime p.2.2))
  let d (s : A×A) := crossoverRankOneMarkDensity T s.1 s.2
  have hPoint (s : A×A) : (∑' m : ℤ, H m s)=((d s).toReal:ℂ)*(∫ f : P, F (f,s) ∂μ) := by
    unfold H
    simp_rw [K,crossoverRankOneWindingTimeKernel_eq T,integral_const_mul]
    have h := crossoverRankOnePalm_twoTime_integrand T hT (crossoverRankOneMarkTime s.1)
      (crossoverRankOneMarkTime s.2) ĝ hĝ.measurable
    simpa only [crossoverRankOneMarkTime_coe_circle,F,d,μ,B] using h
  simp_rw [hPoint]
  have hD : Measurable d :=
    (measurable_ginibreCircleHeatKernel T⁻¹).comp ((measurable_snd.sub measurable_fst).add_const _)
  have hDFin : ∀ᵐ s ∂timeLaw, d s<∞ := ae_of_all _ fun _ ↦
    lt_top_iff_ne_top.mpr (ginibreCircleHeatKernel_ne_top _ (inv_pos.mpr hT) _)
  let κ := crossoverRankOneMarkLaw T
  let : IsProbabilityMeasure κ := isProbabilityMeasure_crossoverRankOneMarkLaw hT
  have hF : Measurable F := hg.measurable.comp (measurable_crossoverRankOnePalmProfile T)
  have hFI : Integrable F (μ.prod κ) := (integrable_const M).mono' hF.aestronglyMeasurable
    (ae_of_all _ fun x ↦ hĝM _)
  calc
    _ = ∫ s, ∫ f : P, F (f,s) ∂μ ∂κ := by
      unfold κ crossoverRankOneMarkLaw
      rw [integral_withDensity_eq_integral_toReal_smul hD hDFin]
      simp only [Complex.real_smul,d]
    _ = ∫ p, F p ∂μ.prod κ := (integral_prod_symm _ hFI).symm
    _ = _ := by
      unfold crossoverRankOnePalmProfileLaw
      exact (integral_map (measurable_crossoverRankOnePalmProfile T).aemeasurable hg.aestronglyMeasurable).symm

end NHBandPoisson
