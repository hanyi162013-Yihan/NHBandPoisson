module

public import NHBandPoisson.CrossoverRankOneContinuumPalmIntegration

/-! The Fourier winding calculation preserves the two spatial marks
when the path test depends on them. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped NNReal ENNReal ProbabilityTheory

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "A" => AddCircle (1:ℝ)
local notation "H" => (AddCircle.haarAddCircle : Measure A)
local instance : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩

def crossoverRankOneMarkedContinuumWindingIntegral (T : ℝ≥0) (g : P×(A×A)→ℂ) : ℂ :=
  let μ : Measure P := crossoverBrownianBridgePathLaw T
  ∑' m : ℤ, ∫ s : A×A,∫ p : P×P,
    crossoverRankOneWindingTimeKernel T m
      (fun f ↦ g (unitIntervalNormalizedExponentialPath 1 f,s)) s p ∂μ.prod μ
    ∂(H).prod H

set_option maxHeartbeats 2900000 in
theorem crossoverRankOneMarkedContinuumWindingIntegral_eq
    (T : ℝ≥0) (hT : 0<T) (g : P×(A×A)→ℂ) (hg : Measurable g) {M : ℝ} (hM : 0≤M)
    (hgM : ∀ p, ‖g p‖≤M) :
    crossoverRankOneMarkedContinuumWindingIntegral T g =
      ∫ p : P×(A×A), g (crossoverRankOnePalmProfile T p,p.2)
      ∂((crossoverBrownianBridgePathLaw T : Measure P).prod (crossoverRankOneMarkLaw T)) := by
  let μ : Measure P := crossoverBrownianBridgePathLaw T
  let ν := (H).prod H
  let κ := crossoverRankOneMarkLaw T
  let : IsProbabilityMeasure κ := isProbabilityMeasure_crossoverRankOneMarkLaw hT
  let G (s : A×A) (f : P) := g (unitIntervalNormalizedExponentialPath 1 f,s)
  let K (m : ℤ) (s : A×A) (p : P×P) := crossoverRankOneWindingTimeKernel T m (G s) s p
  let L (m : ℤ) (s : A×A) := ∫ p : P×P,K m s p ∂μ.prod μ
  let F (p : P×(A×A)) := g (crossoverRankOnePalmProfile T p,p.2)
  let d (s : A×A) := crossoverRankOneMarkDensity T s.1 s.2
  let B := M*(∫ f : P, Real.exp (2*‖f‖) ∂μ)
  have hG (s : A×A) : Measurable (G s) :=
    hg.comp ((continuous_unitIntervalNormalizedExponentialPath 1).measurable.prodMk measurable_const)
  have hK (m : ℤ) : Measurable (Function.uncurry (K m)) := by
    have h₁ := measurable_crossoverRankOneWindingTimeKernel T m
      (g:=fun _ : P ↦ 1) measurable_const
    have h₂ : Measurable (fun p : (A×A)×(P×P) ↦ G p.1 p.2.1) :=
      hg.comp (((continuous_unitIntervalNormalizedExponentialPath 1).measurable.comp
        measurable_snd.fst).prodMk measurable_fst)
    convert h₁.mul h₂ using 1
    funext p
    simp only [K,Function.uncurry,Pi.mul_apply,crossoverRankOneWindingTimeKernel,mul_one,mul_assoc]
  have hD (m : ℤ) : Integrable (fun p : P×P ↦
      crossoverGaussianWindingWeight T m*(M*Real.exp (2*‖p.1‖))) (μ.prod μ) :=
    (((integrable_exp_norm_crossoverBrownianBridgePathLaw (T:ℝ) 2).const_mul M).const_mul _).comp_fst μ
  have hKI (m : ℤ) : Integrable (Function.uncurry (K m)) (ν.prod (μ.prod μ)) :=
    ((hD m).comp_snd ν).mono' (hK m).aestronglyMeasurable
      (ae_of_all _ fun ⟨s,p⟩ ↦ norm_crossoverRankOneWindingTimeKernel_le _ _ hM
        (fun f ↦ hgM (unitIntervalNormalizedExponentialPath 1 f,s)) s p)
  have hLI (m : ℤ) : Integrable (L m) ν := (hKI m).integral_prod_left
  have hBd (m : ℤ) (s : A×A) : ‖L m s‖≤ B*crossoverGaussianWindingWeight T m := by
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (hD m)
      (ae_of_all _ fun p ↦ norm_crossoverRankOneWindingTimeKernel_le _ _ hM
        (fun f ↦ hgM (unitIntervalNormalizedExponentialPath 1 f,s)) s p)).trans_eq ?_
    rw [integral_fun_fst (μ:=μ) (ν:=μ) (fun p : P ↦
      crossoverGaussianWindingWeight T m*(M*Real.exp (2*‖p‖))),probReal_univ,one_smul,
      integral_const_mul,integral_const_mul]
    exact mul_comm _ _
  have hSumm : Summable (fun m : ℤ ↦ ∫ s, ‖L m s‖ ∂ν) := by
    apply ((summable_crossoverGaussianWindingWeight (show (0:ℝ)<T from hT)).mul_left B).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
    intro m
    exact (integral_mono (hLI m).norm (integrable_const _) (hBd m)).trans_eq
      (by rw [integral_const,probReal_univ,one_smul])
  change (∑' m : ℤ,∫ s,L m s ∂ν) = ∫ p,F p ∂μ.prod κ
  rw [integral_tsum_of_summable_integral_norm hLI hSumm]
  have hPoint (s : A×A) : (∑' m : ℤ,L m s)=((d s).toReal:ℂ)*(∫ f : P,F (f,s) ∂μ) := by
    unfold L
    simp_rw [K,crossoverRankOneWindingTimeKernel_eq T,integral_const_mul]
    have h := crossoverRankOnePalm_twoTime_integrand T hT (crossoverRankOneMarkTime s.1)
      (crossoverRankOneMarkTime s.2) (G s) (hG s)
    simpa only [crossoverRankOneMarkTime_coe_circle,F,G,d,μ,crossoverRankOnePalmProfile] using h
  simp_rw [hPoint]
  have hd : Measurable d := (measurable_ginibreCircleHeatKernel T⁻¹).comp
    ((measurable_snd.sub measurable_fst).add_const _)
  have hd' : ∀ᵐ s ∂ν,d s<∞ := ae_of_all _ fun _ ↦
    lt_top_iff_ne_top.mpr (ginibreCircleHeatKernel_ne_top _ (inv_pos.mpr hT) _)
  have hF : Measurable F := hg.comp ((measurable_crossoverRankOnePalmProfile T).prodMk measurable_snd)
  have hFI : Integrable F (μ.prod κ) := (integrable_const M).mono' hF.aestronglyMeasurable
    (ae_of_all _ fun x ↦ hgM (crossoverRankOnePalmProfile T x,x.2))
  calc
    _ = ∫ s,∫ f : P,F (f,s) ∂μ ∂κ := by
      unfold κ crossoverRankOneMarkLaw
      rw [integral_withDensity_eq_integral_toReal_smul hd hd']
      simp only [Complex.real_smul,d]
    _ = _ := (integral_prod_symm _ hFI).symm

end NHBandPoisson
