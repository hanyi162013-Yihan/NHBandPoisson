module

public import NHBandPoisson.GinibreRankOneHeatBridge
public import NHBandPoisson.GinibreBridgeOneStep
public import NHBandPoisson.GinibreCircleHeatMoments

/-! The Gaussian peak controls every rank-one bridge increment.
The angle readout has the moment bounds of the projected real Gaussian. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace NHBandPoisson

local notation "U" => ComplexUnitary (Fin 1)
local notation "A" => AddCircle (2*Real.pi)
local notation "μ" => complexUnitaryHaar (Fin 1)
local notation "T" => (2*Real.pi)

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

theorem ginibreRankOneHeat_peak_bounds {t : ℝ} (ht : 0 < t) (hSmall : t ≤ T^2/16) :
    Real.sqrt T / t^(1/2:ℝ) ≤ (ginibreRankOneHeat t 1).toReal ∧
      (ginibreRankOneHeat t 1).toReal ≤ (Real.exp 1*Real.sqrt T)/t^(1/2:ℝ) := by
  let v := Real.toNNReal t
  let g := ENNReal.ofReal T*gaussianPDF 0 v 0
  have hv : (v:ℝ)=t := Real.coe_toNNReal _ ht.le
  have hv₀ : 0 < v := Real.toNNReal_pos.mpr ht
  have hV : (v:ℝ) ≤ T^2/8 := by rw [hv]; linarith only [hSmall,sq_nonneg T]
  have h := ginibreRankOneHeat_at_angle_local (x:=0) (by rw [abs_zero]; positivity) v hv₀ hV
  have hOne : ginibreRankOneUnitaryAngle ((0:ℝ):A)=(1:U) := by
    rw [AddCircle.coe_zero,ginibreRankOneUnitaryAngle_zero]
  rw [hOne] at h
  have hfin : ginibreRankOneHeat t 1 ≠ ⊤ := ginibreRankOneUnitaryHeatKernel_ne_top v hv₀ _
  have hgfin : g ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hg : g.toReal=Real.sqrt T / t^(1/2:ℝ) := by
    unfold g
    rw [gaussianPDF_def,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _),gaussianPDFReal_def,hv]
    simp only [sub_zero,neg_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_div,Real.exp_zero,mul_one]
    rw [Real.sqrt_mul (by positivity : 0 ≤ T),← Real.sqrt_eq_rpow t]
    have hs : 0 < Real.sqrt T := Real.sqrt_pos.mpr (by positivity)
    have he := Real.sq_sqrt (by positivity : 0 ≤ T)
    field_simp [hs.ne', (Real.sqrt_pos.mpr ht).ne']
    nlinarith only [he]
  refine ⟨?_,?_⟩
  · rw [← hg]
    exact ENNReal.toReal_mono hfin h.1
  · have hu := ENNReal.toReal_mono (ENNReal.mul_ne_top hgfin ENNReal.ofReal_ne_top) h.2
    change (ginibreRankOneHeat t 1).toReal ≤ (g*ENNReal.ofReal (Real.exp (16*(v:ℝ)/T^2))).toReal at hu
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_nonneg _),hg,hv] at hu
    refine hu.trans ?_
    have hE : Real.exp (16*t/T^2) ≤ Real.exp 1 :=
      Real.exp_le_exp.mpr ((div_le_iff₀ (by positivity)).mpr (by linarith only [hSmall]))
    calc
      _ ≤ (Real.sqrt T/t^(1/2:ℝ))*Real.exp 1 := mul_le_mul_of_nonneg_left hE (by positivity)
      _ = _ := by ring

def ginibreRankOneHeatStep (t : ℝ) : Measure U :=
  (complexUnitaryHaar (Fin 1)).withDensity (ginibreRankOneHeat t)

theorem isProbabilityMeasure_ginibreRankOneHeatStep {t : ℝ} (ht : 0 < t) :
    IsProbabilityMeasure (ginibreRankOneHeatStep t) := by
  constructor
  rw [ginibreRankOneHeatStep,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  exact lintegral_ginibreRankOneUnitaryHeatKernel _ (Real.toNNReal_pos.mpr ht)

theorem map_ginibreRankOneHeatStep_angle {t : ℝ} (ht : 0 < t) :
    (ginibreRankOneHeatStep t).map ginibreRankOneUnitaryAngle.symm =
      ginibreCircleHeatLaw T (Real.toNNReal t) := by
  rw [ginibreCircleHeatLaw_eq_kernel_withDensity _ (Real.toNNReal_pos.mpr ht)]
  ext s hs
  let f (u : U) := s.indicator 1 (ginibreRankOneUnitaryAngle.symm u)*ginibreRankOneHeat t u
  have hsM : Measurable (s.indicator (1 : A → ℝ≥0∞)) := measurable_const.indicator hs
  have hp : Measurable (ginibreRankOneHeat t) := measurable_ginibreRankOneUnitaryHeatKernel _
  have hf : Measurable f := (hsM.comp ginibreRankOneUnitaryAngle.symm.continuous.measurable).mul hp
  have h₁ : ((ginibreRankOneHeatStep t).map ginibreRankOneUnitaryAngle.symm) s = ∫⁻ u, f u ∂μ := by
    rw [Measure.map_apply ginibreRankOneUnitaryAngle.symm.continuous.measurable hs,ginibreRankOneHeatStep,
      withDensity_apply _ (ginibreRankOneUnitaryAngle.symm.continuous.measurable hs),
      ← lintegral_indicator (ginibreRankOneUnitaryAngle.symm.continuous.measurable hs)]
    apply lintegral_congr
    intro u
    by_cases hu : ginibreRankOneUnitaryAngle.symm u ∈ s <;> simp [f,hu]
  rw [h₁,← measurePreserving_ginibreRankOneUnitaryAngle.lintegral_comp hf]
  simp only [f,ginibreRankOneHeat,ginibreRankOneUnitaryHeatKernel,ginibreRankOneUnitaryAngle.symm_apply_apply]
  rw [withDensity_apply _ hs,← lintegral_indicator hs]
  apply lintegral_congr
  intro a
  by_cases ha : a ∈ s <;> simp [ha]

theorem eLpNorm_ginibreRankOneHeatStep_angle_le {t : ℝ} (ht : 0 < t) (p : ℝ≥0∞) :
    eLpNorm ginibreRankOneUnitaryAngle.symm p (ginibreRankOneHeatStep t) ≤
      ENNReal.ofReal (Real.sqrt t)*eLpNorm (id : ℝ → ℝ) p (gaussianReal 0 1) := by
  have h := eLpNorm_id_ginibreCircleHeatLaw_le T p (Real.toNNReal t)
  rw [← map_ginibreRankOneHeatStep_angle ht,
    eLpNorm_map_measure continuous_id.aestronglyMeasurable
      ginibreRankOneUnitaryAngle.symm.continuous.measurable.aemeasurable,
    Real.coe_toNNReal _ ht.le] at h
  exact h

theorem map_ginibreRankOneHeatBridge_step_le {τ : ℝ} (hτ : 0 < τ) (n : ℕ)
    (hSmall : (((1+n:ℕ)+1:ℝ)*τ) ≤ T^2/16) (i : Fin (1+n+1)) :
    (ginibreNormalizedClosedBridge μ ginibreRankOneHeat τ (1+n)).map (Function.eval i) ≤
      ENNReal.ofReal ((Real.exp 1*Real.sqrt T/Real.sqrt T)*3^(1/2:ℝ)) • ginibreRankOneHeatStep τ := by
  have hT : 0 < Real.sqrt T := Real.sqrt_pos.mpr (by positivity)
  have h₁ : 0 < (n+1:ℝ)*τ := by positivity
  have h₂ : 0 < (((1+n:ℕ)+1:ℝ)*τ) := by positivity
  have h₃ : (n+1:ℝ)*τ ≤ (((1+n:ℕ)+1:ℝ)*τ) := by
    push_cast
    nlinarith only [hτ]
  exact map_ginibreNormalizedUnitaryBridge_step_le_of_peak 1 ginibreRankOneHeat
    (fun _ ↦ measurable_ginibreRankOneUnitaryHeatKernel _) ginibreKernelConvolutionSemigroup_rankOneHeat
    (fun _ _ ↦ ginibreRankOneUnitaryHeatKernel_inv _) (fun _ ht ↦ ginibreRankOneUnitaryHeatKernel_ne_top _
      (Real.toNNReal_pos.mpr ht)) hτ (by norm_num) hT (by positivity) n
    (ginibreRankOneHeat_peak_bounds h₁ (h₃.trans hSmall)).2 (ginibreRankOneHeat_peak_bounds h₂ hSmall).1
    (isProbabilityMeasure_ginibreRankOneHeatStep hτ) i

end NHBandPoisson
