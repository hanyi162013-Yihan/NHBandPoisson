module

public import NHBandPoisson.MarkedPoissonAnnulusRestriction

/-! For area-disjoint spectral windows, the marked Poisson transform
on each annulus factors into the two restricted transforms. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace NHBandPoisson.MarkedPoissonAnnulus

open PlanarPoissonWindow (support region area_ne_top)
open FiniteBorelObservation

def windowIntensity (f : Test OrientedBarycenterPoint) (w : ℂ) : ℝ :=
  ∫ t,physicalBarycenterPoissonKernel (barycenterLaplaceSection f false) (barycenterLaplaceSection f true)
    (w,t) ∂uniformBlockLocationLaw

theorem measurable_windowIntensity (f : Test OrientedBarycenterPoint) : Measurable (windowIntensity f) :=
  (continuous_physicalBarycenterPoissonKernel _ _).stronglyMeasurable.integral_prod_right'.measurable

theorem windowIntensity_mem_unitInterval (f : Test OrientedBarycenterPoint) (w : ℂ) :
    windowIntensity f w∈Icc (0:ℝ) 1 := by
  let K := physicalBarycenterPoissonKernel (barycenterLaplaceSection f false) (barycenterLaplaceSection f true)
  have hK (t : ℝ) : K (w,t)∈Icc (0:ℝ) 1 :=
    physicalBarycenterPoissonKernel_mem_unitInterval (barycenterLaplaceSection_nonneg f false)
      (barycenterLaplaceSection_nonneg f true) (w,t)
  have hCont : Continuous (fun t ↦ K (w,t)) :=
    (continuous_physicalBarycenterPoissonKernel _ _).comp (continuous_const.prodMk continuous_id)
  have hI : Integrable (fun t ↦ K (w,t)) uniformBlockLocationLaw := by
    apply Integrable.of_bound hCont.aestronglyMeasurable 1
    exact ae_of_all _ fun t ↦ by rw [Real.norm_of_nonneg (hK t).1]; exact (hK t).2
  refine ⟨integral_nonneg (fun t ↦ (hK t).1),?_⟩
  exact (integral_mono hI (integrable_const _) (fun t ↦ (hK t).2)).trans_eq (by simp [measureReal_def])

theorem integrable_windowIntensity (μ : Measure ℂ) [IsFiniteMeasure μ]
    (f : Test OrientedBarycenterPoint) : Integrable (windowIntensity f) μ := by
  apply Integrable.of_bound (measurable_windowIntensity f).aestronglyMeasurable 1
  exact ae_of_all _ fun w ↦ by
    rw [Real.norm_of_nonneg (windowIntensity_mem_unitInterval f w).1]
    exact (windowIntensity_mem_unitInterval f w).2

theorem integral_windowObservation_laplace_mul_of_areaDisjoint (m : ℕ) {B D : Set ℂ}
    (hB : MeasurableSet B) (hD : MeasurableSet D) (hDis : volume (B∩D)=0)
    (f g : Test OrientedBarycenterPoint) :
    (∫ p,(laplace (windowObservation B p) f:ℝ)*(laplace (windowObservation D p) g:ℝ) ∂law m)=
      (∫ p,(laplace (windowObservation B p) f:ℝ) ∂law m)*
        (∫ p,(laplace (windowObservation D p) g:ℝ) ∂law m) := by
  let F (p : ℂ×ℝ) := windowEnergy B f p+windowEnergy D g p
  have hF : Measurable F := (measurable_windowEnergy hB f).add (measurable_windowEnergy hD g)
  have hF₀ (p : ℂ×ℝ) : 0≤F p := add_nonneg (windowEnergy_nonneg B f p) (windowEnergy_nonneg D g p)
  have hProd (p : State m) :
      (laplace (windowObservation B p) f:ℝ)*(laplace (windowObservation D p) g:ℝ)=
        poissonIIDLaplace (fun q : support m×ℝ ↦ F (q.1.val,q.2)) p := by
    rw [laplace_windowObservation,laplace_windowObservation]
    unfold F poissonIIDLaplace
    rw [Finset.sum_add_distrib,neg_add,Real.exp_add]
  simp_rw [hProd]
  rw [integral_measurableEnergy_laplace m hF hF₀,integral_windowObservation_laplace m hB f,
    integral_windowObservation_laplace m hD g,← Real.exp_add,← neg_add]
  congr 1
  rw [neg_inj]
  let μ := (volume : Measure ℂ).restrict (region m)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (area_ne_top m)
  have hSplit : (fun w ↦ ∫ t,1-Real.exp (-F (w,t)) ∂uniformBlockLocationLaw)=ᵐ[μ]
      fun w ↦ B.indicator (windowIntensity f) w+D.indicator (windowIntensity g) w := by
    filter_upwards [ae_restrict_of_ae ((measure_eq_zero_iff_ae_notMem).mp hDis) (s:=region m)] with w hw
    by_cases hBw : w∈B
    · have hDw : w∉D := fun h ↦ hw ⟨hBw,h⟩
      have hEnergy (t : ℝ) : F (w,t)=windowEnergy B f (w,t) := by
        have hZero : windowEnergy D g (w,t)=0 := indicator_of_notMem hDw _
        unfold F
        rw [hZero,add_zero]
      simp_rw [hEnergy,one_sub_exp_neg_windowEnergy,indicator_of_mem hBw,indicator_of_notMem hDw,add_zero]
      rfl
    · by_cases hDw : w∈D
      · have hEnergy (t : ℝ) : F (w,t)=windowEnergy D g (w,t) := by
          unfold F
          have hZero : windowEnergy B f (w,t)=0 := indicator_of_notMem hBw _
          rw [hZero,zero_add]
        simp_rw [hEnergy,one_sub_exp_neg_windowEnergy,indicator_of_notMem hBw,indicator_of_mem hDw,zero_add]
        rfl
      · have hEnergy (t : ℝ) : F (w,t)=0 := by
          unfold F
          have hZeroB : windowEnergy B f (w,t)=0 := indicator_of_notMem hBw _
          have hZeroD : windowEnergy D g (w,t)=0 := indicator_of_notMem hDw _
          rw [hZeroB,hZeroD,add_zero]
        simp_rw [hEnergy,neg_zero,Real.exp_zero,sub_self,integral_zero,indicator_of_notMem hBw,
          indicator_of_notMem hDw,add_zero]
  change (∫ w,∫ t,1-Real.exp (-F (w,t)) ∂uniformBlockLocationLaw ∂μ)=_
  rw [integral_congr_ae hSplit,integral_add ((integrable_windowIntensity μ f).indicator hB)
    ((integrable_windowIntensity μ g).indicator hD),integral_indicator hB,integral_indicator hD]
  unfold μ
  rw [Measure.restrict_restrict hB,Measure.restrict_restrict hD,inter_comm B,inter_comm D]
  rfl

end NHBandPoisson.MarkedPoissonAnnulus
