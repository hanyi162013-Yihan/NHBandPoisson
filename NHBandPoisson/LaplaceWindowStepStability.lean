module

public import NHBandPoisson.PlanarWindowStepApproximation
public import NHBandPoisson.PartitionWindowMomentPoissonError

/-! A uniform approximation of a test on its support gives a bound
on the Laplace error in terms of the expected count of that support. -/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal BigOperators

namespace NHBandPoisson

theorem abs_integral_scaledLaplace_sub_le_of_window {W L : ℕ}
    (μ : Measure (BandMatrix W L)) [IsFiniteMeasure μ] (s : ℝ) (z : ℂ)
    {f g : ℂ→ℝ} (hf : Measurable f) (hg : Measurable g) (hf₀ : ∀ w,0≤f w) (hg₀ : ∀ w,0≤g w)
    {K : Set ℂ} (hK : MeasurableSet K) {η : ℝ}
    (hApp : ∀ w,|f w-g w|≤η*K.indicator (1:ℂ→ℝ) w) :
    |(∫ A,Real.exp (-(∑ j,f ((s:ℂ)*(orderedEigenvalues A j-z)))) ∂μ)-
      (∫ A,Real.exp (-(∑ j,g ((s:ℂ)*(orderedEigenvalues A j-z)))) ∂μ)|≤
        η*(∫ A,(scaledBandWindowCount s z K A:ℝ) ∂μ) := by
  let X (A : BandMatrix W L) := fun j ↦ (s:ℂ)*(orderedEigenvalues A j-z)
  let F (A : BandMatrix W L) := Real.exp (-(∑ j,f (X A j)))
  let G (A : BandMatrix W L) := Real.exp (-(∑ j,g (X A j)))
  let N (A : BandMatrix W L) := (scaledBandWindowCount s z K A:ℝ)
  have hX : Measurable X := measurable_unfoldedRingEigenvalues s z
  have hFI : Integrable F μ := integrable_configurationLaplace μ hX hf hf₀
  have hGI : Integrable G μ := integrable_configurationLaplace μ hX hg hg₀
  have hN : Integrable N μ := integrable_scaledBandWindowCount_real μ s z hK
  change |(∫ A,F A ∂μ)-(∫ A,G A ∂μ)|≤η*(∫ A,N A ∂μ)
  rw [← integral_sub hFI hGI,← integral_const_mul,← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (hN.const_mul η)
  apply ae_of_all
  intro A
  change ‖F A-G A‖≤η*N A
  rw [Real.norm_eq_abs]
  refine (abs_exp_neg_sub_exp_neg_le (Finset.sum_nonneg fun j _ ↦ hf₀ _)
    (Finset.sum_nonneg fun j _ ↦ hg₀ _)).trans ?_
  change |(∑ j,f (X A j))-(∑ j,g (X A j))|≤η*N A
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦ hApp (X A j)).trans_eq ?_)
  rw [← Finset.mul_sum]
  congr 1
  exact (scaledBandWindowCount_cast_eq_sum s z K A).symm

theorem abs_unitPlanarPoissonLaplace_sub_le_of_window
    {f g : ℂ→ℝ} (hf : Measurable f) (hg : Measurable g) (hf₀ : ∀ w,0≤f w) (hg₀ : ∀ w,0≤g w)
    {K : Set ℂ} (hK : MeasurableSet K) (hFin : (volume : Measure ℂ) K≠∞)
    (hOut : ∀ w∉K,f w=0) {η : ℝ}
    (hApp : ∀ w,|f w-g w|≤η*K.indicator (1:ℂ→ℝ) w) :
    |unitPlanarPoissonLaplace f-unitPlanarPoissonLaplace g|≤η*volume.real K := by
  let F (w : ℂ) := 1-Real.exp (-f w)
  let G (w : ℂ) := 1-Real.exp (-g w)
  have hBounds (w : ℂ) (a : ℝ) (ha : 0≤a) :
      0≤1-Real.exp (-a) ∧ 1-Real.exp (-a)≤1 :=
    ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)),sub_le_self _ (Real.exp_nonneg _)⟩
  have hGOut (w : ℂ) (hw : w∉K) : g w=0 := by
    have h := hApp w
    rw [Set.indicator_of_notMem hw,hOut w hw,mul_zero,zero_sub,abs_neg,abs_nonpos_iff] at h
    exact h
  have hC : Integrable (K.indicator (1:ℂ→ℝ)) (volume : Measure ℂ) :=
    (integrable_indicator_iff hK).mpr (integrableOn_const hFin)
  have hI (v : ℂ→ℝ) (hv : Measurable v) (hv₀ : ∀ w,0≤v w) (hVOut : ∀ w∉K,v w=0) :
      Integrable (fun w ↦ 1-Real.exp (-v w)) (volume : Measure ℂ) := by
    have hM : Measurable (fun w ↦ 1-Real.exp (-v w)) :=
      measurable_const.sub (Real.continuous_exp.measurable.comp hv.neg)
    apply hC.mono' hM.aestronglyMeasurable
    apply ae_of_all
    intro w
    change ‖1-Real.exp (-v w)‖≤K.indicator (1:ℂ→ℝ) w
    rw [Real.norm_of_nonneg (hBounds w _ (hv₀ w)).1]
    by_cases hw : w∈K
    · rw [Set.indicator_of_mem hw,Pi.one_apply]
      exact (hBounds w _ (hv₀ w)).2
    · rw [Set.indicator_of_notMem hw,hVOut w hw,neg_zero,Real.exp_zero,sub_self]
  have hFI : Integrable F (volume : Measure ℂ) := hI f hf hf₀ hOut
  have hGI : Integrable G (volume : Measure ℂ) := hI g hg hg₀ hGOut
  change |Real.exp (-(∫ w,F w))-Real.exp (-(∫ w,G w))|≤η*volume.real K
  refine (abs_exp_neg_sub_exp_neg_le (integral_nonneg fun w ↦ (hBounds w _ (hf₀ w)).1)
    (integral_nonneg fun w ↦ (hBounds w _ (hg₀ w)).1)).trans ?_
  rw [← integral_sub hFI hGI,← Real.norm_eq_abs,← integral_indicator_one hK,← integral_const_mul]
  apply norm_integral_le_of_norm_le (hC.const_mul η)
  apply ae_of_all
  intro w
  change ‖F w-G w‖≤η*K.indicator (1:ℂ→ℝ) w
  rw [Real.norm_eq_abs]
  have he : F w-G w=Real.exp (-g w)-Real.exp (-f w) := by unfold F G; ring
  rw [he,abs_sub_comm]
  exact (abs_exp_neg_sub_exp_neg_le (hf₀ w) (hg₀ w)).trans (hApp w)

theorem integral_scaledLaplace_windowStep_eq_countLaw {W L : ℕ}
    (μ : Measure (BandMatrix W L)) (s : ℝ) (z : ℂ) {I : Type*} [Fintype I]
    {B : I→Set ℂ} (hB : ∀ i,MeasurableSet (B i)) (t : I→ℝ) :
    (∫ A,Real.exp (-(∑ j,planarWindowStep B t ((s:ℂ)*(orderedEigenvalues A j-z)))) ∂μ)=
      ∫ k : I→ℕ,Real.exp (-(∑ i,t i*(k i:ℝ))) ∂scaledBandWindowCountVectorLaw μ s z B := by
  unfold scaledBandWindowCountVectorLaw
  rw [integral_map (measurable_scaledBandWindowCountVector s z hB).aemeasurable
    (Measurable.of_discrete : Measurable (fun k : I→ℕ ↦ Real.exp (-(∑ i,t i*(k i:ℝ))))).aestronglyMeasurable]
  apply integral_congr_ae
  apply ae_of_all
  intro A
  change Real.exp (-(∑ j,planarWindowStep B t ((s:ℂ)*(orderedEigenvalues A j-z))))=
    Real.exp (-(∑ i,t i*(scaledBandWindowCount s z (B i) A:ℝ)))
  apply congrArg (fun a : ℝ ↦ Real.exp (-a))
  simp_rw [planarWindowStep,scaledBandWindowCount_cast_eq_sum,Finset.mul_sum]
  rw [Finset.sum_comm]

end NHBandPoisson
