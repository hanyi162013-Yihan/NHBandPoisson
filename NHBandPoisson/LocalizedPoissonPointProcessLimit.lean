module

public import NHBandPoisson.LocalizedSpectralConfiguration

/-! Discarding eigenvalues without the two localization marks leaves
the limiting Poisson point process unchanged. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal CompactlySupported

namespace NHBandPoisson

variable {W L : ℕ}

def localizedBandSpectralPointProcessLaw (μ : Measure (BandMatrix W L)) [IsProbabilityMeasure μ]
    (s : ℝ) (z : ℂ) {S : Set (BandMatrix W L)} (hS : MeasurableSet S) :
    ProbabilityMeasure PlanarVagueMeasure :=
  ⟨μ.map (localizedScaledBandSpectrum s z S),
    (Measure.isProbabilityMeasure_map_iff (measurable_localizedScaledBandSpectrum s z hS).aemeasurable).mpr
      inferInstance⟩

theorem bandPointProcessLaplaceContinuous (f : PlanarLaplaceTest) :
    Continuous (fun p : PlanarVagueMeasure ↦ (PlanarVagueMeasure.laplace p f : ℝ)) :=
  continuous_subtype_val.comp ((continuous_apply f).comp PlanarVagueMeasure.continuous_laplace)

def bandPointProcessLaplaceTest (f : PlanarLaplaceTest) : BoundedContinuousFunction PlanarVagueMeasure ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun p ↦ (PlanarVagueMeasure.laplace p f : ℝ)) (bandPointProcessLaplaceContinuous f) 1 (fun p ↦ by
      rw [Real.norm_of_nonneg (PlanarVagueMeasure.laplace p f).property.1]
      exact (PlanarVagueMeasure.laplace p f).property.2)

private theorem abs_integral_sub_le_measureReal_of_eq_off {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {F : Set Ω} (hF : MeasurableSet F)
    {g q : Ω → ℝ} (hg : Measurable g) (hq : Measurable q)
    (h₁ : ∀ x,g x∈Icc (0:ℝ) 1) (h₂ : ∀ x,q x∈Icc (0:ℝ) 1)
    (hEq : ∀ x∉F,g x=q x) :
    |(∫ x,g x ∂μ)-(∫ x,q x ∂μ)|≤μ.real F := by
  classical
  have hI : Integrable g μ := Integrable.of_bound hg.aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (h₁ x).1]; exact (h₁ x).2)
  have hJ : Integrable q μ := Integrable.of_bound hq.aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (h₂ x).1]; exact (h₂ x).2)
  rw [← integral_sub hI hJ,← Real.norm_eq_abs,← integral_indicator_one hF]
  apply norm_integral_le_of_norm_le ((integrable_const (1:ℝ)).indicator hF)
  apply ae_of_all
  intro x
  by_cases hx : x∈F
  · rw [indicator_of_mem hx,Real.norm_eq_abs,abs_le]
    exact ⟨by linarith only [(h₁ x).1,(h₂ x).2],by linarith only [(h₁ x).2,(h₂ x).1]⟩
  · rw [indicator_of_notMem hx,hEq x hx,sub_self,norm_zero]

theorem abs_integral_laplace_localizedBandSpectralPointProcessLaw_sub_le
    (μ : Measure (BandMatrix W L)) [IsProbabilityMeasure μ] (s : ℝ) (z : ℂ)
    {S : Set (BandMatrix W L)} (hS : MeasurableSet S)
    {B : Set ℂ} (hB : MeasurableSet B) (f : PlanarLaplaceTest) (hSupp : Function.support f.val⊆B) :
    |(∫ p,(PlanarVagueMeasure.laplace p f : ℝ) ∂localizedBandSpectralPointProcessLaw μ s z hS)-
      (∫ p,(PlanarVagueMeasure.laplace p f : ℝ) ∂scaledBandSpectralPointProcessLaw μ s z)|≤
      μ.real (eigenlineWindowFailures ((fun w : ℂ ↦ (s:ℂ)*(w-z)) ⁻¹' B) S) := by
  let X (A : BandMatrix W L) (j : Fin (Fintype.card (Site W L))) := (s:ℂ)*(orderedEigenvalues A j-z)
  have hX : Measurable X := Measurable.of_eval fun j ↦
    ((measurable_orderedEigenvalues.eval (a:=j)).sub_const z).const_mul _
  let G := localizedScaledBandSpectrum s z S
  let Q := PlanarVagueMeasure.ofFinite ∘ X
  have hG : Measurable G := measurable_localizedScaledBandSpectrum s z hS
  have hQ : Measurable Q := PlanarVagueMeasure.continuous_ofFinite.measurable.comp hX
  let Φ (p : PlanarVagueMeasure) := (PlanarVagueMeasure.laplace p f : ℝ)
  have hΦ : Measurable Φ := (bandPointProcessLaplaceContinuous f).measurable
  change |(∫ p,Φ p ∂μ.map G)-(∫ p,Φ p ∂μ.map Q)|≤_
  rw [integral_map hG.aemeasurable hΦ.aestronglyMeasurable,
    integral_map hQ.aemeasurable hΦ.aestronglyMeasurable]
  have hU : MeasurableSet ((fun w : ℂ ↦ (s:ℂ)*(w-z)) ⁻¹' B) :=
    (measurable_id.sub_const z |>.const_mul (s:ℂ)) hB
  exact abs_integral_sub_le_measureReal_of_eq_off μ (measurableSet_eigenlineWindowFailures hU hS)
    (hΦ.comp hG) (hΦ.comp hQ) (fun A ↦ (PlanarVagueMeasure.laplace (G A) f).property)
    (fun A ↦ (PlanarVagueMeasure.laplace (Q A) f).property)
    (fun _ h ↦ laplace_localizedScaledBandSpectrum_eq_of_notMem_failure s z f hSupp h)

theorem tendsto_localizedBandSpectralPointProcessLaw
    {μ : ∀ W L : ℕ,Measure (BandMatrix W L)} [∀ W L,IsProbabilityMeasure (μ W L)]
    {M : ∀ W L : ℕ,ℝ → Set (BandMatrix W L)} (hM : ∀ W L e,MeasurableSet (M W L e))
    (hF : BulkWindowEigenlineLocalization μ M)
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) (W L : ℕ → ℕ) (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n,z n∈bulk δ)
    (hPoint : Tendsto (fun n ↦ scaledBandSpectralPointProcessLaw (μ (W n) (L n))
      (Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))) (z n)) atTop (𝓝 unitPlanarPoissonLaw)) :
    Tendsto (fun n ↦ localizedBandSpectralPointProcessLaw (μ (W n) (L n))
      (Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))) (z n)
      (hM (W n) (L n) (poissonLocalizationTolerance (W n) (W n*L n)))) atTop (𝓝 unitPlanarPoissonLaw) := by
  let e n := poissonLocalizationTolerance (W n) (W n*L n)
  let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
  apply PlanarVagueMeasure.tendsto_of_laplace unitPlanarPoissonLaw_innerRegular
  intro f
  obtain ⟨R,hR,hSupp⟩ := f.val.hasCompactSupport.isBounded.subset_ball_lt 0 (0:ℂ)
  have hSub : Function.support f.val⊆closedBall (0:ℂ) R := subset_closure.trans (hSupp.trans ball_subset_closedBall)
  let θ n := poissonObservationErrorScale (W n) (W n*L n) (R+1)
  have hθ : Tendsto θ atTop (𝓝 0) := by
    unfold θ poissonObservationErrorScale
    simpa only [Real.sqrt_zero,mul_zero] using
      (hScale.sqrt.sqrt.const_mul ((1+(R+1))^2*Real.sqrt (1+(R+1))))
  obtain ⟨D,hD,hFail⟩ := eventually_poissonWindowEigenlineFailures_le_of_growing
    hF hδ hδ' W L hW hL hN hScale (fun _ ↦ R) (fun _ ↦ hR) hθ
  let P n := ∫ p,(PlanarVagueMeasure.laplace p f : ℝ) ∂localizedBandSpectralPointProcessLaw (μ (W n) (L n))
    (s n) (z n) (hM (W n) (L n) (e n))
  let Q n := ∫ p,(PlanarVagueMeasure.laplace p f : ℝ) ∂scaledBandSpectralPointProcessLaw (μ (W n) (L n)) (s n) (z n)
  have hQ : Tendsto Q atTop (𝓝 (∫ p,(PlanarVagueMeasure.laplace p f : ℝ) ∂unitPlanarPoissonLaw)) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hPoint (bandPointProcessLaplaceTest f)
  have hDiff : Tendsto (fun n ↦ P n-Q n) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro a ha
    have hErr : Tendsto (fun n ↦ D*θ n) atTop (𝓝 0) := by simpa only [mul_zero] using hθ.const_mul D
    filter_upwards [hFail,(tendsto_order.mp hErr).2 a ha] with n hn hSmall
    rw [Real.dist_eq,sub_zero]
    exact ((abs_integral_laplace_localizedBandSpectralPointProcessLaw_sub_le (μ (W n) (L n)) (s n) (z n)
      (hM (W n) (L n) (e n)) measurableSet_closedBall f hSub).trans
      (hn (z n) (hz n) _ Subset.rfl measurableSet_closedBall)).trans_lt hSmall
  have h := hDiff.add hQ
  rw [zero_add] at h
  exact h.congr' (Eventually.of_forall fun n ↦ sub_add_cancel (P n) (Q n))

def BulkLocalizedPointProcessLimit
    (μ : ∀ W L : ℕ,Measure (BandMatrix W L)) [∀ W L,IsProbabilityMeasure (μ W L)]
    {M : ∀ W L : ℕ,ℝ → Set (BandMatrix W L)} (hM : ∀ W L e,MeasurableSet (M W L e)) : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ (W L : ℕ → ℕ) (z : ℕ → ℂ),
    (∀ n,1≤W n) → (∀ n,4≤L n) → (∀ n,z n∈bulk δ) →
    Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
    Tendsto (fun n ↦ localizedBandSpectralPointProcessLaw (μ (W n) (L n))
      (Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))) (z n)
      (hM (W n) (L n) (poissonLocalizationTolerance (W n) (W n*L n)))) atTop (𝓝 unitPlanarPoissonLaw)

end NHBandPoisson
