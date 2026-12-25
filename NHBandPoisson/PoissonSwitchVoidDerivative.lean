module

public import NHBandPoisson.PoissonBackwardGapNoAtoms
public import NHBandPoisson.ConditionedObservationLaw
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The absence of deterministic gap atoms makes the void profile
continuously differentiable at every positive length. -/

@[expose] public noncomputable section

open Function Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

theorem continuous_measureReal_Ioi_ofReal (μ : Measure ℝ≥0∞) [IsFiniteMeasure μ] [NullSingletonClass μ] :
    Continuous (fun s : ℝ ↦ μ.real (Ioi (ENNReal.ofReal s))) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  apply Filter.tendsto_iff_seq_tendsto.mpr
  intro r hr
  let A n := Ioi (ENNReal.ofReal (r n))
  let B := Ioi (ENNReal.ofReal s)
  have hOf : Tendsto (fun n ↦ ENNReal.ofReal (r n)) atTop (𝓝 (ENNReal.ofReal s)) :=
    ENNReal.tendsto_ofReal hr
  have hNe : ∀ᵐ g ∂μ, g ≠ ENNReal.ofReal s := by
    rw [ae_iff,show {g : ℝ≥0∞ | ¬g ≠ ENNReal.ofReal s} = {ENNReal.ofReal s} by ext g; simp,
      measure_singleton]
  have hAE : ∀ᵐ g ∂μ, ∀ᶠ n in atTop, g ∈ A n ↔ g ∈ B := by
    filter_upwards [hNe] with g hg
    rcases lt_or_gt_of_ne hg with h | h
    · filter_upwards [hOf (Ioi_mem_nhds h)] with n hn
      have hn' : g < ENNReal.ofReal (r n) := hn
      change (ENNReal.ofReal (r n) < g) ↔ ENNReal.ofReal s < g
      exact iff_of_false hn'.not_gt h.not_gt
    · filter_upwards [hOf (Iio_mem_nhds h)] with n hn
      have hn' : ENNReal.ofReal (r n) < g := hn
      change (ENNReal.ofReal (r n) < g) ↔ ENNReal.ofReal s < g
      exact iff_of_true hn' h
  have h := tendsto_setIntegral_of_ae_eventually_mem_iff μ (fun _ ↦ measurable_const (a := (1:ℝ)))
    (fun _ ↦ measurableSet_Ioi) measurableSet_Ioi zero_le_one (fun _ _ ↦ by simp)
    (hAE.mono fun _ hg ↦ ⟨tendsto_const_nhds (x := (1:ℝ)),hg⟩)
  change Tendsto (fun n ↦ μ.real (A n)) atTop (𝓝 (μ.real B))
  simpa only [setIntegral_const,smul_eq_mul,mul_one] using h

namespace PlanarPoissonSample

theorem tendsto_void_backward_differenceQuotient {s : ℝ} (hs : 0 < s) :
    Tendsto (fun h : ℝ ↦ (nearestAtomDistanceProbability (s-h)-nearestAtomDistanceProbability s)/h)
      (𝓝[>] (0:ℝ)) (𝓝 (poissonBackwardGapIntensity.real (Ioi (ENNReal.ofReal s)))) := by
  let f (x : ℝ) := poissonBackwardGapIntensity.real (Ioi (ENNReal.ofReal x))
  have hF : Continuous f := continuous_measureReal_Ioi_ofReal poissonBackwardGapIntensity
  have hS : Tendsto (fun h : ℝ ↦ s-h) (𝓝[>] (0:ℝ)) (𝓝 s) := by
    have hCont : Continuous (fun h : ℝ ↦ s-h) := continuous_const.sub continuous_id
    exact (by simpa only [sub_zero] using hCont.tendsto 0 :
      Tendsto (fun h : ℝ ↦ s-h) (𝓝 0) (𝓝 s)).mono_left nhdsWithin_le_nhds
  have hLimit : Tendsto (fun h : ℝ ↦ f (s-h)) (𝓝[>] (0:ℝ)) (𝓝 (f s)) := (hF.tendsto s).comp hS
  have hEq : poissonBackwardGapIntensity.real (Ici (ENNReal.ofReal s)) = f s :=
    congrArg ENNReal.toReal (measure_congr Ioi_ae_eq_Ici.symm)
  let D (h : ℝ) := (nearestAtomDistanceProbability (s-h)-nearestAtomDistanceProbability s)/h
  have hBounds : ∀ᶠ h : ℝ in 𝓝[>] (0:ℝ), f s ≤ D h ∧ D h ≤ f (s-h) := by
    filter_upwards [(self_mem_nhdsWithin : ∀ᶠ h : ℝ in 𝓝[>] (0:ℝ), h ∈ Ioi 0),
      nhdsWithin_le_nhds (Iio_mem_nhds hs)] with h hh hsmall
    have h := backwardGapIntensity_bounds_void_differenceQuotient (sub_nonneg.mpr hsmall.le) (show 0 < h from hh)
    rw [sub_add_cancel,hEq] at h
    exact h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLimit
    (hBounds.mono fun _ h ↦ h.1) (hBounds.mono fun _ h ↦ h.2)

theorem hasDerivAt_nearestAtomDistanceProbability {s : ℝ} (hs : 0 < s) :
    HasDerivAt nearestAtomDistanceProbability
      (-poissonBackwardGapIntensity.real (Ioi (ENNReal.ofReal s))) s := by
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  rw [← Iio_union_Ioi,nhdsWithin_union,tendsto_sup]
  constructor
  · have hNeg : Tendsto (fun h : ℝ ↦ -h) (𝓝[<] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨by simpa only [neg_zero] using (continuous_neg.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds,?_⟩
      filter_upwards [(self_mem_nhdsWithin : ∀ᶠ h : ℝ in 𝓝[<] (0:ℝ), h ∈ Iio 0)] with h hh
      exact neg_pos.mpr hh
    apply ((tendsto_void_backward_differenceQuotient hs).comp hNeg).neg.congr
    intro h
    change -((nearestAtomDistanceProbability (s-(-h))-nearestAtomDistanceProbability s)/(-h)) =
      h⁻¹ • (nearestAtomDistanceProbability (s+h)-nearestAtomDistanceProbability s)
    rw [sub_neg_eq_add,div_neg,neg_neg,smul_eq_mul,div_eq_mul_inv,mul_comm]
  · apply (tendsto_void_differenceQuotient_backwardGapIntensity hs.le).neg.congr
    intro h
    rw [← neg_div,neg_sub,smul_eq_mul,div_eq_mul_inv,mul_comm]

theorem continuousOn_deriv_nearestAtomDistanceProbability :
    ContinuousOn (deriv nearestAtomDistanceProbability) (Ioi (0:ℝ)) := by
  exact (continuous_measureReal_Ioi_ofReal poissonBackwardGapIntensity).neg.continuousOn.congr
    (fun s hs ↦ (hasDerivAt_nearestAtomDistanceProbability hs).deriv)

end PlanarPoissonSample

end NHBandPoisson
