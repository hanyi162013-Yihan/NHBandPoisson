module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.UniformSpace.UniformApproximation
public import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-! A uniform second moment permits a continuous expectation of
nonnegative observables that are almost surely continuous at each
deterministic parameter. -/

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace NHBandPoisson

theorem continuous_integral_of_uniform_secondMoment {Z X : Type*} [TopologicalSpace Z]
    [FirstCountableTopology Z] [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (f : Z → X → ℝ) (hMeas : ∀ z, Measurable (f z)) (hPos : ∀ z x, 0≤f z x)
    (hInt : ∀ z, Integrable (f z) μ) (hSqI : ∀ z, Integrable (fun x ↦ (f z x)^2) μ)
    (C : ℝ) (_hC : 0≤C) (hSq : ∀ z, (∫ x, (f z x)^2 ∂μ)≤C)
    (hCont : ∀ z, ∀ᵐ x ∂μ, ContinuousAt (fun y ↦ f y x) z) :
    Continuous (fun z ↦ ∫ x, f z x ∂μ) := by
  let fK (K : ℝ) (z : Z) (x : X) := min K (f z x)
  have hKMeas (K : ℝ) (z : Z) : Measurable (fK K z) := measurable_const.min (hMeas z)
  have hKBound {K : ℝ} (hK : 0≤K) (z : Z) (x : X) : ‖fK K z x‖≤K := by
    unfold fK
    rw [Real.norm_of_nonneg (le_min hK (hPos z x))]
    exact min_le_left .. 
  have hKI {K : ℝ} (hK : 0≤K) (z : Z) : Integrable (fK K z) μ :=
    (integrable_const K).mono' (hKMeas K z).aestronglyMeasurable
      (Filter.Eventually.of_forall (hKBound hK z))
  have hContinuous (K : ℝ) (hK : 0≤K) : Continuous (fun z ↦ ∫ x, fK K z x ∂μ) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact tendsto_integral_filter_of_dominated_convergence (fun _ ↦ K)
      (Filter.Eventually.of_forall fun y ↦ (hKMeas K y).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y ↦ Filter.Eventually.of_forall (hKBound hK y))
      (integrable_const K) ((hCont z).mono fun x hx ↦ continuousAt_const.min hx)
  have hError (K : ℝ) (hK : 0<K) (z : Z) :
      dist (∫ x, f z x ∂μ) (∫ x, fK K z x ∂μ)≤C/K := by
    have hLe : (∫ x, fK K z x ∂μ)≤∫ x, f z x ∂μ :=
      integral_mono (hKI hK.le z) (hInt z) (fun x ↦ min_le_right ..)
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hLe),← integral_sub (hInt z) (hKI hK.le z)]
    have h (x : X) : f z x-fK K z x≤(f z x)^2/K := by
      unfold fK
      by_cases hx : f z x≤K
      · rw [min_eq_right hx,sub_self]
        positivity
      · have hx' : K≤f z x := (le_of_not_ge hx)
        rw [min_eq_left hx']
        apply (le_div_iff₀ hK).mpr
        nlinarith [mul_le_mul_of_nonneg_right hx' (hPos z x)]
    calc
      _ ≤ ∫ x, (f z x)^2/K ∂μ :=
        integral_mono ((hInt z).sub (hKI hK.le z)) ((hSqI z).div_const K) h
      _ = (∫ x, (f z x)^2 ∂μ)/K := integral_div ..
      _ ≤ _ := div_le_div_of_nonneg_right (hSq z) hK.le
  let F (K : ℝ) (z : Z) := ∫ x, fK K z x ∂μ
  have hUni : TendstoUniformly F (fun z ↦ ∫ x, f z x ∂μ) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    apply eventually_atTop.mpr
    refine ⟨max 1 ((C+1)/ε),fun K hK z ↦ ?_⟩
    have hK1 : 1≤K := (le_max_left ..).trans hK
    have hK0 : 0<K := zero_lt_one.trans_le hK1
    have hCe : C+1≤K*ε :=
      (div_le_iff₀ hε).mp ((le_max_right ..).trans hK)
    refine (hError K hK0 z).trans_lt ((div_lt_iff₀ hK0).mpr ?_)
    nlinarith
  exact hUni.continuous (Filter.Eventually.frequently
    (eventually_atTop.mpr ⟨0,fun K hK ↦ hContinuous K hK⟩))

end NHBandPoisson
