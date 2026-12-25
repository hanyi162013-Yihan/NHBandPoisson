module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A uniform square-moment bound allows a nonnegative continuous
observable to be integrated through weak probability convergence. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace NHBandPoisson

set_option maxHeartbeats 6000000 in
theorem tendsto_integral_of_weakProbability_of_eventually_integrable_and_square_bound
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {P : ℕ → ProbabilityMeasure X} {Q : ProbabilityMeasure X}
    (hWeak : Tendsto P atTop (𝓝 Q)) {G : X → ℝ} (hG : Continuous G) (h₀ : ∀ x, 0 ≤ G x)
    (hQI : Integrable G (Q : Measure X)) (hPI : ∀ᶠ n in atTop, Integrable G (P n : Measure X))
    {B : ℝ} (hB : ∀ᶠ n in atTop, Integrable (fun x ↦ (G x)^2) (P n : Measure X) ∧
      (∫ x, (G x)^2 ∂(P n : Measure X)) ≤ B) :
    Tendsto (fun n ↦ ∫ x, G x ∂(P n : Measure X)) atTop (𝓝 (∫ x, G x ∂(Q : Measure X))) := by
  let C (R : ℕ) : BoundedContinuousFunction X ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨fun x ↦ min (R:ℝ) (G x),continuous_const.min hG⟩ R
      (fun x y ↦ by
        change dist (min (R:ℝ) (G x)) (min (R:ℝ) (G y)) ≤ (R:ℝ)
        rw [Real.dist_eq,abs_le]
        have hx := le_min (Nat.cast_nonneg (α := ℝ) R) (h₀ x)
        have hy := le_min (Nat.cast_nonneg (α := ℝ) R) (h₀ y)
        exact ⟨by linarith [min_le_left (R:ℝ) (G y)],by linarith [min_le_left (R:ℝ) (G x)]⟩)
  have hC₀ (R : ℕ) (x : X) : 0 ≤ C R x := le_min (Nat.cast_nonneg _) (h₀ x)
  have hCG (R : ℕ) (x : X) : C R x ≤ G x := min_le_right _ _
  have hCI (R : ℕ) (n : ℕ) (hIn : Integrable G (P n : Measure X)) :
      Integrable (C R) (P n : Measure X) :=
    hIn.mono' (C R).continuous.measurable.aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (hC₀ R x)]
      exact hCG R x)
  have hQlim : Tendsto (fun R : ℕ ↦ ∫ x, C R x ∂(Q : Measure X)) atTop (𝓝 (∫ x, G x ∂(Q : Measure X))) := by
    apply tendsto_integral_of_dominated_convergence G
      (fun R ↦ (C R).continuous.measurable.aestronglyMeasurable) hQI
    · intro R
      exact ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (hC₀ R x)]
        exact hCG R x
    · refine ae_of_all _ fun x ↦ tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈G x⌉₊] with R hR
      have h : G x ≤ (R:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hR)
      exact (min_eq_right h).symm
  have hApprox {n R : ℕ} (hR : 0 < R) (hIn : Integrable G (P n : Measure X))
      (hI : Integrable (fun x ↦ (G x)^2) (P n : Measure X))
      (hInt : (∫ x, (G x)^2 ∂(P n : Measure X)) ≤ B) :
      dist (∫ x, G x ∂(P n : Measure X)) (∫ x, C R x ∂(P n : Measure X)) ≤ B/(R:ℝ) := by
    have hR₀ : 0 < (R:ℝ) := Nat.cast_pos.mpr hR
    rw [Real.dist_eq,← integral_sub hIn (hCI R n hIn),abs_of_nonneg (integral_nonneg (fun x ↦
      sub_nonneg.mpr (hCG R x)))]
    have hVal (x : X) : G x-C R x ≤ (G x)^2/(R:ℝ) := by
      change G x-min (R:ℝ) (G x) ≤ _
      rcases le_total (G x) (R:ℝ) with hx | hx
      · rw [min_eq_right hx,sub_self]
        positivity
      · rw [min_eq_left hx]
        apply (le_div_iff₀ hR₀).mpr
        calc (G x-(R:ℝ))*(R:ℝ) ≤ G x*(R:ℝ) :=
              mul_le_mul_of_nonneg_right (sub_le_self _ hR₀.le) hR₀.le
          _ ≤ (G x)^2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_left hx (h₀ x)
    calc
      _ ≤ ∫ x, (G x)^2/(R:ℝ) ∂(P n : Measure X) :=
        integral_mono (hIn.sub (hCI R n hIn)) (hI.div_const _) hVal
      _ = (∫ x, (G x)^2 ∂(P n : Measure X))/(R:ℝ) := integral_div _ _
      _ ≤ _ := div_le_div_of_nonneg_right hInt hR₀.le
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hInv : Tendsto (fun R : ℕ ↦ B/(R:ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,Function.comp_def,mul_zero] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul B
  have hε' : 0 < ε/3 := by positivity
  obtain ⟨R,hR,hrB,hrQ⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((hInv.eventually (Iio_mem_nhds hε')).and ((Metric.tendsto_nhds.mp hQlim) (ε/3) hε'))).exists
  have hClip : Tendsto (fun n ↦ ∫ x, C R x ∂(P n : Measure X)) atTop (𝓝 (∫ x, C R x ∂(Q : Measure X))) :=
    (ProbabilityMeasure.continuous_integral_boundedContinuousFunction (C R)).continuousAt.tendsto.comp hWeak
  filter_upwards [hB,hPI,(Metric.tendsto_nhds.mp hClip) (ε/3) hε'] with n hn hIn hMid
  have hLeft := (hApprox hR hIn hn.1 hn.2).trans_lt hrB
  have hTriangle := dist_triangle (∫ x, G x ∂(P n : Measure X))
    (∫ x, C R x ∂(P n : Measure X)) (∫ x, G x ∂(Q : Measure X))
  have hRight := dist_triangle (∫ x, C R x ∂(P n : Measure X))
    (∫ x, C R x ∂(Q : Measure X)) (∫ x, G x ∂(Q : Measure X))
  linarith only [hTriangle,hRight,hLeft,hMid,hrQ]

theorem tendsto_integral_of_weakProbability_of_eventually_square_bound
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {P : ℕ → ProbabilityMeasure X} {Q : ProbabilityMeasure X}
    (hWeak : Tendsto P atTop (𝓝 Q)) {G : X → ℝ} (hG : Continuous G) (h₀ : ∀ x, 0 ≤ G x)
    (hQI : Integrable G (Q : Measure X)) (hPI : ∀ n, Integrable G (P n : Measure X))
    {B : ℝ} (hB : ∀ᶠ n in atTop, Integrable (fun x ↦ (G x)^2) (P n : Measure X) ∧
      (∫ x, (G x)^2 ∂(P n : Measure X)) ≤ B) :
    Tendsto (fun n ↦ ∫ x, G x ∂(P n : Measure X)) atTop (𝓝 (∫ x, G x ∂(Q : Measure X))) := by
  exact tendsto_integral_of_weakProbability_of_eventually_integrable_and_square_bound
    hWeak hG h₀ hQI (Eventually.of_forall hPI) hB

end NHBandPoisson
