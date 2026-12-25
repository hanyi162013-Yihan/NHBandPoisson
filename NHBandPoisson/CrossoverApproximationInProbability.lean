module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Order.OrderClosed

/-! A family of finite approximations with uniformly small expected
errors transfers convergence in probability to the full observable. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace NHBandPoisson

theorem tendsto_measureReal_abs_of_meanApproximation
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)]
    (μ : ∀ n,Measure (Ω n)) [∀ n,IsFiniteMeasure (μ n)]
    (X : ∀ n,Ω n→ℝ) (Y : ℕ→∀ n,Ω n→ℝ)
    {c : ℝ} (a e : ℕ→ℝ) (ha : Tendsto a atTop (𝓝 c))
    (he : Tendsto e atTop (𝓝 0))
    (hY : ∀ K b,0<b → Tendsto (fun n ↦ (μ n).real {x | b< |Y K n x-a K| }) atTop (𝓝 0))
    (hE : ∀ K,∀ᶠ n in atTop,Integrable (fun x ↦ X n x-Y K n x) (μ n) ∧
      (∫ x,|X n x-Y K n x| ∂μ n)≤e K)
    {b : ℝ} (hb : 0<b) :
    Tendsto (fun n ↦ (μ n).real {x | b< |X n x-c| }) atTop (𝓝 0) := by
  apply tendsto_order.2
  refine ⟨fun a ha ↦ Eventually.of_forall fun _ ↦ ha.trans_le measureReal_nonneg,?_⟩
  intro δ hδ
  let s := b/3
  have hs : 0<s := by dsimp only [s]; positivity
  have hE' : ∀ᶠ K : ℕ in atTop,e K<s*(δ/2) :=
    he.eventually_lt_const (mul_pos hs (half_pos hδ))
  have hA' : ∀ᶠ K : ℕ in atTop,|a K-c|<s := by
    simpa only [Metric.mem_ball,Real.dist_eq] using ha.eventually (Metric.ball_mem_nhds c hs)
  obtain ⟨K,hKe,hKa⟩ := (hE'.and hA').exists
  filter_upwards [(hY K s hs).eventually_lt_const (half_pos hδ),hE K] with n hProb hn
  let A : Set (Ω n) := {x | s< |X n x-Y K n x| }
  let B : Set (Ω n) := {x | s< |Y K n x-a K| }
  have hInc : {x | b< |X n x-c| }⊆A∪B := by
    intro x hx
    by_contra h
    have hA : |X n x-Y K n x|≤s := le_of_not_gt fun ha ↦ h (Or.inl ha)
    have hB : |Y K n x-a K|≤s := le_of_not_gt fun hb ↦ h (Or.inr hb)
    have hBound := (abs_add_le (X n x-Y K n x) (Y K n x-a K)).trans
      (add_le_add hA hB)
    have h := (abs_add_le ((X n x-Y K n x)+(Y K n x-a K)) (a K-c)).trans
      (add_le_add hBound hKa.le)
    have hEq : (X n x-Y K n x)+(Y K n x-a K)+(a K-c)=X n x-c := by ring
    rw [hEq] at h
    have hx' : b< |X n x-c| := hx
    dsimp only [s] at h
    linarith
  have hUtil := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all (μ n) fun x ↦ abs_nonneg (X n x-Y K n x)) hn.1.abs s
  have hA : (μ n).real A<δ/2 := by
    have hSub : A⊆{x | s≤ |X n x-Y K n x| } := by
      intro x hx
      change s≤ |X n x-Y K n x|
      exact (show s < |X n x-Y K n x| from hx).le
    have hMul := mul_le_mul_of_nonneg_left (measureReal_mono (μ:=μ n) hSub) hs.le
    have hBnd : s*(μ n).real A≤e K := hMul.trans (hUtil.trans hn.2)
    exact (mul_lt_mul_iff_right₀ hs).1 (by
      simpa only [mul_comm] using hBnd.trans_lt hKe)
  calc
    _ ≤ (μ n).real (A∪B) := measureReal_mono hInc
    _ ≤ (μ n).real A+(μ n).real B := measureReal_union_le _ _
    _ < δ := by change (μ n).real B<δ/2 at hProb; linarith

end NHBandPoisson
