module

public import NHBandPoisson.CrossoverProbabilityEnergyTransfer
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Real

/-! For changing probability spaces, convergence in probability and
a uniform square moment imply convergence of the mean norm error. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

variable {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)]

theorem tendsto_measureReal_norm_map_sub_of_continuousAt
    {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (μ : ∀ n,Measure (Ω n)) [∀ n,IsFiniteMeasure (μ n)]
    (X : ∀ n,Ω n→E) (x₀ : E) (f : E→F) (hf : ContinuousAt f x₀)
    (hX : ∀ a>0,Tendsto (fun n ↦ (μ n).real {x | a < ‖X n x-x₀‖}) atTop (𝓝 0)) :
    ∀ b>0,Tendsto (fun n ↦ (μ n).real {x | b < ‖f (X n x)-f x₀‖}) atTop (𝓝 0) := by
  intro b hb
  obtain ⟨r,hr,h⟩ := Metric.continuousAt_iff.mp hf b hb
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) (hX (r/2) (half_pos hr))
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro x hx
  change r/2 < ‖X n x-x₀‖
  by_contra! hn
  have ht : dist (X n x) x₀<r := by rw [dist_eq_norm]; exact hn.trans_lt (half_lt_self hr)
  have hbad : b < ‖f (X n x)-f x₀‖ := hx
  rw [← dist_eq_norm] at hbad
  exact hbad.not_ge (h ht).le

theorem tendsto_integral_norm_sub_const_of_probability_of_sq
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    (μ : ∀ n,Measure (Ω n)) [∀ n,IsProbabilityMeasure (μ n)]
    (X : ∀ n,Ω n→E) (x₀ : E) (hM : ∀ n,Measurable (X n))
    (hX : ∀ a>0,Tendsto (fun n ↦ (μ n).real {x | a < ‖X n x-x₀‖}) atTop (𝓝 0))
    {C : ℝ} (hC : 0≤C)
    (hSq : ∀ᶠ n in atTop,Integrable (fun x ↦ ‖X n x-x₀‖^2) (μ n) ∧
      (∫ x,‖X n x-x₀‖^2 ∂μ n)≤C) :
    Tendsto (fun n ↦ ∫ x,‖X n x-x₀‖ ∂μ n) atTop (𝓝 0) := by
  let V n (x : Ω n) := ‖X n x-x₀‖
  have hV (n : ℕ) : Measurable (V n) := ((hM n).sub_const x₀).norm
  have hV₀ (n : ℕ) (x : Ω n) : 0≤V n x := norm_nonneg _
  apply tendsto_order.2
  refine ⟨fun a ha ↦ Eventually.of_forall fun n ↦ ha.trans_le (integral_nonneg (hV₀ n)),?_⟩
  intro a ha
  let r := a/4
  let S := (C+1)/r
  have hr : 0<r := by dsimp only [r]; positivity
  have hS : 0<S := by dsimp only [S]; positivity
  have hQ : C/S≤r := by
    apply (div_le_iff₀ hS).mpr
    have h : r*S=C+1 := by dsimp only [S]; field_simp
    rw [h]
    linarith
  filter_upwards [hSq,(hX r hr).eventually_lt_const (div_pos hr hS)] with n hn hTail
  let B : Set (Ω n) := {x | r < V n x}
  have hB : MeasurableSet B := measurableSet_lt measurable_const (hV n)
  let U (x : Ω n) := r+(V n x)^2/S+B.indicator (fun _ ↦ S) x
  have hMainI : Integrable (fun x ↦ r+(V n x)^2/S) (μ n) :=
    (integrable_const r).add (hn.1.div_const S)
  have hSInt : Integrable (fun _ : Ω n ↦ S) (μ n) := integrable_const _
  have hBInt := hSInt.indicator hB
  have hU : Integrable U (μ n) := hMainI.add hBInt
  have hBound (x : Ω n) : V n x≤U x := by
    by_cases hx : x∈B
    · change V n x≤r+(V n x)^2/S+B.indicator (fun _ ↦ S) x
      rw [indicator_of_mem hx]
      rcases le_total (V n x) S with h | h
      · linarith only [h, hr, div_nonneg (sq_nonneg (V n x)) hS.le]
      · have h' : V n x≤(V n x)^2/S := by
          refine (le_div_iff₀ hS).mpr ?_
          rw [pow_two]
          exact mul_le_mul_of_nonneg_left h (hV₀ n x)
        linarith only [h',hr,hS]
    · change V n x≤r+(V n x)^2/S+B.indicator (fun _ ↦ S) x
      rw [indicator_of_notMem hx]
      have h : V n x≤r := le_of_not_gt hx
      linarith only [h,div_nonneg (sq_nonneg (V n x)) hS.le]
  have hI : Integrable (V n) (μ n) :=
    hU.mono' (hV n).aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (hV₀ n x)]
      exact hBound x)
  refine ((integral_mono hI hU hBound).trans ?_).trans_lt (show r+r+r<a by dsimp only [r]; linarith)
  change (∫ x,r+(V n x)^2/S+B.indicator (fun _ ↦ S) x ∂μ n)≤_
  rw [integral_add hMainI hBInt,
    integral_add (integrable_const r) (hn.1.div_const S),integral_const,probReal_univ,one_smul,
    integral_div,integral_indicator hB,setIntegral_const,smul_eq_mul]
  have h₁ := (div_le_div_of_nonneg_right hn.2 hS.le).trans hQ
  have h₂ : (μ n).real B*S≤r := (le_div_iff₀ hS).mp hTail.le
  linarith only [h₁,h₂]

end NHBandPoisson
