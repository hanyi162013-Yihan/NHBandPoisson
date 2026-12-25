module

public import NHBandPoisson.IidRealAverageConcentration
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Applying the real average bound to both components gives
concentration of the complex average in norm. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

variable {Ω : Type*} [MeasurableSpace Ω]

def iidComplexAverage {W : ℕ} (f : Ω → ℂ) (x : Fin W → Ω) : ℂ :=
  (((W : ℝ)⁻¹ : ℝ) : ℂ) * ∑ j, f (x j)

theorem iidComplexAverage_re {W : ℕ} (f : Ω → ℂ) (x : Fin W → Ω) :
    (iidComplexAverage f x).re = iidRealAverage (fun z ↦ (f z).re) x := by
  simp [iidComplexAverage, iidRealAverage, Complex.mul_re, Complex.re_sum]

theorem iidComplexAverage_im {W : ℕ} (f : Ω → ℂ) (x : Fin W → Ω) :
    (iidComplexAverage f x).im = iidRealAverage (fun z ↦ (f z).im) x := by
  simp [iidComplexAverage, iidRealAverage, Complex.mul_im, Complex.im_sum]

set_option maxHeartbeats 2500000 in
theorem tendsto_measureReal_iidComplexAverage_far
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℂ} (hf : Measurable f) (hLp : MemLp f 2 μ)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun W : ℕ ↦ (Measure.pi (fun _ : Fin W ↦ μ)).real
      {x | ε ≤ ‖iidComplexAverage f x - ∫ y, f y ∂μ‖}) atTop (𝓝 0) := by
  let m := ∫ y, f y ∂μ
  let R W : Set (Fin W → Ω) := {x | ε / 2 ≤ |iidRealAverage (fun z ↦ (f z).re) x - m.re|}
  let S W : Set (Fin W → Ω) := {x | ε / 2 ≤ |iidRealAverage (fun z ↦ (f z).im) x - m.im|}
  have hI : Integrable f μ := hLp.integrable (by norm_num)
  have hRMean : (∫ z, (f z).re ∂μ) = m.re := integral_re hI
  have hSMean : (∫ z, (f z).im ∂μ) = m.im := integral_im hI
  have hRLp : MemLp (fun z ↦ (f z).re) 2 μ := Complex.reCLM.comp_memLp' hLp
  have hSLp : MemLp (fun z ↦ (f z).im) 2 μ := Complex.imCLM.comp_memLp' hLp
  have hR := tendsto_measureReal_iidRealAverage_far μ (Complex.continuous_re.measurable.comp hf) hRLp (half_pos hε)
  have hS := tendsto_measureReal_iidRealAverage_far μ (Complex.continuous_im.measurable.comp hf) hSLp (half_pos hε)
  have hRT : Tendsto (fun W ↦ (Measure.pi (fun _ : Fin W ↦ μ)).real (R W)) atTop (𝓝 0) := by
    unfold R
    rw [← hRMean]
    exact hR
  have hST : Tendsto (fun W ↦ (Measure.pi (fun _ : Fin W ↦ μ)).real (S W)) atTop (𝓝 0) := by
    unfold S
    rw [← hSMean]
    exact hS
  have hSum : Tendsto (fun W ↦ (Measure.pi (fun _ : Fin W ↦ μ)).real (R W) +
      (Measure.pi (fun _ : Fin W ↦ μ)).real (S W)) atTop (𝓝 0) := by
    simpa only [zero_add] using hRT.add hST
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hSum
  refine Eventually.of_forall fun W ↦ (measureReal_mono ?_).trans (measureReal_union_le (R W) (S W))
  intro x hx
  change ε ≤ ‖iidComplexAverage f x - m‖ at hx
  by_contra h
  have h₁ : |(iidComplexAverage f x - m).re| < ε / 2 := by
    rw [Complex.sub_re, iidComplexAverage_re]
    exact lt_of_not_ge fun hg ↦ h (Or.inl hg)
  have h₂ : |(iidComplexAverage f x - m).im| < ε / 2 := by
    rw [Complex.sub_im, iidComplexAverage_im]
    exact lt_of_not_ge fun hg ↦ h (Or.inr hg)
  exact (not_lt_of_ge hx) ((Complex.norm_le_abs_re_add_abs_im _).trans_lt
    ((add_lt_add h₁ h₂).trans_eq (by ring)))

end NHBandPoisson
