module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! A nonzero function that vanishes at zero and tends to zero at infinity
has derivatives of both signs at strictly positive arguments. -/

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace NHBandPoisson

theorem exists_positive_derivative_both_signs_of_zero_ends
    {f g : ℝ → ℝ} (hD : ∀ x, HasDerivAt f (g x) x)
    (h₀ : f 0 = 0) (hT : Tendsto f atTop (𝓝 0)) {x : ℝ} (hx : 0 < x) (hₓ : f x ≠ 0) :
    (∃ u > (0:ℝ), 0 < g u) ∧ (∃ v > (0:ℝ), g v < 0) := by
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun t ↦ (hD t).continuousAt
  have hAbs : 0 < |f x| := abs_pos.mpr hₓ
  have hSmall : ∀ᶠ t in atTop, |f t| < |f x|/2 := by
    have h : Tendsto (fun t ↦ |f t|) atTop (𝓝 0) := by simpa only [abs_zero] using hT.abs
    exact h.eventually (gt_mem_nhds (half_pos hAbs))
  obtain ⟨b,hxb,hb⟩ := ((eventually_gt_atTop x).and hSmall).exists
  obtain ⟨u,hu,hu'⟩ :=
    exists_hasDerivAt_eq_slope f g hx hf.continuousOn (fun t _ ↦ hD t)
  obtain ⟨v,hv,hv'⟩ :=
    exists_hasDerivAt_eq_slope f g hxb hf.continuousOn (fun t _ ↦ hD t)
  rw [h₀,sub_zero,sub_zero] at hu'
  rcases lt_or_gt_of_ne hₓ with h | h
  · rw [abs_of_neg h] at hb
    have hB := (abs_lt.mp hb).1
    refine ⟨⟨v,hx.trans hv.1,?_⟩,⟨u,hu.1,?_⟩⟩
    · rw [hv']
      exact div_pos (by linarith) (sub_pos.mpr hxb)
    · rw [hu']
      exact div_neg_of_neg_of_pos h hx
  · rw [abs_of_pos h] at hb
    have hB := (abs_lt.mp hb).2
    refine ⟨⟨u,hu.1,?_⟩,⟨v,hx.trans hv.1,?_⟩⟩
    · rw [hu']
      exact div_pos h hx
    · rw [hv']
      exact div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr hxb)

end NHBandPoisson
