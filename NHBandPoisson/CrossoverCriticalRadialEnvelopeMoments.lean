module

public import NHBandPoisson.GinibreWishartCenteredTracePowers
public import NHBandPoisson.GinibreWishartOperatorEnergy

/-! The centered linear radial factor and the clipped radial energy
have a joint exponential moment throughout a bounded aspect ratio. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

theorem exists_lintegral_ginibreWishart_radial_envelope_le (k : ℕ) (hk : 0<k)
    {A B D : ℝ} (hA : 0≤A) (hB : 0≤B) :
    ∃ W₀ : ℕ, ∃ C : ℝ≥0∞, C≠⊤ ∧ ∀ {J : Type*} [Fintype J]
      {W : ℕ}, W₀≤W → 0<W → (Fintype.card J:ℝ)/W≤D →
      (∫⁻ x : J→Matrix (Fin k) (Fin k) ℂ,
        ENNReal.ofReal (Real.exp (A*|ginibreWishartFieldCenteredTrace x|+
          B*ginibreWishartFieldClippedOperatorEnergy x))
        ∂Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw (W:ℝ) W k))≤C := by
  obtain ⟨K,hK,HK⟩ := exists_lintegral_exp_ginibreWishartOperatorEnergy_le (k:=k) hk
  let U := 2*ENNReal.ofReal (Real.exp (2*(k:ℝ)*(2*A)^2*D))
  let V := ENNReal.ofReal (Real.exp (K*(2*B)*D))
  let w₀ := ⌈4*A⌉₊
  let w₁ := ⌈256*B*(k:ℝ)^2⌉₊
  refine ⟨max w₀ w₁,U+V,ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩,?_⟩
  intro J _ W hW₀ hW hRatio
  let M := Matrix (Fin k) (Fin k) ℂ
  let μ := Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw (W:ℝ) W k)
  let f (x : J→M) := ENNReal.ofReal (Real.exp ((2*A)*|ginibreWishartFieldCenteredTrace x|))
  let g (x : J→M) := ENNReal.ofReal (Real.exp ((2*B)*ginibreWishartFieldClippedOperatorEnergy x))
  have hf : Measurable f := ((continuous_abs.measurable.comp measurable_ginibreWishartFieldCenteredTrace).const_mul _).exp.ennreal_ofReal
  have hWa : 2*A≤(W:ℝ)/2 := by
    have h := (Nat.le_ceil (4*A)).trans (show (w₀:ℝ)≤W by exact_mod_cast (le_max_left _ _).trans hW₀)
    linarith only [h]
  have hWb : (2*B)*(k:ℝ)^2≤(W:ℝ)/128 := by
    have h := (Nat.le_ceil (256*B*(k:ℝ)^2)).trans
      (show (w₁:ℝ)≤W by exact_mod_cast (le_max_right _ _).trans hW₀)
    linarith only [h]
  have hFirst : (∫⁻ x, f x ∂μ)≤U := by
    refine (lintegral_exp_abs_ginibreWishartFieldCenteredTrace_le (J:=J) hk hW (by positivity) hWa).trans ?_
    refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
    exact mul_le_mul_of_nonneg_left hRatio (by positivity)
  have hSecond : (∫⁻ x, g x ∂μ)≤V := by
    refine (HK (J:=J) hW (show 0≤2*B by positivity) hWb).trans ?_
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hRatio (by positivity)))
  refine (lintegral_mono (g:=fun x ↦ f x+g x) ?_).trans ?_
  · intro x
    let y := A*|ginibreWishartFieldCenteredTrace x|
    let z := B*ginibreWishartFieldClippedOperatorEnergy x
    change ENNReal.ofReal (Real.exp (y+z))≤f x+g x
    rcases le_total y z with h|h
    · have h₂ : y+z≤(2*B)*ginibreWishartFieldClippedOperatorEnergy x := by
        have he : (2*B)*ginibreWishartFieldClippedOperatorEnergy x=2*z := by unfold z; ring
        rw [he]
        linarith only [h]
      exact (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr h₂)).trans le_add_self
    · have h₁ : y+z≤(2*A)*|ginibreWishartFieldCenteredTrace x| := by
        have he : (2*A)*|ginibreWishartFieldCenteredTrace x|=2*y := by unfold y; ring
        rw [he]
        linarith only [h]
      exact (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr h₁)).trans le_self_add
  rw [lintegral_add_left hf]
  exact add_le_add hFirst hSecond

end NHBandPoisson
