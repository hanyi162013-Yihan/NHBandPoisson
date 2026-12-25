module

public import NHBandPoisson.GinibreGradeGaussianAbsorption

/-! The positive degrees after triangular integration have the same
square-root scale as the circle radius. The estimate permits a
field-dependent determinant bound, interval count and Schur cost error. -/

@[expose] public noncomputable section

open MeasureTheory Polynomial
open scoped ENNReal

namespace NHBandPoisson

variable {Ω V : Type*} [MeasurableSpace Ω] [MeasurableSpace V]

private theorem lintegral_ginibre_weighted_positive_grades_inner
    (ν : Measure V) (p : V → ℂ[X]) (κ X Y : V → ℝ) {h c C H B D l : ℝ}
    (hh : 0<h) (hc : 0<c) (hRadius : h≤c^2) (hC : 0≤C)
    (hSmall : C*H*c^2≤1/4) (hB : 0≤B) (hX : ∀ᵐ v ∂ν, 0≤X v)
    (hκ : ∀ᵐ v ∂ν, (κ v)^2≤H*h*(1+X v)) (hCost : ∀ᵐ v ∂ν, 3*X v/4-D≤Y v)
    (hCircle : ∀ᵐ v ∂ν, ∀ ω : ℂ, ‖(p v).eval ω‖≤B*Real.exp (C*(1+l^2+‖ω‖^2*(κ v)^2)))
    (N : ℝ≥0∞) (hN : (∫⁻ v, ENNReal.ofReal (Real.exp (-X v/2)) ∂ν)≤N) :
    (∫⁻ v, ENNReal.ofReal (Real.exp (-Y v)*‖(p v).eval 1-(p v).eval 0‖) ∂ν)≤
      ENNReal.ofReal (2*Real.sqrt h/c)*(ENNReal.ofReal (B*Real.exp (C*(1+l^2)+1/4+D))*N) := by
  let s := 2*Real.sqrt h/c
  let a := B*Real.exp (C*(1+l^2)+1/4+D)
  have hs : 0≤s := by unfold s; positivity
  have ha : 0≤a := mul_nonneg hB (Real.exp_pos _).le
  have hPt : ∀ᵐ v ∂ν, ENNReal.ofReal (Real.exp (-Y v)*‖(p v).eval 1-(p v).eval 0‖)≤
      ENNReal.ofReal (s*a)*ENNReal.ofReal (Real.exp (-X v/2)) := by
    filter_upwards [hX,hκ,hCost,hCircle] with v h₁ h₂ h₃ h₄
    rw [← ENNReal.ofReal_mul (mul_nonneg hs ha)]
    apply ENNReal.ofReal_le_ofReal
    exact (ginibre_weighted_positive_grades_le (p v) hh hc hRadius hC hB h₁ hSmall h₂ h₃ h₄).trans_eq (by
      dsimp only [s,a]
      ring)
  apply (lintegral_mono_ae hPt).trans
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,ENNReal.ofReal_mul hs,mul_assoc]
  exact mul_le_mul' le_rfl (mul_le_mul' le_rfl hN)

theorem lintegral_pow_ginibre_integrated_positive_grades_le
    (μ : Measure Ω) (ν : Measure V) (p : Ω → V → ℂ[X])
    (κ X Y : Ω → V → ℝ) (B D l : Ω → ℝ) (N : Ω → ℝ≥0∞)
    {h c C H : ℝ} (hh : 0<h) (hc : 0<c) (hRadius : h≤c^2) (hC : 0≤C)
    (hSmall : C*H*c^2≤1/4) (m : ℕ)
    (hB : ∀ᵐ x ∂μ, 0≤B x)
    (hX : ∀ᵐ x ∂μ, ∀ᵐ v ∂ν, 0≤X x v)
    (hκ : ∀ᵐ x ∂μ, ∀ᵐ v ∂ν, (κ x v)^2≤H*h*(1+X x v))
    (hCost : ∀ᵐ x ∂μ, ∀ᵐ v ∂ν, 3*X x v/4-D x≤Y x v)
    (hCircle : ∀ᵐ x ∂μ, ∀ᵐ v ∂ν, ∀ ω : ℂ,
      ‖(p x v).eval ω‖≤B x*Real.exp (C*(1+(l x)^2+‖ω‖^2*(κ x v)^2)))
    (hN : ∀ᵐ x ∂μ, (∫⁻ v, ENNReal.ofReal (Real.exp (-X x v/2)) ∂ν)≤N x) :
    let F (x : Ω) := ENNReal.ofReal (B x*Real.exp (C*(1+(l x)^2)+1/4+D x))*N x
    (∫⁻ x, ((∫⁻ v, ENNReal.ofReal (Real.exp (-Y x v)*‖(p x v).eval 1-(p x v).eval 0‖) ∂ν)^m) ∂μ)≤
      (ENNReal.ofReal (2*Real.sqrt h/c))^m*(∫⁻ x, (F x)^m ∂μ) := by
  intro F
  rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
  apply lintegral_mono_ae
  filter_upwards [hB,hX,hκ,hCost,hCircle,hN] with x hb hx hk hy hP hn
  rw [← mul_pow]
  exact pow_le_pow_left' (lintegral_ginibre_weighted_positive_grades_inner ν (p x) (κ x) (X x) (Y x)
    hh hc hRadius hC hSmall hb hx hk hy hP (N x) hn) m

end NHBandPoisson
