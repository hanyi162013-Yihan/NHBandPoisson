module

public import NHBandPoisson.GaussianHolomorphicTranslation

/-! Local integrability makes a positive holomorphic Gaussian mixture finite
and continuous at the center of its integration disk. -/

@[expose] public section

open MeasureTheory Metric
open scoped ENNReal

namespace NHBandPoisson

variable {Ω : Type*} [MeasurableSpace Ω]

theorem gaussianHolomorphicMixture_ne_top_continuousAt
    (μ : Measure Ω) [SFinite μ] (b : Ω → ℝ≥0∞) (a : Ω → ℝ) (f : Ω → ℂ → ℂ)
    (hb : Measurable b) (ha : Measurable a) (hf : Measurable (fun p : Ω × ℂ ↦ f p.1 p.2))
    (hEntire : ∀ p, Differentiable ℂ (f p)) (hA : ∀ p, 0≤a p) (z : ℂ) {R : ℝ} (hR : 0<R)
    (hScale : ∀ p, a p*R^2≤24)
    (hMass : (∫⁻ w in ball z R, gaussianHolomorphicMixture μ b a f w)≠⊤) :
    gaussianHolomorphicMixture μ b a f z≠⊤ ∧
      ContinuousAt (fun w ↦ (gaussianHolomorphicMixture μ b a f w).toReal) z := by
  let D := gaussianHolomorphicMixture μ b a f
  let M := ∫⁻ w in ball z R, D w
  let C := gaussianHolomorphicDiskScale R
  let B := 124*C*M.toReal/R
  have hC : 0≤C := gaussianHolomorphicDiskScale_nonneg R
  have hB : 0≤B := by unfold B; positivity
  have hVar {ζ : ℂ} (hζ : ‖ζ‖≤R/2) :=
    gaussianHolomorphicMixture_variation_at μ b a f hb ha hf hEntire hA z hR hScale hζ
  have hD : D z≠⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hMass)
      (hVar (ζ := 0) (by simpa using (show 0≤R/2 by positivity))).1
  refine ⟨hD,?_⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨min (R/2) (ε/(B+1)),lt_min (by positivity) (by positivity),?_⟩
  intro x hx
  let ζ := x-z
  have hζ : ‖ζ‖≤R/2 := by
    simpa [ζ,dist_eq_norm] using (hx.trans_le (min_le_left _ _)).le
  have hSmall : ‖ζ‖<ε/(B+1) := by
    simpa [ζ,dist_eq_norm] using hx.trans_le (min_le_right _ _)
  have hzx : z+ζ=x := by unfold ζ; abel
  let E := ENNReal.ofReal (124*(‖ζ‖/R)*C)*M
  have hE : E≠⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hMass
  have h₁ : D (z+ζ)≤D z+E := (hVar hζ).2.1
  have h₂ : D z≤D (z+ζ)+E := (hVar hζ).2.2
  have hX : D (z+ζ)≠⊤ := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hD,hE⟩) h₁
  have h₃ := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hD,hE⟩) h₁
  have h₄ := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hX,hE⟩) h₂
  rw [ENNReal.toReal_add hD hE,hzx] at h₃
  rw [ENNReal.toReal_add hX hE,hzx] at h₄
  have hEr : E.toReal=‖ζ‖*B := by
    unfold E B
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
    ring
  change dist (D x).toReal (D z).toReal<ε
  rw [Real.dist_eq]
  calc
    _ ≤ E.toReal := abs_le.mpr ⟨by linarith only [h₄],by linarith only [h₃]⟩
    _ ≤ ‖ζ‖*(B+1) := by rw [hEr]; gcongr; linarith
    _ < ε := (lt_div_iff₀ (by positivity : 0<B+1)).mp hSmall

end NHBandPoisson
