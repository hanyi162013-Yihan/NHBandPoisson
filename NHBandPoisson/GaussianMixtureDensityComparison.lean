module

public import NHBandPoisson.GaussianHolomorphicTranslation

/-! A finite continuous spectral density that agrees almost everywhere
with a Gaussian holomorphic mixture inherits its local variation. -/

@[expose] public section

open MeasureTheory Metric
open scoped ENNReal

namespace NHBandPoisson

variable {Ω : Type*} [MeasurableSpace Ω]

theorem gaussianHolomorphicMixture_variation_real
    (μ : Measure Ω) [SFinite μ] (b : Ω → ℝ≥0∞) (a : Ω → ℝ) (f : Ω → ℂ → ℂ)
    (hb : Measurable b) (ha : Measurable a) (hf : Measurable (fun p : Ω × ℂ ↦ f p.1 p.2))
    (hEntire : ∀ p, Differentiable ℂ (f p)) (hA : ∀ p, 0≤a p)
    {N : ℝ} (hBound : ∀ p, a p≤3*N)
    (hMass : (∫⁻ w, gaussianHolomorphicMixture μ b a f w)≠⊤)
    (z : ℂ) {R : ℝ} (hR : 0<R) (hScale : N*R^2≤4) {ζ : ℂ} (hζ : ‖ζ‖≤R/2) :
    let D := gaussianHolomorphicMixture μ b a f
    let M := (∫⁻ w in ball z R, D w).toReal
    let C := gaussianHolomorphicDiskScale R
    (D z).toReal≤C*M ∧ |(D (z+ζ)).toReal-(D z).toReal|≤124*(‖ζ‖/R)*C*M := by
  let D := gaussianHolomorphicMixture μ b a f
  let M := ∫⁻ w in ball z R, D w
  let C := gaussianHolomorphicDiskScale R
  let E := ENNReal.ofReal (124*(‖ζ‖/R)*C)*M
  have hC : 0≤C := gaussianHolomorphicDiskScale_nonneg R
  have hM : M≠⊤ := ne_top_of_le_ne_top hMass (lintegral_mono' Measure.restrict_le_self le_rfl)
  have hE : E≠⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM
  have hCost (p : Ω) : a p*R^2≤24 :=
    (mul_le_mul_of_nonneg_right (hBound p) (sq_nonneg _)).trans (by linarith)
  obtain ⟨h₀,h₁,h₂⟩ :=
    gaussianHolomorphicMixture_variation_at μ b a f hb ha hf hEntire hA z hR hCost hζ
  change D z≤ENNReal.ofReal C*M at h₀
  change D (z+ζ)≤D z+E at h₁
  change D z≤D (z+ζ)+E at h₂
  have hTop : ENNReal.ofReal C*M≠⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM
  have hD₀ : D z≠⊤ := ne_top_of_le_ne_top hTop h₀
  have hD₁ : D (z+ζ)≠⊤ := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hD₀,hE⟩) h₁
  have hEReal : E.toReal=124*(‖ζ‖/R)*C*M.toReal := by
    unfold E
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  have h₃ := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hD₀,hE⟩) h₁
  have h₄ := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hD₁,hE⟩) h₂
  rw [ENNReal.toReal_add hD₀ hE,hEReal] at h₃
  rw [ENNReal.toReal_add hD₁ hE,hEReal] at h₄
  refine ⟨?_,abs_le.mpr ⟨by linarith only [h₄],by linarith only [h₃]⟩⟩
  have h₅ := ENNReal.toReal_mono hTop h₀
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal hC] using h₅

theorem continuous_gaussianHolomorphicMixture_toReal
    (μ : Measure Ω) [SFinite μ] (b : Ω → ℝ≥0∞) (a : Ω → ℝ) (f : Ω → ℂ → ℂ)
    (hb : Measurable b) (ha : Measurable a) (hf : Measurable (fun p : Ω × ℂ ↦ f p.1 p.2))
    (hEntire : ∀ p, Differentiable ℂ (f p)) (hA : ∀ p, 0≤a p)
    {N : ℝ} (hN : 0≤N) (hBound : ∀ p, a p≤3*N)
    (hMass : (∫⁻ w, gaussianHolomorphicMixture μ b a f w)≠⊤) :
    Continuous (fun z ↦ (gaussianHolomorphicMixture μ b a f z).toReal) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  rw [Metric.continuousAt_iff]
  intro ε hε
  let R := 1/(N+1)
  have hR : 0<R := by unfold R; positivity
  have hScale : N*R^2≤4 := by
    unfold R
    rw [div_pow,one_pow,mul_one_div]
    exact (div_le_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg N])
  let B := 124*gaussianHolomorphicDiskScale R*(∫⁻ w in ball z R, gaussianHolomorphicMixture μ b a f w).toReal
  have hB : 0≤B := by
    unfold B
    have := gaussianHolomorphicDiskScale_nonneg R
    positivity
  refine ⟨min (R/2) (ε*R/(B+1)),lt_min (by positivity) (by positivity),?_⟩
  intro x hx
  let ζ := x-z
  have hζ : ‖ζ‖≤R/2 := by
    simpa [ζ,dist_eq_norm] using (show dist x z<R/2 from hx.trans_le (min_le_left _ _)).le
  have hSmall : ‖ζ‖<ε*R/(B+1) := by
    simpa [ζ,dist_eq_norm] using hx.trans_le (min_le_right _ _)
  have hz : z+ζ=x := by unfold ζ; abel
  have hVar := (gaussianHolomorphicMixture_variation_real μ b a f hb ha hf hEntire hA hBound hMass z hR hScale hζ).2
  rw [hz] at hVar
  change |(gaussianHolomorphicMixture μ b a f x).toReal-(gaussianHolomorphicMixture μ b a f z).toReal|≤_ at hVar
  change dist (gaussianHolomorphicMixture μ b a f x).toReal (gaussianHolomorphicMixture μ b a f z).toReal<ε
  rw [Real.dist_eq]
  refine hVar.trans_lt ?_
  have hlt : (‖ζ‖/R)*(B+1)<ε := by
    have hBR : 0<B+1 := by positivity
    have hMul := (lt_div_iff₀ hBR).mp hSmall
    rw [show (‖ζ‖/R)*(B+1)=(‖ζ‖*(B+1))/R by ring]
    exact (div_lt_iff₀ hR).mpr hMul
  calc
    _ = (‖ζ‖/R)*B := by unfold B; ring
    _ ≤ (‖ζ‖/R)*(B+1) := by gcongr; linarith
    _ < ε := hlt


theorem finiteDensity_local_variation_of_gaussianHolomorphicMixture
    (μ : Measure Ω) [SFinite μ] (b : Ω → ℝ≥0∞) (a : Ω → ℝ) (f : Ω → ℂ → ℂ)
    (hb : Measurable b) (ha : Measurable a) (hf : Measurable (fun p : Ω × ℂ ↦ f p.1 p.2))
    (hEntire : ∀ p, Differentiable ℂ (f p)) (hA : ∀ p, 0≤a p)
    {N : ℝ} (hN : 0≤N) (hBound : ∀ p, a p≤3*N)
    (d : ℂ → ℝ≥0∞) (hd : Continuous (fun w ↦ (d w).toReal))
    (hFin : ∀ w, d w≠⊤) (hInt : (∫⁻ w, d w)≠⊤)
    (hEq : d=ᵐ[(volume : Measure ℂ)] gaussianHolomorphicMixture μ b a f)
    (z : ℂ) {R : ℝ} (hR : 0<R) (hScale : N*R^2≤4) {ζ : ℂ} (hζ : ‖ζ‖≤R/2) :
    let g (x : ℂ) := (d x).toReal
    let avg := (∫ x in ball z R, g x)/(Real.pi*R^2)
    g z≤(8*Real.exp 24/3)*avg ∧
      |g (z+ζ)-g z|≤(992*Real.exp 24/3)*(‖ζ‖/R)*avg := by
  let D := gaussianHolomorphicMixture μ b a f
  let C := gaussianHolomorphicDiskScale R
  let g (x : ℂ) := (d x).toReal
  let A := ∫ x in ball z R, g x
  have hMass : (∫⁻ w, D w)≠⊤ := (lintegral_congr_ae hEq) ▸ hInt
  have hPoint : g=fun w ↦ (D w).toReal :=
    Measure.eq_of_ae_eq (hEq.mono fun _ h ↦ congrArg ENNReal.toReal h) hd
      (continuous_gaussianHolomorphicMixture_toReal μ b a f hb ha hf hEntire hA hN hBound hMass)
  have hDisk : (∫⁻ w in ball z R, D w).toReal=A := by
    rw [lintegral_congr_ae (ae_restrict_of_ae hEq.symm)]
    unfold A g
    symm
    have h₀ : ∀ᵐ w ∂(volume : Measure ℂ).restrict (ball z R), 0≤(d w).toReal :=
      ae_of_all _ (fun _ ↦ ENNReal.toReal_nonneg)
    rw [integral_eq_lintegral_of_nonneg_ae h₀ hd.aestronglyMeasurable]
    congr 1
    exact lintegral_congr fun w ↦ ENNReal.ofReal_toReal (hFin w)
  obtain ⟨h₀,h₁⟩ := gaussianHolomorphicMixture_variation_real μ b a f hb ha hf hEntire hA
    hBound hMass z hR hScale hζ
  change (D z).toReal≤C*(∫⁻ w in ball z R, D w).toReal at h₀
  change |(D (z+ζ)).toReal-(D z).toReal|≤124*(‖ζ‖/R)*C*(∫⁻ w in ball z R, D w).toReal at h₁
  rw [hDisk] at h₀ h₁
  refine ⟨?_,?_⟩
  · change g z≤_
    rw [hPoint]
    refine h₀.trans_eq ?_
    unfold C gaussianHolomorphicDiskScale
    ring
  · change |g (z+ζ)-g z|≤_
    rw [hPoint]
    refine h₁.trans_eq ?_
    unfold C gaussianHolomorphicDiskScale
    ring

end NHBandPoisson
