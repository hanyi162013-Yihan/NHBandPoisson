module

public import NHBandPoisson.GibbsLocalExponentialMoment

/-! Local exponential and polynomial moment constants depend only on
coercivity, row bounds, bandwidth, and the prefactor degree. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Matrix

namespace NHBandPoisson

theorem exists_phaseLocalMomentParameters {c M : ℝ} (hc : 0<c) (hM : 0≤M) (b : ℕ) :
    ∃ ε : ℝ, 0<ε ∧ ε<1/2 ∧ ∃ α>0, c≤2*(c-(Real.exp (α*b)-1)*M-ε*M) := by
  let ε := c/(8*(c+M))
  let L := Real.log (1+ε)
  let α := L/(b+1)
  have hd : 0<8*(c+M) := by positivity
  have hε : 0<ε := div_pos hc hd
  have hε₁ : ε≤1/8 := by
    change c/(8*(c+M))≤1/8
    apply (div_le_iff₀ hd).mpr
    linarith
  have hεM : ε*M≤c/8 := by
    change c/(8*(c+M))*M≤c/8
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hd).mpr
    nlinarith [sq_nonneg c]
  have hL : 0<L := Real.log_pos (by linarith)
  have hα : 0<α := div_pos hL (by positivity)
  have hx : α*b≤L := by
    change L/((b:ℝ)+1)*(b:ℝ)≤L
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ (by positivity)).mpr (by nlinarith only [hL])
  have hExp : Real.exp (α*b)-1≤ε := by
    have h := Real.exp_le_exp.mpr hx
    change Real.exp (α*b)≤Real.exp (Real.log (1+ε)) at h
    rw [Real.exp_log (by positivity)] at h
    linarith
  exact ⟨ε,hε,by linarith,α,hα,by linarith only [hc,hεM,mul_le_mul_of_nonneg_right hExp hM]⟩

theorem exists_lintegral_exp_localSqNorm_le (D b : ℕ) {c M : ℝ} (hc : 0<c) (hM : 0≤M) :
    ∃ τ>0, ∃ K : ℝ≥0∞, K≠⊤ ∧
      ∀ n : ℕ, ∀ W κ : ℝ, 0≤W → 0≤κ →
      ∀ (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ), A.IsHermitian →
      ∀ (J : Finset (Fin (n+1))) (Φ : (Fin (n+1) → ℂ) → ℝ),
        (∀ g, 0≤Φ g) → Measurable Φ → (∀ i, 0≤(A i i).re) →
        (∀ x : Fin (n+1) → ℂ, c*(∑ i, ‖x i‖^2)≤phaseQuadraticEnergy A x) →
        (∀ i, (∑ k, ‖A i k‖)≤M) → (∀ k, (∑ i, ‖A i k‖)≤M) →
        (∀ i k, A i k≠0 → openBlockDistance i k≤b) →
        (∀ i g, g∈phaseGibbsDomain J → ∃ p : Fin (D+1) → ℂ,
          ∀ s∈Icc (0:ℝ) 1, vectorPolynomialEval p (s:ℂ)=(Φ (phaseScaleCoordinate i s g):ℂ)) →
        ∀ j, (∫⁻ g, phaseGibbsWeight A J κ W Φ g*ENNReal.ofReal (Real.exp (τ*W*‖g j‖^2)))≤
          K*(∫⁻ g, phaseGibbsWeight A J κ W Φ g) := by
  obtain ⟨ε,hε,hε',α,hα,hMargin⟩ := exists_phaseLocalMomentParameters hc hM b
  refine ⟨phaseLocalMomentRate c α ε,by unfold phaseLocalMomentRate; positivity,
    phaseGibbsInteractionConstant D ε,?_,?_⟩
  · unfold phaseGibbsInteractionConstant
    finiteness
  intro n W κ hW hκ A hA J Φ hΦ hMeas hDiag hCoercive hRow hCol hBand hP j
  apply lintegral_phaseGibbsWeight_exp_localSqNorm_le hε hε' hα hW hκ hc.le A hA J hΦ hMeas
    hDiag hMargin hCoercive hRow hCol hBand _ j
  intro i g hg
  obtain ⟨p,hp⟩ := hP i g hg
  have hOne : phaseScaleCoordinate i 1 g=g := by
    simp [phaseScaleCoordinate]
  refine ⟨p,?_,fun s hs ↦ hp s ⟨by linarith [hs.1],by linarith [hs.2]⟩⟩
  have h := hp 1 ⟨zero_le_one,le_rfl⟩
  simpa only [Complex.ofReal_one,hOne] using h

theorem lintegral_scaledLocalPower_le_of_exp {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (F : X → ℝ≥0∞) {G : X → ℝ} (hG : ∀ x, 0≤G x)
    {τ : ℝ} (hτ : 0<τ) {K : ℝ≥0∞}
    (hE : (∫⁻ x, F x*ENNReal.ofReal (Real.exp (τ*G x)) ∂μ)≤K*(∫⁻ x, F x ∂μ))
    (k : ℕ) :
    (∫⁻ x, F x*ENNReal.ofReal ((G x)^k) ∂μ)≤
      (ENNReal.ofReal ((k.factorial:ℝ)/τ^k)*K)*(∫⁻ x, F x ∂μ) := by
  let B := ENNReal.ofReal ((k.factorial:ℝ)/τ^k)
  have hPt (x : X) : ENNReal.ofReal ((G x)^k)≤B*ENNReal.ofReal (Real.exp (τ*G x)) := by
    rw [← ENNReal.ofReal_mul (by positivity : 0≤(k.factorial:ℝ)/τ^k)]
    apply ENNReal.ofReal_le_ofReal
    have h := Real.pow_div_factorial_le_exp (τ*G x) (mul_nonneg hτ.le (hG x)) k
    have h₁ := (div_le_iff₀ (show 0<(k.factorial:ℝ) by positivity)).mp h
    rw [mul_pow] at h₁
    have hτ' : 0<τ^k := pow_pos hτ _
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hτ').mpr
    linear_combination h₁
  calc
    _ ≤ ∫⁻ x, B*(F x*ENNReal.ofReal (Real.exp (τ*G x))) ∂μ := by
      apply lintegral_mono
      intro x
      exact (mul_le_mul_of_nonneg_left (hPt x) zero_le).trans_eq (by ring)
    _ = B*(∫⁻ x, F x*ENNReal.ofReal (Real.exp (τ*G x)) ∂μ) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := (mul_le_mul_of_nonneg_left hE zero_le).trans_eq (mul_assoc _ _ _).symm

end NHBandPoisson
