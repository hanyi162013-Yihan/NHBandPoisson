module

public import NHBandPoisson.PoissonBandwidthQuarterRoot

/-! The size, density, and multiple-hit errors in a growing
observation disk are controlled by a single radius-dependent scale. -/

@[expose] public section

namespace NHBandPoisson

noncomputable def poissonObservationErrorScale (W N : ℕ) (R : ℝ) : ℝ :=
  (1+R)^2*Real.sqrt (1+R)*Real.sqrt (Real.sqrt (poissonBandwidthRatio W N))

theorem poissonObservationErrorScale_nonneg (W N : ℕ) {R : ℝ} (hR : 0≤R) :
    0≤poissonObservationErrorScale W N R := by
  unfold poissonObservationErrorScale
  positivity

set_option maxHeartbeats 1500000 in
theorem poissonGrowingWindow_errors_le_observationScale
    {c R : ℝ} (hc : 0<c) (hR : 0≤R) {W N : ℕ} (hW : 1≤W) (hN : 4≤N)
    (hLog : 1≤Real.log (N:ℝ)) :
    let β := poissonBandwidthRatio W N
    let q := (W:ℝ)*(poissonPathBlocks N:ℝ)/(N:ℝ)
    let χ := Real.sqrt ((R/Real.sqrt c)*(Real.sqrt (2*q)*Real.log (2*(N:ℝ))))
    let θ := poissonObservationErrorScale W N R
    θ≤1 →
      R*Real.sqrt (q/c)≤Real.sqrt (2/c)*θ ∧
      (1+R)*Real.sqrt β≤θ ∧ R^4*q≤2*θ ∧
      R^2*χ≤2*Real.sqrt (1/Real.sqrt c)*θ ∧
      R^2*(1+R)*Real.sqrt β≤θ := by
  intro β q χ θ hθ
  let M := 1+R
  let γ := Real.sqrt (Real.sqrt β)
  have hM₁ : 1≤M := by unfold M; linarith
  have hM₀ : 0≤M := zero_le_one.trans hM₁
  have hRM : R≤M := by unfold M; linarith
  have hγ₀ : 0≤γ := Real.sqrt_nonneg _
  have hβ₀ : 0≤β := poissonBandwidthRatio_nonneg W (by omega)
  have hθ₀ : 0≤θ := poissonObservationErrorScale_nonneg W N hR
  have hMsqrt : 1≤Real.sqrt M := Real.one_le_sqrt.mpr hM₁
  have hM_sq : M≤M^2 := (le_mul_of_one_le_right hM₀ hM₁).trans_eq (by ring)
  have hMScale : M≤M^2*Real.sqrt M :=
    hM_sq.trans (le_mul_of_one_le_right (sq_nonneg _) hMsqrt)
  have hMγ : M*γ≤θ := mul_le_mul_of_nonneg_right hMScale hγ₀
  have hγθ : γ≤θ := (le_mul_of_one_le_left hγ₀ hM₁).trans hMγ
  have hγ₁ : γ≤1 := hγθ.trans hθ
  have hSq : γ^2=Real.sqrt β := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hPow : γ^4=β := by rw [show (4:ℕ)=2*2 by norm_num,pow_mul,hSq,Real.sq_sqrt hβ₀]
  have hβS : Real.sqrt β≤γ := by
    rw [← hSq,pow_two]
    exact mul_le_of_le_one_right hγ₀ hγ₁
  have hDensity : (1+R)*Real.sqrt β≤θ := (mul_le_mul_of_nonneg_left hβS hM₀).trans hMγ
  obtain ⟨_,hq,hχ,_⟩ := poissonPathErrors_le_bandwidthRatio (a:=1) zero_le_one hc hR hW hN hLog
  have hSqrtQ : Real.sqrt (q/c)≤Real.sqrt (2/c)*Real.sqrt β := by
    calc
      _≤Real.sqrt ((2*β)/c) := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hq hc.le)
      _=_ := by rw [show (2*β)/c=(2/c)*β by ring,Real.sqrt_mul (by positivity : 0≤2/c)]
  have hGeo : R*Real.sqrt (q/c)≤Real.sqrt (2/c)*θ := by
    calc
      _≤R*(Real.sqrt (2/c)*Real.sqrt β) := mul_le_mul_of_nonneg_left hSqrtQ hR
      _=Real.sqrt (2/c)*(R*Real.sqrt β) := by ring
      _≤Real.sqrt (2/c)*θ := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right hRM (Real.sqrt_nonneg _)).trans hDensity) (Real.sqrt_nonneg _)
  have hRγ : R*γ≤θ := (mul_le_mul_of_nonneg_right hRM hγ₀).trans hMγ
  have hFirst : R^4*q≤2*θ := by
    calc
      _≤R^4*(2*β) := mul_le_mul_of_nonneg_left hq (by positivity)
      _=2*(R*γ)^4 := by rw [← hPow]; ring
      _≤2*θ^4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hR hγ₀) hRγ 4) (by norm_num)
      _≤_ := mul_le_mul_of_nonneg_left (pow_le_of_le_one hθ₀ hθ (by decide : 4≠0)) (by norm_num)
  have hRχ : R^2*χ≤2*Real.sqrt (1/Real.sqrt c)*θ := by
    have hProd : R^2*Real.sqrt R≤M^2*Real.sqrt M :=
      mul_le_mul (pow_le_pow_left₀ hR hRM 2) (Real.sqrt_le_sqrt hRM) (Real.sqrt_nonneg _) (sq_nonneg _)
    calc
      _≤R^2*(2*Real.sqrt (R/Real.sqrt c)*γ) := mul_le_mul_of_nonneg_left hχ (sq_nonneg _)
      _=(2*Real.sqrt (1/Real.sqrt c))*(R^2*Real.sqrt R*γ) := by
        rw [show R/Real.sqrt c=R*(1/Real.sqrt c) by ring,Real.sqrt_mul hR]
        ring
      _≤_ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hProd hγ₀) (by positivity)
  have hIntensity : R^2*(1+R)*Real.sqrt β≤θ := by
    have hRPow : R^2≤M^4 := (pow_le_pow_left₀ hR (hRM.trans hM_sq) 2).trans_eq (by ring)
    calc
      _≤(M^4*M)*Real.sqrt β := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hRPow hM₀) (Real.sqrt_nonneg _)
      _=θ^2 := by
        change (M^4*M)*Real.sqrt β=(M^2*Real.sqrt M*γ)^2
        rw [mul_pow,mul_pow,Real.sq_sqrt hM₀,hSq]
        ring
      _≤_ := pow_le_of_le_one hθ₀ hθ (by decide : 2≠0)
  exact ⟨hGeo,hDensity,hFirst,hRχ,hIntensity⟩

theorem poissonObservationErrorScale_eq_rpow {W N : ℕ} (hN : 1≤N) {R : ℝ} (hR : 0≤R) :
    poissonObservationErrorScale W N R=(1+R)^(5/2:ℝ)*poissonBandwidthRatio W N^(1/4:ℝ) := by
  unfold poissonObservationErrorScale
  rw [sqrt_sqrt_eq_rpow_quarter (poissonBandwidthRatio_nonneg W hN)]
  congr 1
  rw [← Real.rpow_natCast (1+R) 2,Real.sqrt_eq_rpow,← Real.rpow_add (by positivity)]
  norm_num

theorem radiusSq_mul_poissonBandwidthRatio_le_observationScale {W N : ℕ} (hN : 1≤N)
    {R : ℝ} (hR : 0≤R) (hSmall : poissonObservationErrorScale W N R≤1) :
    R^2*poissonBandwidthRatio W N≤poissonObservationErrorScale W N R := by
  let β := poissonBandwidthRatio W N
  let γ := Real.sqrt (Real.sqrt β)
  let M := 1+R
  have hβ₀ : 0≤β := poissonBandwidthRatio_nonneg W hN
  have hγ₀ : 0≤γ := Real.sqrt_nonneg _
  have hM₁ : 1≤M := by unfold M; linarith
  have hMs : 1≤Real.sqrt M := Real.one_le_sqrt.mpr hM₁
  have hScale : 1≤M^2*Real.sqrt M := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hM₁) hMs
  have hγ₁ : γ≤1 := (le_mul_of_one_le_left hγ₀ hScale).trans hSmall
  have hPow : γ^4=β := by
    unfold γ
    rw [show (4:ℕ)=2*2 by norm_num,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt hβ₀]
  have hRle : R≤M := by unfold M; linarith
  have hβγ : β≤γ := by
    rw [← hPow]
    exact pow_le_of_le_one hγ₀ hγ₁ (by decide : 4≠0)
  calc
    _≤R^2*γ := mul_le_mul_of_nonneg_left hβγ (sq_nonneg _)
    _≤M^2*γ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR hRle 2) hγ₀
    _≤(M^2*Real.sqrt M)*γ :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (sq_nonneg _) hMs) hγ₀
    _=_ := rfl

end NHBandPoisson
