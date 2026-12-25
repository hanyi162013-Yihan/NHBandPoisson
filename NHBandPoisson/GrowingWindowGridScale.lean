module

public import NHBandPoisson.PoissonGrowingWindowScale

/-! A grid of square-root resolution makes both the frontier-layer
area and the displacement contribution small in a growing square. -/

@[expose] public section

namespace NHBandPoisson

theorem exists_gridResolution_le_sqrt_size {N : ℕ} (hN : 1≤N) :
    ∃ m : ℕ,0<m ∧ m≤N ∧ (m:ℝ)/(N:ℝ)≤2*(Real.sqrt (N:ℝ))⁻¹ ∧
      (m:ℝ)⁻¹≤(Real.sqrt (N:ℝ))⁻¹ := by
  let a := Real.sqrt (N:ℝ)
  let m := ⌈a⌉₊
  have hN₁ : (1:ℝ)≤N := by exact_mod_cast hN
  have hN₀ := zero_lt_one.trans_le hN₁
  have ha₁ : 1≤a := Real.one_le_sqrt.mpr hN₁
  have ha := zero_lt_one.trans_le ha₁
  have haM : a≤(m:ℝ) := Nat.le_ceil a
  have hm : 0<m := by exact_mod_cast ha.trans_le haM
  have hmN : m≤N := Nat.ceil_le.mpr (Real.sqrt_le_self_iff.mpr (.inr hN₁))
  have hm₂ : (m:ℝ)≤2*a := (Nat.ceil_lt_add_one ha.le).le.trans (by linarith only [ha₁])
  refine ⟨m,hm,hmN,?_,inv_anti₀ ha haM⟩
  calc
    _≤(2*a)/(N:ℝ) := div_le_div_of_nonneg_right hm₂ hN₀.le
    _=2*a⁻¹ := by
      rw [← show a^2=(N:ℝ) from Real.sq_sqrt hN₀.le]
      field_simp [ha.ne']

theorem sqrt_size_inv_le_poissonBandwidthRatio {W N : ℕ} (hW : 1≤W)
    (hLog : 1≤Real.log (N:ℝ)) : (Real.sqrt (N:ℝ))⁻¹≤poissonBandwidthRatio W N := by
  unfold poissonBandwidthRatio
  rw [← one_div]
  have hWr : (1:ℝ)≤W := by exact_mod_cast hW
  exact div_le_div_of_nonneg_right
    (one_le_mul_of_one_le_of_one_le hWr (Real.one_le_rpow hLog (by norm_num))) (Real.sqrt_nonneg _)

theorem one_add_radius_pow_four_mul_poissonBandwidthRatio_le_observationScale
    {W N : ℕ} (hN : 1≤N) {R : ℝ} (hR : 0≤R) (hSmall : poissonObservationErrorScale W N R≤1) :
    (1+R)^4*poissonBandwidthRatio W N≤poissonObservationErrorScale W N R := by
  let β := poissonBandwidthRatio W N
  let γ := Real.sqrt (Real.sqrt β)
  let M := 1+R
  let θ := poissonObservationErrorScale W N R
  have hβ : 0≤β := poissonBandwidthRatio_nonneg W hN
  have hγ : 0≤γ := Real.sqrt_nonneg _
  have hM₁ : 1≤M := by unfold M; linarith
  have hM₀ : 0≤M := zero_le_one.trans hM₁
  have hMScale : M≤M^2*Real.sqrt M :=
    ((le_mul_of_one_le_right hM₀ hM₁).trans_eq (by ring)).trans
      (le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_sqrt.mpr hM₁))
  have hMγ : M*γ≤θ := mul_le_mul_of_nonneg_right hMScale hγ
  have hPow : γ^4=β := by
    unfold γ
    rw [show (4:ℕ)=2*2 by norm_num,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt hβ]
  calc
    _=(M*γ)^4 := by rw [mul_pow,hPow]
    _≤θ^4 := pow_le_pow_left₀ (mul_nonneg hM₀ hγ) hMγ 4
    _≤_ := pow_le_of_le_one (poissonObservationErrorScale_nonneg W N hR) hSmall (by decide : 4≠0)

theorem exists_growingWindowGridResolution_le_observationScale {W N : ℕ}
    (hW : 1≤W) (hN : 1≤N) (hLog : 1≤Real.log (N:ℝ)) {R : ℝ} (hR : 0≤R)
    (hSmall : poissonObservationErrorScale W N (2*R+1)≤1) :
    let θ := poissonObservationErrorScale W N (2*R+1)
    ∃ m : ℕ,0<m ∧ m≤N ∧ (1+R)*((m:ℝ)/(N:ℝ))≤2*θ ∧ R^3/(m:ℝ)≤θ := by
  intro θ
  let β := poissonBandwidthRatio W N
  let T := 2*R+1
  let M := 1+T
  have hT : 0≤T := by unfold T; positivity
  have hM : 1≤M := by unfold M; linarith
  have hM4 := one_add_radius_pow_four_mul_poissonBandwidthRatio_le_observationScale hN hT hSmall
  have hβ : 0≤β := poissonBandwidthRatio_nonneg W hN
  have hInv := sqrt_size_inv_le_poissonBandwidthRatio hW hLog
  have hOffset : 1+R≤M^4 := by
    have h : (1:ℕ)≤4 := by decide
    have hMono := pow_le_pow_right₀ hM h
    rw [pow_one] at hMono
    exact (show 1+R≤M by unfold M T; linarith).trans hMono
  have hRadius : R^3≤M^4 :=
    (pow_le_pow_left₀ hR (show R≤M by unfold M T; linarith) 3).trans (pow_le_pow_right₀ hM (by decide))
  obtain ⟨m,hm,hmN,hSize,hMesh⟩ := exists_gridResolution_le_sqrt_size hN
  refine ⟨m,hm,hmN,?_,?_⟩
  · calc
      _≤(1+R)*(2*(Real.sqrt (N:ℝ))⁻¹) := mul_le_mul_of_nonneg_left hSize (by positivity)
      _≤(1+R)*(2*β) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hInv (by norm_num))
        (by positivity)
      _=2*((1+R)*β) := by ring
      _≤_ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hOffset hβ).trans hM4) (by norm_num)
  · rw [div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_left (hMesh.trans hInv) (by positivity)).trans
      ((mul_le_mul_of_nonneg_right hRadius hβ).trans hM4)

end NHBandPoisson
