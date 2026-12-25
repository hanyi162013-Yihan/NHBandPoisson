module

public import NHBandPoisson.GrowingDensityMomentScales

/-! The finite-window mean and second-moment errors have the
`W⁻¹/⁴⁰` rate under the preceding v64 bounds. -/

@[expose] public noncomputable section

namespace NHBandPoisson

private theorem growingDensityMoment_width_power_le {W a b p : ℝ}
    (hW : 1≤W) (ha : 0≤a) (hb : 0≤b) (hp : 2≤p) :
    (a*W+b)*W^(-p)≤(a+b)*W^(-(1/40:ℝ)) := by
  have hw : 0<W := zero_lt_one.trans_le hW
  have h1 : W*W^(-p)=W^(1-p) := by
    calc
      _ = W^(1:ℝ)*W^(-p) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hw,sub_eq_add_neg]
  calc
    _ = a*W^(1-p)+b*W^(-p) := by
      rw [← h1]
      ring
    _ ≤ a*W^(-(1/40:ℝ))+b*W^(-(1/40:ℝ)) :=
      add_le_add (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hW (by linarith)) ha)
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hW (by linarith)) hb)
    _ = _ := by ring

/-- The clipped moment errors are controlled by the tail, the frozen
prefactor error and the logarithmic amount of padding on each window. -/
theorem growingDensityClippedMoment_errorBudgets_le
    {δ W K C A B A₀ M σ L t : ℝ} {mCov mMean : ℕ}
    (hδ : 0<δ) (hδ₁ : δ≤1) (hW : 1≤W) (hK : 0≤K) (hC : 0≤C) (hA : 0≤A)
    (hA₀ : 0≤A₀) (hB : 0≤B) (hM : 0≤M) (hL : 0≤L)
    (hAW : A≤A₀*W) (ht : t≤L*W^(-(6:ℝ))) (hσ : σ≤L*W^(-(1/40:ℝ)))
    (hCovPad : 6*Real.log (2*W)/δ≤(mCov:ℝ)) (hMeanPad : 6*Real.log (2*W)/δ≤(mMean:ℝ)) :
    let η := K*Real.sqrt (Real.log (2*W)/W)
    let S := 2*((2:ℝ)^(1/8:ℝ))*K
    let p := W^(-(1/40:ℝ))
    let εCov := (72/δ^2)*(W*C*η^3+B*η+(W*6*2+1+2*A)*t+
      (1+(2/3)*W*(2:ℝ)^2)*(1-δ/2)^mCov)
    let εMean := (72/δ^2)*(W*C*η^3+σ+(W*6+(A+M))*t+εCov/9+
      ((2/3)*W*2+M)*(1-δ/2)^mMean)
    let Ccov := (72/δ^2)*(C*S^3+B*S+(13+2*A₀)*L+11/3)
    let Cmean := (72/δ^2)*(C*S^3+L+(6+A₀+M)*L+Ccov/9+4/3+M)
    εCov≤Ccov*p ∧ εMean≤Cmean*p := by
  intro η S p εCov εMean Ccov Cmean
  have hw : 0<W := zero_lt_one.trans_le hW
  obtain ⟨_,hEta,hCube⟩ := growingDensityMoment_box_scale hW hK
  have hCube' : W*C*η^3≤(C*S^3)*p := by
    have h : W*η^3≤S^3*p := hCube
    simpa only [← mul_assoc,mul_left_comm C W] using mul_le_mul_of_nonneg_left h hC
  have hEta' : B*η≤(B*S)*p := by
    have h : η≤S*p := hEta
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h hB
  have hCovTail : (W*6*2+1+2*A)*t≤(13+2*A₀)*L*p := by
    refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans ?_
    have h : W*6*2+1+2*A≤(12+2*A₀)*W+1 := by linarith
    refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
    have hs := growingDensityMoment_width_power_le hW
      (show 0≤12+2*A₀ by positivity) zero_le_one (by norm_num : (2:ℝ)≤6)
    calc
      _ = L*(((12+2*A₀)*W+1)*W^(-(6:ℝ))) := by ring
      _ ≤ L*((12+2*A₀+1)*p) := mul_le_mul_of_nonneg_left hs hL
      _ = _ := by ring
  have hMeanTail : (W*6+(A+M))*t≤(6+A₀+M)*L*p := by
    refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans ?_
    have h : W*6+(A+M)≤(6+A₀)*W+M := by linarith
    refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
    have hs := growingDensityMoment_width_power_le hW
      (show 0≤6+A₀ by positivity) hM (by norm_num : (2:ℝ)≤6)
    calc
      _ = L*(((6+A₀)*W+M)*W^(-(6:ℝ))) := by ring
      _ ≤ L*((6+A₀+M)*p) := mul_le_mul_of_nonneg_left hs hL
      _ = _ := by ring
  have hCovTail' : (1+(2/3)*W*(2:ℝ)^2)*(1-δ/2)^mCov≤(11/3)*p := by
    have h := growingDensityMoment_padding_scale hW hδ hδ₁ hCovPad
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
    rw [show 1+(2/3)*W*(2:ℝ)^2=(8/3)*W+1 by ring]
    exact (growingDensityMoment_width_power_le hW
      (by norm_num : (0:ℝ)≤8/3) zero_le_one (by norm_num : (2:ℝ)≤3)).trans_eq
      (by ring)
  have hMeanTail' : ((2/3)*W*2+M)*(1-δ/2)^mMean≤(4/3+M)*p := by
    have h := growingDensityMoment_padding_scale hW hδ hδ₁ hMeanPad
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
    rw [show (2/3)*W*2+M=(4/3)*W+M by ring]
    exact growingDensityMoment_width_power_le hW (by norm_num : (0:ℝ)≤4/3) hM
      (by norm_num : (2:ℝ)≤3)
  have hCov : εCov≤Ccov*p := by
    unfold εCov Ccov
    exact (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (add_le_add hCube' hEta') hCovTail) hCovTail') (by positivity)).trans_eq
      (by ring)
  refine ⟨hCov,?_⟩
  unfold εMean Cmean
  exact (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (add_le_add (add_le_add hCube' hσ) hMeanTail)
      (div_le_div_of_nonneg_right hCov (by norm_num))) hMeanTail') (by positivity)).trans_eq
    (by ring)

end NHBandPoisson
