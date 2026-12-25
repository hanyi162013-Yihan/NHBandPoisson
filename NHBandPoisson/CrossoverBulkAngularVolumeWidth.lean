module

public import NHBandPoisson.CrossoverBulkRetainedPrefactor

/-! At bounded aspect ratio the angular volumes at the full width and
at the width of the ordinary angular power differ by a bounded factor. -/

@[expose] public noncomputable section

open scoped ENNReal

namespace NHBandPoisson

set_option maxHeartbeats 4200000 in
theorem ginibreAngularGaussianVolume_minorWidth_le (k l n : ℕ) {δ q H : ℝ}
    (hδ : 0<δ) (hδ₁ : δ≤1) (hq : 0≤q) (hBulk : q≤1-δ) (hH : 0≤H)
    (hn : k+1≤n) (hAspect : (l+1:ℝ)≤H*((k+1+n:ℕ):ℝ)) :
    ginibreAngularGaussianVolume (k+1) l q (n:ℝ) ≤
      Real.exp ((k+1:ℝ)^3*H)*ginibreAngularGaussianVolume (k+1) l q (k+1+n:ℕ) := by
  let W := k+1+n
  let e := ((k+1:ℕ):ℝ)^2/2
  let V (w : ℝ) := ginibreAngularGaussianVolume (k+1) l q w
  have hn' : 0<(n:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.succ_pos k) hn)
  have hW : 0<(W:ℝ) := by unfold W; positivity
  have hD := ginibreTangentFourierDeterminant_pos hq hδ hδ₁ hBulk l
  have hFlat : 0<ginibreFlatCompactVolumeConstant (k+1) := Real.exp_pos _
  have hV : 0<V W := by
    unfold V ginibreAngularGaussianVolume
    rw [re_det_ginibreAngularHessianNonconstant_eq_tangentFourierDeterminant]
    positivity
  have hr := ginibreAngularGaussianVolume_ratio_eq_center (k+1) l (w:=(n:ℝ)) (v:=(W:ℝ)) hD
  rw [ginibreCenteredAngularGaussianVolume_ratio k l hW hn'] at hr
  change V n/V W=Real.exp (-e*(l:ℝ)*Real.log ((n:ℝ)/W)) at hr
  rw [Real.log_div hn'.ne' hW.ne',
    show -e*(l:ℝ)*(Real.log (n:ℝ)-Real.log W)=
      e*(l:ℝ)*(Real.log W-Real.log n) by ring,
    ← Real.log_div hW.ne' hn'.ne'] at hr
  change V n≤Real.exp ((k+1:ℝ)^3*H)*V W
  apply (div_le_iff₀ hV).mp
  rw [hr]
  apply Real.exp_le_exp.mpr
  have hLog := Real.log_le_sub_one_of_pos (div_pos hW hn')
  have hRel : (W:ℝ)/n-1=(k+1:ℝ)/n := by
    unfold W
    push_cast
    field_simp [hn'.ne']
    ring
  rw [hRel] at hLog
  have hW₂ : (W:ℝ)≤2*n := by
    have h := (Nat.cast_le (α:=ℝ)).mpr hn
    unfold W
    push_cast at h ⊢
    linarith only [h]
  have hL : (l:ℝ)≤2*H*n := by
    have h := mul_le_mul_of_nonneg_left hW₂ hH
    change (l+1:ℝ)≤H*(W:ℝ) at hAspect
    linarith only [hAspect,h]
  have hScale : (l:ℝ)/n≤2*H := (div_le_iff₀ hn').mpr hL
  calc
    _ ≤ e*(l:ℝ)*((k+1:ℝ)/n) :=
      mul_le_mul_of_nonneg_left hLog (by unfold e; positivity)
    _ = (e*(k+1:ℝ))*((l:ℝ)/n) := by ring
    _ ≤ (e*(k+1:ℝ))*(2*H) := mul_le_mul_of_nonneg_left hScale (by unfold e; positivity)
    _ = _ := by unfold e; push_cast; ring

end NHBandPoisson
