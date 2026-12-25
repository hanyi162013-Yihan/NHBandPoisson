module

public import NHBandPoisson.CrossoverSpatialDividedNormalization
public import NHBandPoisson.CrossoverPositiveFrameContiguity

/-! The calibrated divided spectral prefactor stays bounded after
division by the microscopic scale at positive finite aspect ratio. -/

@[expose] public noncomputable section

open Filter Set
open scoped ENNReal Topology

namespace NHBandPoisson

private theorem positiveRatio_le_exp_of_abs_log {x y e : ℝ}
    (hx : 0 < x) (hy : 0 < y) (h : |Real.log (y/x)| ≤ e) :
    x/y ≤ Real.exp e := by
  rw [← Real.exp_log (div_pos hx hy)]
  apply Real.exp_le_exp.mpr
  rw [Real.log_div hx.ne' hy.ne']
  rw [Real.log_div hy.ne' hx.ne'] at h
  have hlow := (abs_le.mp h).1
  linarith

set_option maxHeartbeats 10000000 in
theorem crossoverSpatialCenteredDividedPrefactor_div_scale_le (k l p : ℕ) (hp : k+1 ≤ p) :
    let r := k+1
    let W := r+p
    let N := W*(l+1)
    let C := 12*(r:ℝ)*((r:ℝ)^2+1)+2*(r:ℝ)^3
    crossoverSpatialCenteredDividedPrefactor k l p / ginibreMicroscopicDividedScale r N ≤
      Real.exp (C * ((l+1:ℝ)/(W:ℝ))) * (ginibreFrameTrueTangentMeasure k l W 0 univ).toReal := by
  intro r W N C
  let G := ginibreFlatPositiveFrameGaussianVolume r (l+1) W
  let T := (ginibreFlatPositiveFramePartition (k:=r) (n:=l) W).toReal
  let D := ginibreDenseMoment (p*(l+1)) r N
  let M := ginibreDenseMoment (N-r) r N
  let A := ginibreFlatCompactGaussianPrefactor p (l+1) r
  let U := (ginibreFlatCompactNormalization (l+1) r p).re
  let B := (r:ℝ)*((r:ℝ)^2+1)
  let H := (l+1:ℝ)/(W:ℝ)
  let S := ginibreMicroscopicDividedScale r N
  let P := (ginibreFrameTrueTangentMeasure k l W 0 univ).toReal
  have hP₀ : 0 < p := by omega
  have hW : 0 < W := by unfold W r; omega
  have hWa : 2*r ≤ W := by unfold W r; omega
  have hWr : (0:ℝ) < W := Nat.cast_pos.mpr hW
  have hN : 0 < N := Nat.mul_pos hW (Nat.succ_pos _)
  have hS : 0 < S := ginibreMicroscopicDividedScale_pos _ hN
  have hG : 0 < G := ginibreFlatPositiveFrameGaussianVolume_pos _ (Nat.succ_pos _) hW
  have hT : 0 < T := by
    have h := ginibreFlatPositiveFramePartition_toReal_mul_wishartRatio r l p
    dsimp only at h
    have hProd : 0 < T *
        ((complexWishartDensityConstant r p)^(l+1) *
          (complexWishartDensityConstant r (N-r))⁻¹).toReal := by rw [h]; positivity
    exact pos_of_mul_pos_left hProd ENNReal.toReal_nonneg
  have hF : G/T ≤ Real.exp (10*B*H) := by
    apply positiveRatio_le_exp_of_abs_log hG hT
    have he := abs_log_ginibreFlatPositiveFramePartition_sub_gaussianLog (n:=l) hP₀ hp
    rw [← log_ginibreFlatPositiveFrameGaussianVolume r (Nat.succ_pos l) hW] at he
    change |Real.log T - Real.log G| ≤ _ at he
    rw [Real.log_div hT.ne' hG.ne']
    convert he using 1 <;> unfold B H W r <;> ring
  have hD : 0 < D := ginibreDenseMoment_pos _ _ hN
  have hM : 0 < M := ginibreDenseMoment_pos _ _ hN
  have hDM : D/M ≤ Real.exp (2*(r:ℝ)^3*H) := by
    apply positiveRatio_le_exp_of_abs_log hD hM
    have he := abs_log_ginibreDenseMoment_ring_calibration hW (Nat.succ_pos l) hWa
    have hwp : W-r=p := by unfold W; omega
    rw [hwp] at he
    change |Real.log (M/D)| ≤ _ at he
    convert he using 1 <;> unfold H <;> push_cast <;> ring
  obtain ⟨e,he,hNorm⟩ := exists_ginibreFlatCompactNormalization_error p l r hP₀
  have hU : U = A*Real.exp e := congrArg Complex.re hNorm
  have hA : 0 < A := by
    unfold A ginibreFlatCompactGaussianPrefactor ginibreFlatCompactVolumeConstant
    positivity
  have hA₁ : A/U ≤ Real.exp (2*B*H) := by
    rw [hU,div_mul_eq_div_div,div_self hA.ne',one_div,← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    have hWp : (W:ℝ) ≤ 2*(p:ℝ) := by exact_mod_cast (show W ≤ 2*p by unfold W r; omega)
    have hRatio : (l+1:ℝ)/(p:ℝ) ≤ 2*H := by
      unfold H
      rw [div_le_iff₀ (Nat.cast_pos.mpr hP₀), ← mul_div_assoc, mul_comm _ (p:ℝ), ← mul_div_assoc,
        le_div_iff₀ hWr]
      nlinarith [mul_le_mul_of_nonneg_left hWp (show 0 ≤ (l+1:ℝ) by positivity)]
    have he' : |e|≤B*((l+1:ℝ)/(p:ℝ)) := by
      convert he using 1 <;> unfold B <;> push_cast <;> ring
    have hSum := (neg_le_abs e).trans (he'.trans (mul_le_mul_of_nonneg_left hRatio (by unfold B; positivity)))
    linarith
  have hU₀ : 0 < U := hU ▸ mul_pos hA (Real.exp_pos e)
  have hEq : crossoverSpatialCenteredDividedPrefactor k l p = S*((G/T)*(D/M))*(A/U)*P :=
    crossoverSpatialCenteredDividedPrefactor_eq_calibrated k l p hP₀
  rw [hEq]
  have hCancel : S*((G/T)*(D/M))*(A/U)*P/S = (G/T)*(D/M)*(A/U)*P := by
    field_simp [hS.ne']
  rw [hCancel]
  refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
  calc
    _ ≤ (Real.exp (10*B*H)*Real.exp (2*(r:ℝ)^3*H))*Real.exp (2*B*H) :=
      mul_le_mul (mul_le_mul hF hDM (div_nonneg hD.le hM.le) (Real.exp_pos _).le)
        hA₁ (div_nonneg hA.le hU₀.le) (by positivity)
    _ = _ := by
      rw [← Real.exp_add,← Real.exp_add]
      congr 1
      unfold C B H
      ring

set_option maxHeartbeats 8500000 in
theorem eventually_crossoverSpatialCenteredDividedPrefactor_div_scale_le
    (k : ℕ) (l p : ℕ → ℕ) {γ : ℝ} (hγ : 0 < γ)
    (hl : Tendsto l atTop atTop) (hp : Tendsto p atTop atTop)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(((k+1)+p n:ℕ):ℝ)) atTop (𝓝 γ)) :
    ∃ M > (0:ℝ), ∀ᶠ n in atTop,
      let N := ((k+1)+p n)*(l n+1)
      crossoverSpatialCenteredDividedPrefactor k (l n) (p n) / ginibreMicroscopicDividedScale (k+1) N ≤ M := by
  let W n := (k+1)+p n
  let r := k+1
  let C := 12*(r:ℝ)*((r:ℝ)^2+1)+2*(r:ℝ)^3
  have hC : 0 ≤ C := by unfold C; positivity
  have hW : ∀ n, 0 < W n := by intro n; unfold W; omega
  have hW₁ : Tendsto W atTop atTop := tendsto_atTop_mono (fun n ↦ Nat.le_add_left (p n) (k+1)) hp
  have hWidth : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hW₁
  obtain ⟨b,hb,hMass⟩ := exists_tendsto_ginibreFrameTrueTangentMeasure_univ k
    (fun _ ↦ 0) (q₀:=0) (δ:=1) le_rfl zero_lt_one le_rfl (fun _ ↦ le_rfl)
    (fun _ ↦ by norm_num) tendsto_const_nhds l W hl hW hWidth hγ hRatio
  have hBnd := hMass.eventually_le_const
    ((ENNReal.ofReal_lt_ofReal_iff (show 0 < b+1 by linarith)).mpr (by linarith : b < b+1))
  have hAsp := hRatio.eventually_le_const (show γ < γ+1 by linarith)
  have hLarge := hp.eventually_ge_atTop (k+1)
  refine ⟨Real.exp (C*(γ+1))*(b+1),by positivity,?_⟩
  filter_upwards [hBnd,hAsp,hLarge] with n hmn han hpn
  refine (crossoverSpatialCenteredDividedPrefactor_div_scale_le k (l n) (p n) hpn).trans ?_
  have hMreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmn
  rw [ENNReal.toReal_ofReal (show 0 ≤ b+1 by linarith)] at hMreal
  exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left han hC)) hMreal
    ENNReal.toReal_nonneg (Real.exp_pos _).le

end NHBandPoisson
