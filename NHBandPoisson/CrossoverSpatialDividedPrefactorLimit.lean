module

public import NHBandPoisson.CrossoverSpatialCalibratedResponseLimit

/-! Cancellation of the finite factorial moments in the centered
microscopic spectral coefficient. -/

@[expose] public noncomputable section

open Filter Set
open scoped ENNReal Topology BigOperators

namespace NHBandPoisson

private theorem log_spatialSquareWishartConstant (r : ℕ) :
    Real.log (complexWishartSquareDensityConstant r).toReal =
      -(r:ℝ)*((r:ℝ)-1)/2*Real.log Real.pi-ginibreFlatLogFactorialConstant r := by
  induction r with
  | zero => simp [complexWishartSquareDensityConstant,ginibreFlatLogFactorialConstant]
  | succ r ih =>
    have hR : 0 < (complexWishartSquareDensityConstant r).toReal :=
      ENNReal.toReal_pos (complexWishartSquareDensityConstant_ne_zero r)
        (complexWishartSquareDensityConstant_ne_top r)
    rw [complexWishartSquareDensityConstant,ENNReal.toReal_mul,ENNReal.toReal_mul,
      ENNReal.toReal_inv,ENNReal.toReal_natCast,ENNReal.toReal_ofReal (by positivity),
      Real.log_mul (by positivity) hR.ne',Real.log_mul (by positivity) (by positivity),
      Real.log_inv,Real.log_pow,Real.log_inv,ih,Nat.cast_succ]
    unfold ginibreFlatLogFactorialConstant
    rw [Finset.sum_range_succ]
    ring

private theorem toReal_spatialWishartConstant_eq_factorialMoment (r n : ℕ) :
    (complexWishartDensityConstant r n).toReal =
      (complexWishartSquareDensityConstant r).toReal / ginibreFlatFactorialMoment n r := by
  unfold complexWishartDensityConstant complexWishartDeterminantTiltMass ginibreFlatFactorialMoment
  rw [ENNReal.toReal_div,ENNReal.toReal_prod]
  simp only [ENNReal.toReal_div,ENNReal.toReal_natCast,add_comm n]

set_option maxHeartbeats 10000000 in
theorem crossoverSpatialCenteredDividedPrefactor_div_scale_eq (k l p : ℕ) (hp : 0 < p) :
    let r := k+1
    let W := r+p
    let N := W*(l+1)
    crossoverSpatialCenteredDividedPrefactor k l p / ginibreMicroscopicDividedScale r N =
      Real.exp (((r:ℝ)^2/2)*(l:ℝ)*Real.log ((W:ℝ)/(p:ℝ))) *
        (ginibreFrameTrueTangentMeasure k l W 0 univ).toReal := by
  intro r W N
  let L := l+1
  let G := ginibreFlatPositiveFrameGaussianVolume r L W
  let T := (ginibreFlatPositiveFramePartition (k:=r) (n:=l) W).toReal
  let D := ginibreDenseMoment (p*L) r N
  let M := ginibreDenseMoment (N-r) r N
  let A := ginibreFlatCompactGaussianPrefactor p L r
  let U := (ginibreFlatCompactNormalization L r p).re
  let b := (complexWishartSquareDensityConstant r).toReal
  let F := fun s ↦ ginibreFlatFactorialMoment s r
  let P := (ginibreFrameTrueTangentMeasure k l W 0 univ).toReal
  let S := ginibreMicroscopicDividedScale r N
  have hW : 0 < W := by unfold W r; omega
  have hL : 0 < L := Nat.succ_pos _
  have hN : 0 < N := Nat.mul_pos hW hL
  have hWr : (0:ℝ) < W := Nat.cast_pos.mpr hW
  have hLr : (0:ℝ) < L := Nat.cast_pos.mpr hL
  have hNr : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hpr : (0:ℝ) < p := Nat.cast_pos.mpr hp
  have hS : 0 < S := ginibreMicroscopicDividedScale_pos _ hN
  have hG : 0 < G := ginibreFlatPositiveFrameGaussianVolume_pos _ hL hW
  have hD : 0 < D := ginibreDenseMoment_pos _ _ hN
  have hM : 0 < M := ginibreDenseMoment_pos _ _ hN
  have hA : 0 < A := by unfold A ginibreFlatCompactGaussianPrefactor ginibreFlatCompactVolumeConstant; positivity
  have hF (s : ℕ) : 0 < F s := ginibreFlatFactorialMoment_pos s r
  have hb : 0 < b := ENNReal.toReal_pos (complexWishartSquareDensityConstant_ne_zero r)
    (complexWishartSquareDensityConstant_ne_top r)
  have hTform : T = (L:ℝ)^(r*N)*((b/F p)⁻¹)^L*(b/F (N-r)) := by
    unfold T
    rw [ginibreFlatPositiveFramePartition_eq_wishartRatio]
    simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_inv,
      toReal_spatialWishartConstant_eq_factorialMoment]
    have hOf : (ENNReal.ofReal ((l+1:ℝ)^(r*N))).toReal = (l+1:ℝ)^(r*N) :=
      ENNReal.toReal_ofReal (by positivity)
    change (ENNReal.ofReal ((l+1:ℝ)^(r*N))).toReal*((b/F p)⁻¹)^L*(b/F (N-r)) = _
    rw [hOf]
    simp only [L,Nat.cast_add,Nat.cast_one]
  have hT : 0 < T := by
    rw [hTform]
    exact mul_pos (mul_pos (pow_pos hLr _) (pow_pos (inv_pos.mpr (div_pos hb (hF p))) _))
      (div_pos hb (hF (N-r)))
  have hUform : U = F (p*L)/((L:ℝ)^(r*p*L)*(F p)^L) := by
    unfold U
    rw [ginibreFlatCompactNormalization_eq_factorialRatio,Complex.ofReal_re]
    rfl
  have hU : 0 < U := by
    rw [hUform]
    exact div_pos (hF (p*L)) (mul_pos (pow_pos hLr _) (pow_pos (hF p) _))
  have hTlog : Real.log T = (r:ℝ)*(N:ℝ)*Real.log L+
      (1-(L:ℝ))*Real.log b+(L:ℝ)*Real.log (F p)-Real.log (F (N-r)) := by
    have hB : 0 < ((b/F p)⁻¹)^L := pow_pos (inv_pos.mpr (div_pos hb (hF p))) _
    rw [hTform,Real.log_mul (mul_pos (pow_pos hLr _) hB).ne' (div_pos hb (hF _)).ne',
      Real.log_mul (pow_pos hLr _).ne' hB.ne',Real.log_pow,Real.log_pow,Real.log_inv,
      Real.log_div hb.ne' (hF _).ne',Real.log_div hb.ne' (hF _).ne']
    push_cast
    ring
  have hUlog : Real.log U = Real.log (F (p*L)) -
      (r:ℝ)*(p:ℝ)*(L:ℝ)*Real.log L-(L:ℝ)*Real.log (F p) := by
    rw [hUform,Real.log_div (hF _).ne' (mul_pos (pow_pos hLr _) (pow_pos (hF p) _)).ne',
      Real.log_mul (pow_pos hLr _).ne' (pow_pos (hF p) _).ne',Real.log_pow,Real.log_pow]
    push_cast
    ring
  have hMoment (s : ℕ) : Real.log (ginibreDenseMoment s r N) =
      -(r:ℝ)*(s:ℝ)*Real.log N+Real.log (F s) := by
    unfold ginibreDenseMoment
    rw [Real.log_mul (by positivity) (hF s).ne',Real.log_pow,Real.log_inv]
    push_cast
    ring
  have hrN : r ≤ N := (Nat.le_add_right r p).trans (Nat.le_mul_of_pos_right _ hL)
  have hGlog := log_ginibreFlatPositiveFrameGaussianVolume r hL hW
  have hAlog := log_ginibreFlatCompactGaussianPrefactor hp hL r
  have hLog : Real.log ((G/T)*(D/M)*(A/U)) = ((r:ℝ)^2/2)*(l:ℝ)*Real.log ((W:ℝ)/(p:ℝ)) := by
    rw [Real.log_mul (mul_pos (div_pos hG hT) (div_pos hD hM)).ne' (div_pos hA hU).ne',
      Real.log_mul (div_pos hG hT).ne' (div_pos hD hM).ne',
      Real.log_div hG.ne' hT.ne',Real.log_div hD.ne' hM.ne',Real.log_div hA.ne' hU.ne',
      hTlog,hUlog,show Real.log D = _ from hMoment (p*L),
      show Real.log M = _ from hMoment (N-r),hGlog,hAlog,
      log_spatialSquareWishartConstant,Real.log_div hWr.ne' hpr.ne']
    unfold ginibreFlatPositiveFrameGaussianLog ginibreWishartLogConstant
    rw [Nat.cast_sub hrN]
    have hNlog : Real.log (N:ℝ) = Real.log W+Real.log L := by
      change Real.log ((W*(l+1):ℕ):ℝ) = _
      rw [Nat.cast_mul,Real.log_mul hWr.ne' hLr.ne']
    rw [hNlog]
    change _ = ((r:ℝ)^2/2)*(l:ℝ)*(Real.log W-Real.log p)
    simp only [N,L,Nat.cast_mul,Nat.cast_add,Nat.cast_one,W]
    ring
  have hRatio : (G/T)*(D/M)*(A/U) =
      Real.exp (((r:ℝ)^2/2)*(l:ℝ)*Real.log ((W:ℝ)/(p:ℝ))) := by
    rw [← hLog,Real.exp_log (mul_pos (mul_pos (div_pos hG hT) (div_pos hD hM)) (div_pos hA hU))]
  have hEq : crossoverSpatialCenteredDividedPrefactor k l p = S*((G/T)*(D/M))*(A/U)*P :=
    crossoverSpatialCenteredDividedPrefactor_eq_calibrated k l p hp
  rw [hEq]
  change S*((G/T)*(D/M))*(A/U)*P/S = _
  have hCancel : S*((G/T)*(D/M))*(A/U)*P/S = ((G/T)*(D/M)*(A/U))*P := by
    field_simp [hS.ne']
  rw [hCancel,hRatio]

set_option maxHeartbeats 6800000 in
theorem ginibreCenteredAngularGaussianVolume_ratio (k l : ℕ) {v w : ℝ} (hv : 0 < v) (hw : 0 < w) :
    ginibreAngularGaussianVolume (k+1) l 0 w / ginibreAngularGaussianVolume (k+1) l 0 v =
      Real.exp (-(((k+1:ℕ):ℝ)^2/2)*(l:ℝ)*Real.log (w/v)) := by
  let r := k+1
  let e := (r:ℝ)^2/2
  let D := ginibreTangentFourierDeterminant l 0
  let C := ginibreFlatCompactVolumeConstant r
  let A (u : ℝ) := ginibreAngularGaussianVolume r l 0 u
  have hD : 0 < D := ginibreTangentFourierDeterminant_pos (q:=0) le_rfl (δ:=1)
    zero_lt_one le_rfl (by norm_num) l
  have hC : 0 < C := Real.exp_pos _
  have hForm (u : ℝ) : A u = D^(-e)*((l+1:ℕ):ℝ)^e*(C*(2*Real.pi/u)^e)^l := by
    unfold A ginibreAngularGaussianVolume
    rw [re_det_ginibreAngularHessianNonconstant_eq_tangentFourierDeterminant]
  have hA (u : ℝ) (hu : 0 < u) : 0 < A u := by
    rw [hForm]
    positivity
  have hLog (u : ℝ) (hu : 0 < u) : Real.log (A u) =
      -e*Real.log D+e*Real.log ((l+1:ℕ):ℝ)+
        (l:ℝ)*(Real.log C+e*(Real.log (2*Real.pi)-Real.log u)) := by
    rw [hForm,Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_pow,
      Real.log_mul hC.ne' (by positivity),Real.log_rpow hD,
      Real.log_rpow (by positivity : 0 < ((l+1:ℕ):ℝ)),
      Real.log_rpow (by positivity : 0 < 2*Real.pi/u),
      Real.log_div (by positivity : 2*Real.pi ≠ 0) hu.ne']
  change A w/A v = Real.exp (-e*(l:ℝ)*Real.log (w/v))
  rw [← Real.exp_log (div_pos (hA w hw) (hA v hv)),Real.log_div (hA w hw).ne' (hA v hv).ne',
    hLog w hw,hLog v hv,Real.log_div hw.ne' hv.ne']
  congr 1
  ring

theorem crossoverSpatialCenteredDividedPrefactor_div_scale_mul_angularVolumeRatio
    (k l p : ℕ) (hp : 0 < p) :
    let r := k+1
    let W := r+p
    let N := W*(l+1)
    (crossoverSpatialCenteredDividedPrefactor k l p / ginibreMicroscopicDividedScale r N) *
      (ginibreAngularGaussianVolume r l 0 (W:ℝ)/ginibreAngularGaussianVolume r l 0 (p:ℝ)) =
      (ginibreFrameTrueTangentMeasure k l W 0 univ).toReal := by
  intro r W N
  have hW : 0 < (W:ℝ) := Nat.cast_pos.mpr (by unfold W r; omega)
  have hpr : 0 < (p:ℝ) := Nat.cast_pos.mpr hp
  rw [crossoverSpatialCenteredDividedPrefactor_div_scale_eq k l p hp,
    ginibreCenteredAngularGaussianVolume_ratio k l hpr hW,mul_right_comm,← Real.exp_add]
  have he :
      (((r:ℝ)^2/2)*(l:ℝ)*Real.log ((W:ℝ)/(p:ℝ))) +
        (-((r:ℝ)^2/2)*(l:ℝ)*Real.log ((W:ℝ)/(p:ℝ))) = 0 := by ring
  rw [he,Real.exp_zero,one_mul]

set_option maxHeartbeats 8000000 in
theorem exists_tendsto_crossoverSpatialCenteredDividedPrefactor_div_scale (k : ℕ)
    (l p : ℕ → ℕ) {γ : ℝ} (hγ : 0 < γ)
    (hl : Tendsto l atTop atTop) (hp : Tendsto p atTop atTop)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(((k+1)+p n:ℕ):ℝ)) atTop (𝓝 γ)) :
    ∃ b > (0:ℝ), Tendsto (fun n ↦ crossoverSpatialCenteredDividedPrefactor k (l n) (p n) /
      ginibreMicroscopicDividedScale (k+1) (((k+1)+p n)*(l n+1))) atTop
      (𝓝 (Real.exp (γ*(((k+1:ℕ):ℝ)^3)/2)*b)) := by
  let r := k+1
  let W n := r+p n
  let u n := 1+(r:ℝ)/(p n:ℝ)
  have hp₀ : ∀ᶠ n in atTop, 0 < p n := hp.eventually_ge_atTop 1
  have hWr : ∀ n, 0 < W n := by intro n; unfold W r; omega
  have hW : Tendsto W atTop atTop := tendsto_atTop_mono (fun n ↦ Nat.le_add_left (p n) r) hp
  have hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hW
  have hPinv : Tendsto (fun n ↦ (p n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hp)
  have hFrac : Tendsto (fun n ↦ (r:ℝ)/(p n:ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero,div_eq_mul_inv] using hPinv.const_mul (r:ℝ)
  have hu : Tendsto u atTop (𝓝 1) := by
    simpa only [u,add_zero] using tendsto_const_nhds.add hFrac
  have huNe : Tendsto u atTop (𝓝[≠] (1:ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu ?_
    filter_upwards [hp₀] with n hn
    have hr : (0:ℝ) < r := Nat.cast_pos.mpr (Nat.succ_pos k)
    have h := div_pos hr (Nat.cast_pos.mpr hn)
    exact Set.mem_compl_singleton_iff.mpr (lt_add_of_pos_right 1 h).ne'
  have hSlope₀ : Tendsto (slope Real.log 1) (𝓝[≠] (1:ℝ)) (𝓝 1) := by
    simpa only [inv_one] using (Real.hasDerivAt_log (one_ne_zero : (1:ℝ) ≠ 0)).tendsto_slope
  have hSlope := hSlope₀.comp huNe
  have hWinv : Tendsto (fun n ↦ (W n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hWide
  have hRatio' : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 γ) := hRatio
  have hLength : Tendsto (fun n ↦ (l n:ℝ)/(W n:ℝ)) atTop (𝓝 γ) := by
    simpa only [sub_zero,add_div,one_div,add_sub_cancel_right] using hRatio'.sub hWinv
  have hProduct := (((hLength.mul hu).const_mul ((r:ℝ)^3/2)).mul hSlope)
  have hExp : Tendsto (fun n ↦ ((r:ℝ)^2/2)*(l n:ℝ)*Real.log ((W n:ℝ)/(p n:ℝ)))
      atTop (𝓝 (γ*(r:ℝ)^3/2)) := by
    convert hProduct.congr' ?_ using 1
    · ring
    filter_upwards [hp₀] with n hn
    have hpR : 0 < (p n:ℝ) := Nat.cast_pos.mpr hn
    have hWn : 0 < (W n:ℝ) := Nat.cast_pos.mpr (hWr n)
    have hR : 0 < (r:ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    have hEq : u n = (W n:ℝ)/(p n:ℝ) := by
      unfold u W
      push_cast
      field_simp [hpR.ne']
      ring
    have hDiff : u n - 1 = (r:ℝ)/(p n:ℝ) := by unfold u; ring
    simp only [Function.comp_apply]
    rw [slope_def_field,Real.log_one,sub_zero,hDiff,hEq]
    field_simp [hpR.ne',hWn.ne',hR.ne']
  obtain ⟨b,hb,hMass⟩ := exists_tendsto_ginibreFrameTrueTangentMeasure_univ k
    (fun _ ↦ 0) (q₀:=0) (δ:=1) le_rfl zero_lt_one le_rfl (fun _ ↦ le_rfl)
    (fun _ ↦ by norm_num) tendsto_const_nhds l W hl hWr hWide hγ hRatio
  have hbT : Tendsto (fun n ↦ (ginibreFrameTrueTangentMeasure k (l n) (W n) 0 univ).toReal)
      atTop (𝓝 b) := by
    simpa only [Function.comp_def,ENNReal.toReal_ofReal hb.le] using
      (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp hMass
  refine ⟨b,hb,((Real.continuous_exp.continuousAt.tendsto.comp hExp).mul hbT).congr' ?_⟩
  filter_upwards [hp₀] with n hn
  exact (crossoverSpatialCenteredDividedPrefactor_div_scale_eq k (l n) (p n) hn).symm

end NHBandPoisson
