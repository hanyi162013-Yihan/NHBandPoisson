module

public import NHBandPoisson.GrowingDensityAnnulus
public import NHBandPoisson.UnfoldedDiskGeometry
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! An expansion of the ring disk fraction implies a quantitative error
for the finite-volume point density. The passage from a difference quotient
to a point uses the actual local variation estimate for the ring. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace NHBandPoisson

theorem abs_pi_mul_finiteRingDensity_sub_one_le_of_diskExpansion
    {W L : ℕ} (hW : 0<W) (hL : 4≤L) {δ C A B e s : ℝ}
    (hδ : 0<δ) (hδ' : δ<1) (hA : 0≤A) (he : 0≤e) (hs : 0<s)
    (hS : s≤δ/(16*Real.sqrt ((W*L:ℕ):ℝ)))
    (hUpper : ∀ z∈bulk (δ/2), (finiteRingDensity W L z).toReal≤C)
    (χ : ℝ→ℝ) (z : ℂ) (hz : z∈bulk δ)
    (hExp : ∀ q∈({‖z‖^2,(‖z‖+s)^2}:Set ℝ),
      |ringSpectralDiskFraction W L q-(q+χ q/W)|≤A*(q*e+(W:ℝ)⁻¹^5))
    (hχ : |χ ((‖z‖+s)^2)-χ (‖z‖^2)|≤B*((‖z‖+s)^2-‖z‖^2)) :
    |Real.pi*(finiteRingDensity W L z).toReal-1|≤B/W+
      A*((1+‖z‖/s)*e+2*(W:ℝ)⁻¹^5/s^2)+
      (Real.pi*(992*Real.exp 24/3)*C*8/δ)*s*Real.sqrt ((W*L:ℕ):ℝ) := by
  let x := ‖z‖
  let d (w : ℂ) := (finiteRingDensity W L w).toReal
  let m : ℝ := ((W*L:ℕ):ℝ)
  let T := Real.sqrt m
  let R := δ/(8*T)
  let K := 992*Real.exp 24/3
  have hL₀ : 0<L := by omega
  have hm : 1≤m := by unfold m; exact_mod_cast Nat.succ_le_iff.mpr (Nat.mul_pos hW hL₀)
  have hm₀ : 0<m := zero_lt_one.trans_le hm
  have hT : 0<T := Real.sqrt_pos.mpr hm₀
  have hT₁ : 1≤T := Real.one_le_sqrt.mpr hm
  have hR : 0<R := by unfold R; positivity
  have hRmax : R≤δ/8 := by
    unfold R
    rw [div_mul_eq_div_div]
    exact div_le_self (by positivity) hT₁
  have hsR : s≤R/2 := by
    have hS' : s≤δ/(16*T) := hS
    apply hS'.trans_eq
    unfold R
    field_simp
    ring
  have hzx : (x:ℂ)∈bulk δ := by
    change ‖(x:ℂ)‖^2≤1-δ
    rw [Complex.norm_real,Real.norm_of_nonneg (norm_nonneg z)]
    exact hz
  have hBall : closedBall (x:ℂ) R ⊆ bulk (δ/2) := by
    simpa only [norm_zero,zero_add,div_one,Complex.ofReal_one,zero_div,add_zero] using
      unfolded_closedBall_subset_bulk (s := 1) (u := 0) hδ hδ'.le zero_lt_one hzx
        (by simpa only [norm_zero,zero_add,div_one] using hRmax)
  have hScale : m*R^2≤4 := by
    have hSq : T^2=m := Real.sq_sqrt hm₀.le
    have heq : m*R^2=δ^2/64 := by
      unfold R
      rw [div_pow,mul_pow,hSq]
      field_simp
      norm_num
    rw [heq]
    nlinarith [sq_le_sq₀ hδ.le zero_le_one |>.mpr hδ'.le]
  have hd : Continuous d := continuous_finiteRingDensity_toReal hW hL₀
  have hAvg : (∫ w in ball (x:ℂ) R,d w)/(Real.pi*R^2)≤C := by
    have hInt : IntegrableOn d (ball (x:ℂ) R) :=
      (hd.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
    have hConst : IntegrableOn (fun _ : ℂ ↦ C) (ball (x:ℂ) R) := integrableOn_const measure_ball_lt_top.ne
    have hVol : (volume : Measure ℂ).real (ball (x:ℂ) R)=Real.pi*R^2 := by
      rw [Measure.real,Complex.volume_ball,ENNReal.toReal_mul,ENNReal.toReal_pow,
        ENNReal.toReal_ofReal hR.le,ENNReal.coe_toReal,NNReal.coe_real_pi,mul_comm]
    apply (div_le_iff₀ (by positivity : 0<Real.pi*R^2)).mpr
    calc
      _ ≤ ∫ _w in ball (x:ℂ) R,C := by
        apply integral_mono_ae hInt hConst
        filter_upwards [ae_restrict_mem (μ:=volume) (s:=ball (x:ℂ) R) measurableSet_ball] with w hw
        exact hUpper w (hBall (ball_subset_closedBall hw))
      _ = _ := by rw [setIntegral_const,smul_eq_mul,hVol,mul_comm]
  have hVar (t : ℝ) (ht : t∈Icc x (x+s)) : |d (t:ℂ)-d (x:ℂ)|≤K*(s/R)*C := by
    have hNorm : ‖((t-x:ℝ):ℂ)‖=t-x := by
      rw [Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr ht.1)]
    have hZ : ‖((t-x:ℝ):ℂ)‖≤s := by rw [hNorm]; linarith [ht.2]
    have h := (finiteRingDensity_local_variation hW hL (x:ℂ) hR hScale (hZ.trans hsR)).2
    have hArg : (x:ℂ)+((t-x:ℝ):ℂ)=(t:ℂ) := by rw [Complex.ofReal_sub]; ring
    change |d ((x:ℂ)+((t-x:ℝ):ℂ))-d (x:ℂ)|≤K*(‖((t-x:ℝ):ℂ)‖/R)*_ at h
    rw [hArg] at h
    have hAvg₀ : 0≤(∫ w in ball (x:ℂ) R,d w)/(Real.pi*R^2) :=
      div_nonneg (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg) (by positivity)
    exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hZ hR.le)
      (by unfold K; positivity)) hAvg hAvg₀ (by unfold K; positivity))
  have hDiff := abs_annulus_differenceQuotient_sub_one_le (ringSpectralDiskFraction W L) χ
    (norm_nonneg z) hs (by exact_mod_cast hW) hA he hExp hχ
  rw [ringSpectralDiskFraction_eq_integral hW hL₀,ringSpectralDiskFraction_eq_integral hW hL₀,
    Real.sqrt_sq (show 0≤x+s from add_nonneg (norm_nonneg z) hs.le),Real.sqrt_sq (norm_nonneg z)] at hDiff
  have hRad (u v : ℂ) (h : ‖u‖=‖v‖) : d u=d v := finiteRingDensity_toReal_eq_of_norm_eq hW hL₀ h
  have hResult := abs_pi_mul_density_sub_one_le_of_diskFraction d hd hRad (norm_nonneg z) hs hVar hDiff
  have hRead : d z=d (x:ℂ) := hRad z (x:ℂ) (by rw [Complex.norm_real,Real.norm_of_nonneg (norm_nonneg z)])
  change |Real.pi*d z-1|≤_
  rw [hRead]
  apply hResult.trans_eq
  unfold R K
  field_simp
  ring

end NHBandPoisson
