module

public import NHBandPoisson.PoissonUnfoldedMeanDensityLimit

/-! An explicit finite-size rate for the density in an unfolded window.
A shorter reference ring controls the variation over that window. -/

@[expose] public section

open MeasureTheory Metric Set
open scoped ENNReal

namespace NHBandPoisson

set_option maxHeartbeats 1200000 in
theorem finiteRingDensity_shift_le_of_bulk_upper
    {δ C : ℝ} (hδ : 0<δ) (hδ' : δ≤1)
    {W k : ℕ} (hW : 0<W) (hk : 4≤k)
    (hUpper : ∀ w∈bulk (δ/2),(finiteRingDensity W k w).toReal≤C)
    {z : ℂ} (hz : z∈bulk δ) {ζ : ℂ}
    (hζ : ‖ζ‖*Real.sqrt ((W*k:ℕ):ℝ)≤δ/16) :
    z+ζ∈bulk (δ/2) ∧
      |(finiteRingDensity W k (z+ζ)).toReal-(finiteRingDensity W k z).toReal|≤
        (992*Real.exp 24/3)*C*(8/δ)*(‖ζ‖*Real.sqrt ((W*k:ℕ):ℝ)) := by
  let m : ℝ := ((W*k:ℕ):ℝ)
  let T := Real.sqrt m
  let r := δ/(8*T)
  let d (w : ℂ) := (finiteRingDensity W k w).toReal
  have hk₀ : 0<k := (by decide : 0<4).trans_le hk
  have hm₁ : 1≤m := by
    change (1:ℝ)≤((W*k:ℕ):ℝ)
    exact_mod_cast Nat.succ_le_iff.mpr (Nat.mul_pos hW hk₀)
  have hT₁ : 1≤T := Real.one_le_sqrt.mpr hm₁
  have hT₀ : 0<T := zero_lt_one.trans_le hT₁
  have hr : 0<r := by unfold r; positivity
  have hrδ : r≤δ/8 := by
    unfold r
    rw [div_mul_eq_div_div]
    exact div_le_self (by positivity) hT₁
  have hBall : closedBall z r⊆bulk (δ/2) := by
    simpa only [norm_zero,zero_add,div_one,Complex.ofReal_one,zero_div,add_zero] using
      unfolded_closedBall_subset_bulk (s:=1) (u:=0) hδ hδ' zero_lt_one hz
        (by simpa only [norm_zero,zero_add,div_one] using hrδ)
  have hζr : ‖ζ‖≤r/2 := by
    have h : ‖ζ‖*T≤δ/16 := hζ
    unfold r
    rw [div_div]
    apply (le_div_iff₀ (show 0<8*T*2 by positivity)).mpr
    nlinarith only [h]
  have hShift : z+ζ∈closedBall z r := by
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left]
    linarith
  have hScale : m*r^2≤4 := by
    have hSq : T^2=m := Real.sq_sqrt (zero_le_one.trans hm₁)
    have he : m*r^2=δ^2/64 := by
      unfold r
      rw [div_pow,mul_pow,hSq]
      field_simp [ne_of_gt (zero_lt_one.trans_le hm₁)]
      norm_num
    rw [he]
    nlinarith only [sq_le_sq₀ hδ.le zero_le_one |>.mpr hδ']
  have hAvg : (∫ w in ball z r,d w)/(Real.pi*r^2)≤C := by
    have hd : Continuous d := continuous_finiteRingDensity_toReal hW hk₀
    have hI : IntegrableOn d (ball z r) :=
      (hd.continuousOn.integrableOn_compact (isCompact_closedBall z r)).mono_set ball_subset_closedBall
    have hConst : IntegrableOn (fun _ : ℂ ↦ C) (ball z r) := integrableOn_const measure_ball_lt_top.ne
    have hV : volume.real (ball z r)=Real.pi*r^2 := by
      rw [Measure.real,Complex.volume_ball,ENNReal.toReal_mul,ENNReal.toReal_pow,
        ENNReal.toReal_ofReal hr.le,ENNReal.coe_toReal,NNReal.coe_real_pi,mul_comm]
    apply (div_le_iff₀ (by positivity : 0<Real.pi*r^2)).mpr
    calc
      _≤∫ _w in ball z r,C := by
        apply integral_mono_ae hI hConst
        filter_upwards [ae_restrict_mem (μ:=volume) (s:=ball z r) measurableSet_ball] with w hw
        exact hUpper w (hBall (ball_subset_closedBall hw))
      _=_ := by rw [setIntegral_const,smul_eq_mul,hV,mul_comm]
  refine ⟨hBall hShift,?_⟩
  change |d (z+ζ)-d z|≤_
  calc
    _≤(992*Real.exp 24/3)*(‖ζ‖/r)*((∫ w in ball z r,d w)/(Real.pi*r^2)) :=
      (finiteRingDensity_local_variation hW hk z hr hScale hζr).2
    _≤(992*Real.exp 24/3)*(‖ζ‖/r)*C := mul_le_mul_of_nonneg_left hAvg (by positivity)
    _=_ := by
      change (992*Real.exp 24/3)*(‖ζ‖/r)*C=(992*Real.exp 24/3)*C*(8/δ)*(‖ζ‖*T)
      unfold r
      field_simp [hδ.ne',hT₀.ne']

theorem sqrt_referenceSize_div_unfoldingScale_le {W L : ℕ}
    (hW : 0<W) (hL : 0<L) (k : ℕ) {c ν : ℝ} (hc : 0<c) (hν : c≤ν) :
    let N : ℝ := ((W*L:ℕ):ℝ)
    Real.sqrt ((W*k:ℕ):ℝ)/Real.sqrt (N*ν)≤Real.sqrt (((W:ℝ)*(k:ℝ)/N)/c) := by
  intro N
  have hN : 0<N := by
    change (0:ℝ)<((W*L:ℕ):ℝ)
    exact_mod_cast Nat.mul_pos hW hL
  have hs := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hν hN.le)
  calc
    _≤Real.sqrt ((W*k:ℕ):ℝ)/Real.sqrt (N*c) :=
      div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.sqrt_pos_of_pos (mul_pos hN hc)) hs
    _=_ := by
      rw [← Real.sqrt_div (by positivity : 0≤((W*k:ℕ):ℝ)),Nat.cast_mul,div_div]

set_option maxHeartbeats 1400000 in
/-- A density error bound in the size of the reference ring and the
two exponential finite-length density errors. -/
theorem exists_unfoldedRingDensity_rate_of_reference {δ c C : ℝ}
    (hδ : 0<δ) (hδ' : δ<1) (hc : 0<c) (hC : 0≤C) :
    ∃ A>0,∃ b>0,∀ W L k : ℕ,0<W → 6≤L → 6≤k →
      (∀ w∈bulk (δ/2),(finiteRingDensity W k w).toReal≤C) →
      ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z → ∀ R≥0,
      let N : ℝ := ((W*L:ℕ):ℝ)
      let q := (W:ℝ)*(k:ℝ)/N
      R*Real.sqrt (q/c)≤δ/16 →
      ∀ u∈closedBall (0:ℂ) R,|unfoldedRingDensity W L z u-1|≤
        (A*(W:ℝ)^636*(Real.exp (-b*(L:ℝ)/W)+2*Real.exp (-b*(k:ℝ)/W))+
          (992*Real.exp 24/3)*C*(8/δ)*(R*Real.sqrt (q/c)))/c := by
  obtain ⟨A,hA,b,hb,hRef⟩ := exists_bulkMeanDensityLimit_rate (δ:=δ/2) (by positivity) (by linarith)
  refine ⟨A,hA,b,hb,?_⟩
  intro W L k hW hL hk hUpper z hz hν R hR N q hSmall u hu
  let ν := bulkMeanDensityLimit W z
  let s := Real.sqrt (N*ν)
  let T := Real.sqrt ((W*k:ℕ):ℝ)
  let ζ := u/(s:ℂ)
  have hk₀ : 0<k := (by decide : 0<6).trans_le hk
  have hL₀ : 0<L := (by decide : 0<6).trans_le hL
  have hN₀ : 0<N := by
    change (0:ℝ)<((W*L:ℕ):ℝ)
    exact_mod_cast Nat.mul_pos hW hL₀
  have hν₀ : 0<ν := hc.trans_le hν
  have hs₀ : 0<s := Real.sqrt_pos_of_pos (mul_pos hN₀ hν₀)
  have hNorm : ‖ζ‖=‖u‖/s := by
    unfold ζ
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs₀]
  have hU : ‖u‖≤R := by simpa only [mem_closedBall,dist_zero_right] using hu
  have hTS : T/s≤Real.sqrt (q/c) :=
    sqrt_referenceSize_div_unfoldingScale_le hW hL₀ k hc hν
  have hGeo : ‖ζ‖*T≤R*Real.sqrt (q/c) := by
    rw [hNorm]
    calc
      _=‖u‖*(T/s) := by ring
      _≤_ := mul_le_mul hU hTS (by positivity) hR
  have hz' : z∈bulk (δ/2) := by
    change ‖z‖^2≤1-δ at hz
    change ‖z‖^2≤1-δ/2
    linarith
  obtain ⟨hShift,hVar⟩ := finiteRingDensity_shift_le_of_bulk_upper hδ hδ'.le
    hW ((by decide : 4≤6).trans hk) hUpper hz (hGeo.trans hSmall)
  let d (l : ℕ) (w : ℂ) := (finiteRingDensity W l w).toReal
  let E (l : ℕ) := A*(W:ℝ)^636*Real.exp (-b*(l:ℝ)/W)
  let K := (992*Real.exp 24/3)*C*(8/δ)
  have hK : 0≤K := by unfold K; positivity
  have hErr : |d L (z+ζ)-ν|≤E L+2*E k+K*(R*Real.sqrt (q/c)) := by
    have h1 : |d L (z+ζ)-bulkMeanDensityLimit W (z+ζ)|≤E L := hRef W hW L hL _ hShift
    have h2 : |d k (z+ζ)-bulkMeanDensityLimit W (z+ζ)|≤E k := hRef W hW k hk _ hShift
    have h3 : |d k z-ν|≤E k := hRef W hW k hk z hz'
    have h4 : |d k (z+ζ)-d k z|≤K*(R*Real.sqrt (q/c)) :=
      hVar.trans (mul_le_mul_of_nonneg_left hGeo hK)
    have habs := abs_sub_le (d L (z+ζ)) (bulkMeanDensityLimit W (z+ζ)) ν
    have hbc := abs_sub_le (bulkMeanDensityLimit W (z+ζ)) (d k (z+ζ)) ν
    have hcd := abs_sub_le (d k (z+ζ)) (d k z) ν
    rw [abs_sub_comm (bulkMeanDensityLimit W (z+ζ)) (d k (z+ζ))] at hbc
    linarith only [h1,h2,h3,h4,habs,hbc,hcd]
  change |d L (z+ζ)/ν-1|≤_
  rw [div_sub_one hν₀.ne',abs_div,abs_of_pos hν₀]
  calc
    _≤(E L+2*E k+K*(R*Real.sqrt (q/c)))/c :=
      (div_le_div_of_nonneg_right hErr hν₀.le).trans
        (div_le_div_of_nonneg_left ((abs_nonneg _).trans hErr) hc hν)
    _=_ := by unfold E K; ring

end NHBandPoisson
