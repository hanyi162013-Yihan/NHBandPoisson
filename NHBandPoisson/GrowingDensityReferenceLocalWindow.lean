module

public import NHBandPoisson.GrowingDensityReferenceDiskAssembly
public import NHBandPoisson.GrowingDensityPinnedTableTypical

/-! The reference path satisfies the length and buffer conditions for
the pinned transfer calculations. Every logarithmic window at its
center inherits the small increment box from the concentrated event. -/

@[expose] public noncomputable section

open Filter Set Asymptotics
open scoped Topology

namespace NHBandPoisson

theorem abs_le_log20_of_mem_growingDensityPinnedGoodEvent {n : ℕ} {δ R : ℝ}
    (hδ : 0<δ) (hR : R≤Real.log 20) {y : Fin n→ℝ}
    (hy : y∈growingDensityPinnedGoodEvent δ R) (i : Fin n) :
    |y i|≤Real.log 20 := by
  have hLog : 0≤Real.log 20 := Real.log_nonneg (by norm_num)
  have hτ : 0≤14/(14+δ/1000) := by positivity
  have hτ₁ : 14/(14+δ/1000)≤1 := (div_le_one (by positivity)).mpr (by linarith)
  exact (hy i).trans (max_le hR (mul_le_of_le_one_right hLog (pow_le_one₀ hτ hτ₁)))

theorem eventually_growingDensityReferencePath_tableGeometry {κ : ℝ} (hκ : 0<κ) :
    ∀ᶠ W : ℕ in atTop,
      let R := ⌈κ*(W:ℝ)*Real.log (2*(W:ℝ))⌉₊
      ((2*R+1:ℕ):ℝ)≤(4*κ+3)*(W:ℝ)*Real.log (W:ℝ) ∧
      2*growingDensityPinnedBufferLength W≤R := by
  have hCast : Tendsto (fun W : ℕ ↦ (W:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hAsymptoticLog := Real.tendsto_log_atTop.comp hCast
  filter_upwards [hCast.eventually_ge_atTop (2:ℝ), hAsymptoticLog.eventually_ge_atTop (2/κ),
    hAsymptoticLog.eventually_ge_atTop 1] with W hw hκw hLog
  intro R
  let w := (W:ℝ)
  let x := Real.log (2*w)
  change (1:ℝ)≤Real.log w at hLog
  change 2/κ≤Real.log w at hκw
  have hw₀ : 0<w := by unfold w; linarith
  have hLog₂ : Real.log 2≤Real.log w := Real.log_le_log (by norm_num) hw
  have hx : 1≤x := hLog.trans (Real.log_le_log hw₀ (by linarith))
  have hx₂ : x≤2*Real.log w := by
    unfold x
    rw [Real.log_mul (by norm_num : (2:ℝ)≠0) hw₀.ne']
    linarith
  have hTop : (R:ℝ)<κ*w*x+1 := Nat.ceil_lt_add_one (by positivity)
  have hBot : κ*w*x≤(R:ℝ) := Nat.le_ceil _
  have hProd : 1≤w*Real.log w := by
    simpa only [one_mul] using mul_le_mul (show 1≤w by linarith) hLog (by norm_num) hw₀.le
  have hR : κ*w*x≤2*κ*w*Real.log w := by
    calc
      _ ≤ κ*w*(2*Real.log w) := mul_le_mul_of_nonneg_left hx₂ (by positivity)
      _ = _ := by ring
  refine ⟨?_,?_⟩
  · push_cast
    nlinarith only [hTop,hR,hProd]
  · have hFloor : (growingDensityPinnedBufferLength W:ℝ)≤w^((1:ℝ)/2) :=
      Nat.floor_le (by positivity)
    have hS : w^((1:ℝ)/2)≤w := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
        (show 1≤w by linarith) (by norm_num : (1:ℝ)/2≤1)
    have hκ' : 2≤κ*Real.log w := by
      have h := (div_le_iff₀ hκ).mp hκw
      simpa only [mul_comm] using h
    have hLarge : 2≤κ*x := hκ'.trans (mul_le_mul_of_nonneg_left
      (Real.log_le_log hw₀ (by linarith)) hκ.le)
    exact_mod_cast (show 2*(growingDensityPinnedBufferLength W:ℝ)≤(R:ℝ) by
      nlinarith only [hFloor,hS,hBot,mul_le_mul_of_nonneg_right hLarge hw₀.le])

theorem eventually_growingDensityReferenceGoodEvent_logWindow {δ κ K A : ℝ}
    (hδ : 0<δ) (hκ : 0<κ) (hK : 0≤K) (hA : 0≤A) :
    ∀ᶠ W : ℕ in atTop,
      let R := ⌈κ*(W:ℝ)*Real.log (2*(W:ℝ))⌉₊
      let r : Fin (2*R+1) := ⟨R,by omega⟩
      ∀ y∈growingDensityPinnedGoodEvent (n:=2*R) δ (growingDensityDiskGoodRadius K W),
        ∀ i : Fin (2*R),
          (growingDensityPathOffset r.val i).natAbs≤⌈A*Real.log (2*(W:ℝ))⌉₊+1 →
          |y i|≤growingDensityDiskGoodRadius (K+Real.log 20) W := by
  let C := (14+δ/1000)/(δ/1000)
  let d := 6/(A+1)
  have hC : 0≤C := by unfold C; positivity
  have hd : 0<d := by unfold d; positivity
  have hCast : Tendsto (fun W : ℕ ↦ (W:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLog : ∀ᶠ W : ℕ in atTop, 1≤Real.log (2*(W:ℝ)) :=
    (Real.tendsto_log_atTop.comp
      ((tendsto_const_mul_atTop_of_pos (by norm_num : (0:ℝ)<2)).mpr hCast)).eventually_ge_atTop _
  filter_upwards [eventually_growingDensityReferenceMomentPadding_withDepth hd hκ hC 0,
    hCast.eventually_ge_atTop (1:ℝ),hLog] with W hp hW hLog
  intro R r y hy i hi
  let x := Real.log (2*(W:ℝ))
  have hLe : A*x≤6*x/d := by
    have hEq : 6*x/d=(A+1)*x := by
      unfold d
      field_simp
    rw [hEq]
    linarith
  have hPad : ⌈A*x⌉₊≤growingDensityMomentPadding d W := Nat.ceil_mono hLe
  change ⌈A*Real.log (2*(W:ℝ))⌉₊≤growingDensityMomentPadding d W at hPad
  have hDepth : ⌈C*x⌉₊≤pathBondDepth i := by
    apply le_pathBondDepth_of_centeredMomentWindow r (by rfl)
      (p:=growingDensityMomentPadding d W) (by simpa [r,R,x] using hp) i
    omega
  have hDepthReal : (⌈C*x⌉₊:ℝ)≤(pathBondDepth i:ℝ) := by exact_mod_cast hDepth
  exact abs_le_of_mem_growingDensityPinnedGoodEvent hδ hK hW hLog hy i
    ((Nat.le_ceil _).trans hDepthReal)

/-- The local increment box is small enough for the transfer estimates. -/
theorem eventually_growingDensityDiskGoodRadius_le_transferRate {K : ℝ} (hK : 0≤K) :
    ∀ᶠ W : ℕ in atTop, growingDensityDiskGoodRadius K W≤K*(W:ℝ)^(-(1:ℝ)/20) := by
  have hCast : Tendsto (fun W : ℕ ↦ (W:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hTwice : Tendsto (fun W : ℕ ↦ 2*(W:ℝ)) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (show (0:ℝ)<2 by norm_num)).mpr hCast
  have hAsymptotic := (isLittleO_log_rpow_atTop (r:=1/2) (by norm_num)).bound
    (show (0:ℝ)<1/2 by norm_num)
  filter_upwards [hTwice.eventually hAsymptotic,hCast.eventually_ge_atTop (1:ℝ)] with W hLog hW
  let w := (W:ℝ)
  have hw : 0<w := zero_lt_one.trans_le hW
  have htw : 0≤2*w := by positivity
  have hl : 0≤Real.log (2*w) := Real.log_nonneg (by linarith)
  change ‖Real.log (2*w)‖≤(1/2)*‖(2*w)^(1/2:ℝ)‖ at hLog
  rw [Real.norm_of_nonneg hl,Real.norm_of_nonneg (Real.rpow_nonneg htw _),
    Real.mul_rpow (by norm_num) hw.le] at hLog
  have h₂ : (2:ℝ)^(1/2:ℝ)≤2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ)≤2) (by norm_num : (1/2:ℝ)≤1)
  have hLog' : Real.log (2*w)≤w^(1/2:ℝ) := hLog.trans (by
    nlinarith only [mul_le_mul_of_nonneg_right h₂ (Real.rpow_nonneg hw.le (1/2))])
  unfold growingDensityDiskGoodRadius
  apply mul_le_mul_of_nonneg_left _ hK
  calc
    _ ≤ Real.sqrt (w^(1/2:ℝ)/w) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hLog' hw.le)
    _ = w^(-(1/4:ℝ)) := by
      have hPower : w^(1/2:ℝ)/w=w^(-(1/2:ℝ)) := by
        calc
          _ = w^(1/2:ℝ)/w^(1:ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_sub hw]; norm_num
      rw [hPower,Real.sqrt_eq_rpow,← Real.rpow_mul hw.le]
      norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hW (by norm_num)

end NHBandPoisson
