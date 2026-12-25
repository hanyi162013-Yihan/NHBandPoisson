module

public import NHBandPoisson.GrowingDensityReferenceMomentGeometry
public import NHBandPoisson.GrowingDensityPinnedGoodEvent
public import NHBandPoisson.GrowingDensityReferenceRing

/-! The logarithmic moment window lies in the part of the reference
path where the actual good event gives a uniform small increment box. -/

@[expose] public noncomputable section

open Filter Asymptotics
open scoped Topology

namespace NHBandPoisson

/-- Every bond in the centered moment window is far from both endpoints. -/
theorem le_pathBondDepth_of_centeredMomentWindow {n p D : ℕ} (r : Fin (n+1))
    (hr : n=2*r.val) (hPad : 2*p+3+D≤r.val) (a : Fin n)
    (ha : (growingDensityPathOffset r.val a).natAbs≤2*p+2) :
    D≤pathBondDepth a := by
  unfold pathBondDepth
  unfold growingDensityPathOffset at ha
  exact le_min (by omega) (by omega)

theorem eventually_growingDensityReferenceMomentPadding_withDepth {δ κ C : ℝ}
    (hδ : 0<δ) (hκ : 0<κ) (hC : 0≤C) (d : ℕ) :
    ∀ᶠ W : ℕ in atTop, 2*growingDensityMomentPadding δ W+3+
      ⌈C*Real.log (2*(W:ℝ))⌉₊+d≤⌈κ*(W:ℝ)*Real.log (2*(W:ℝ))⌉₊ := by
  have hlog : 0<Real.log 2 := Real.log_pos (by norm_num)
  let E : ℝ := 6+d
  let D : ℝ := 12/δ+C+E/Real.log 2
  have hLarge : ∀ᶠ W : ℕ in atTop, D/κ≤(W:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [hLarge,eventually_ge_atTop (1:ℕ)] with W hW hW₁
  let w := (W:ℝ)
  let x := Real.log (2*w)
  have hw : 1≤w := by unfold w; exact_mod_cast hW₁
  have hx : Real.log 2≤x := Real.log_le_log (by norm_num) (by unfold w; linarith)
  have hx₀ : 0≤x := hlog.le.trans hx
  have hCeil : (growingDensityMomentPadding δ W:ℝ)<6*x/δ+1 :=
    Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (by norm_num) hx₀) hδ.le)
  have hDepth : (⌈C*x⌉₊:ℝ)<C*x+1 := Nat.ceil_lt_add_one (mul_nonneg hC hx₀)
  have hD : D≤κ*w := by
    have h := (div_le_iff₀ hκ).mp hW
    linarith
  have hR : κ*w*x≤(⌈κ*(W:ℝ)*Real.log (2*(W:ℝ))⌉₊:ℝ) := Nat.le_ceil _
  have hE : E≤(E/Real.log 2)*x := by
    have hE₀ : 0≤E := by unfold E; positivity
    have h := mul_le_mul_of_nonneg_left hx (div_nonneg hE₀ hlog.le)
    exact (show E=(E/Real.log 2)*Real.log 2 by field_simp [hlog.ne']).le.trans h
  have hLin : 2*(growingDensityMomentPadding δ W:ℝ)+3+(⌈C*x⌉₊:ℝ)+d≤D*x := by
    unfold D
    calc
      _ ≤ 2*(6*x/δ)+C*x+E := by unfold E; linarith
      _ ≤ 2*(6*x/δ)+C*x+(E/Real.log 2)*x := add_le_add le_rfl hE
      _ = _ := by ring
  have hFinal := hLin.trans ((mul_le_mul_of_nonneg_right hD hx₀).trans hR)
  unfold x w at hFinal
  exact_mod_cast hFinal

theorem eventually_growingDensityReferencePathBonds_le_sq {κ : ℝ} (hκ : 0<κ) :
    ∀ᶠ W : ℕ in atTop, (2:ℝ)*⌈κ*(W:ℝ)*Real.log (2*(W:ℝ))⌉₊≤(W:ℝ)^2 := by
  have hCast : Tendsto (fun W : ℕ ↦ (W:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hTwice : Tendsto (fun W : ℕ ↦ 2*(W:ℝ)) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (show (0:ℝ)<2 by norm_num)).mpr hCast
  have hBound := (isLittleO_log_rpow_atTop (r:=1) (by norm_num)).bound
    (show 0<1/(8*κ) by positivity)
  filter_upwards [hTwice.eventually hBound,hCast.eventually_ge_atTop (2:ℝ)] with W hLog hW
  let w := (W:ℝ)
  let x := Real.log (2*w)
  have hx : 0≤x := Real.log_nonneg (by unfold w; linarith)
  have hCeil : (⌈κ*w*x⌉₊:ℝ)≤κ*w*x+1 :=
    (Nat.ceil_lt_add_one (by unfold w; positivity)).le
  have hLog' : x≤(1/(8*κ))*(2*w) := by
    change ‖x‖≤(1/(8*κ))*‖(2*w)^(1:ℝ)‖ at hLog
    simpa only [Real.norm_of_nonneg hx,Real.rpow_one,
      Real.norm_of_nonneg (show 0≤2*w by unfold w; positivity)] using hLog
  have hMul := mul_le_mul_of_nonneg_left hLog' (show 0≤κ*w by unfold w; positivity)
  have hSimpl : κ*w*((1/(8*κ))*(2*w))=w^2/4 := by
    field_simp [hκ.ne']
    ring
  rw [hSimpl] at hMul
  nlinarith only [hCeil,hMul,show 0≤(w-2)*(w+2) by
    apply mul_nonneg (sub_nonneg.mpr hW)
    unfold w
    positivity]

end NHBandPoisson
