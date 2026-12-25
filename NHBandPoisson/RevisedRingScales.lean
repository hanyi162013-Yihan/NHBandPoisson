module

public import NHBandPoisson.RevisedRingWindow
public import NHBandPoisson.ColumnRingDensity

/-! Scales at the two ends of C.6. The smooth transition has width
of order 1/η cells. Its two-step enlargement fits into the regular
window because W η² tends to infinity. -/

@[expose] public noncomputable section

open Filter
open NHBandPoisson.RevisedOpen
open scoped Topology

namespace NHBandPoisson.RevisedRing

def windowWidth (η : ℝ) := ⌈2/η⌉₊
def innerRadius {n : ℕ} (W : ℕ) (T η : ℝ) (_ : Fin n) := T * η * W

structure Large (W : ℕ) (δ T η : ℝ) : Prop where
  width : 1 < W
  pos : 0 < η
  linear : 1 ≤ W*η
  small : (T+10)*η ≤ δ/48
  cells : 2 ≤ (W:ℝ)*δ/4
  quadratic : 1 ≤ η^2*((W:ℝ)*δ/4)

variable {W n : ℕ} {δ T η : ℝ}

theorem windowWidth_pos (hη : 0 < η) : 0 < windowWidth η :=
  Nat.ceil_pos.mpr (by positivity)

theorem windowWidth_bound (hη : 0 < η) : 2/(windowWidth η:ℝ) ≤ η := by
  have hm : 0 < (windowWidth η:ℝ) := by exact_mod_cast windowWidth_pos hη
  rw [div_le_iff₀ hm,mul_comm η]
  exact (div_le_iff₀ hη).mp (Nat.le_ceil _)

theorem Large.enlargement (h : Large W δ T η) (hδ : δ ≤ 1) (i : Fin n) :
    outer (windowWidth η) (innerRadius W T η) i ≤ (T+10)*η*W := by
  have hη := h.pos
  have hm : (windowWidth η:ℝ) ≤ 2/η+1 :=
    (Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ 2/η)).le
  have hw : 1 ≤ η^2*(W:ℝ) := by
    have hl : (W:ℝ)*δ/4 ≤ (W:ℝ) := by
      linarith [mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) W) hδ, Nat.cast_nonneg (α:=ℝ) W]
    exact h.quadratic.trans (mul_le_mul_of_nonneg_left hl (sq_nonneg _))
  have hx : 2/η ≤ 2*(η*W) := (div_le_iff₀ hη).mpr (by linarith only [hw])
  unfold outer innerRadius
  linarith only [hm, hx, h.linear]

theorem large_eventually (hδ : 0 < δ) (hT : 0 ≤ T) :
    ∀ᶠ W : ℕ in atTop, Large W δ T (columnEta W) := by
  have hη : Tendsto columnEta atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)
      (eventually_columnLog.mono fun _ h ↦ columnEta_le_rate h) tendsto_columnDensityRate
  have ht : Tendsto (fun W : ℕ ↦ Real.log (2*(W:ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  have hw : Tendsto (fun W : ℕ ↦ (W:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 1, eventually_columnLog, ht.eventually_ge_atTop (4/δ),
    hw.eventually_ge_atTop (8/δ), hη.eventually (gt_mem_nhds
      (by positivity : (0:ℝ) < (δ/48)/(T+10)))] with W hW hl hlog hbound hs
  have hp : 0 < W := by omega
  have hp' : 0 < (W:ℝ) := by positivity
  have he : (W:ℝ)⁻¹ ≤ columnEta W := columnInv_le_eta hp hl
  have hz : 0 < columnEta W := lt_of_lt_of_le (by positivity : 0 < (W:ℝ)⁻¹) he
  refine ⟨hW,hz,?_,?_,?_,?_⟩
  · rw [mul_comm]
    exact (div_le_iff₀ hp').mp (by rw [one_div]; exact he)
  · rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < T+10)).mp hs.le
  · linarith only [(div_le_iff₀ hδ).mp hbound]
  · rw [columnEta,Real.sq_sqrt (div_nonneg (zero_le_one.trans hl) hp'.le)]
    field_simp
    linarith only [(div_le_iff₀ hδ).mp hlog]

def rateConstant (δ T : ℝ) :=
  8*T/δ^2 + mixedCost δ (switchCost δ T) * (1+Real.exp (32*T/δ))

theorem mixedCost_nonneg (hδ : 0 < δ) (κ : ℝ) : 0 ≤ mixedCost δ κ := by
  have hh := diagonalCap_pos hδ
  have hp : 0 ≤ signPrice (1/16) (diagonalCap δ) := sq_nonneg _
  unfold mixedCost
  positivity

theorem rateConstant_pos (hδ : 0 < δ) (hT : 0 < T) : 0 < rateConstant δ T := by
  have hm := mixedCost_nonneg hδ (switchCost δ T)
  unfold rateConstant
  positivity

theorem localCost_bound (n : ℕ) (hδ : 0 < δ) (hT : 0 < T) (hη : 0 < η) (hη' : η ≤ 1) :
    localCost n δ T (switchCost δ T) η ≤ rateConstant δ T * (η + η^3*n) := by
  let K := mixedCost δ (switchCost δ T)
  let L := Real.exp (32*T/δ)
  have hk : 0 ≤ K := mixedCost_nonneg hδ _
  have hl : 0 < L := Real.exp_pos _
  have hm : η^2 ≤ η := by nlinarith
  have he : 8*(T*η)/δ^2 = (8*T/δ^2)*η := by ring
  change 8*(T*η)/δ^2 + K*η^2*(1+L*η*n) ≤ (8*T/δ^2+K*(1+L))*(η+η^3*n)
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left hm hk,
    show 0 ≤ (8*T/δ^2+K)*η^3*n by positivity, show 0 ≤ K*L*η by positivity]

end NHBandPoisson.RevisedRing
