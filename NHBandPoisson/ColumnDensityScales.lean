module

public import NHBandPoisson.GrowingDensityReferenceRing
public import NHBandPoisson.ColumnSpectralTail
public import NHBandPoisson.PoissonColumnOnePoint

/-! Bandwidth and length scales in Appendix C.7. -/

@[expose] public noncomputable section

open Filter
open scoped Topology ENNReal

namespace NHBandPoisson

def columnEta (W : ℕ) := Real.sqrt (Real.log (2 * (W : ℝ)) / W)

/-- The size of the error in (1.2). -/
def columnDensityRate (W : ℕ) := columnEta W * Real.log (2 * (W : ℝ)) ^ 2

theorem columnDensityRate_eq {W : ℕ} (hW : 1 ≤ W) :
    columnDensityRate W = (W : ℝ) ^ (-(1/2 : ℝ)) * Real.log (2 * (W : ℝ)) ^ (5/2 : ℝ) := by
  have hw : (1 : ℝ) ≤ W := by exact_mod_cast hW
  have hl : 0 ≤ Real.log (2 * (W : ℝ)) := Real.log_nonneg (by linarith)
  rw [columnDensityRate, columnEta, Real.sqrt_div hl, Real.rpow_neg (by positivity),
    ← Real.sqrt_eq_rpow, show (5 / 2 : ℝ) = 1 / 2 + ((2 : ℕ) : ℝ) by norm_num,
    Real.rpow_add_of_nonneg hl (by norm_num) (by positivity), ← Real.sqrt_eq_rpow, Real.rpow_natCast]
  ring

theorem eventually_columnLog : ∀ᶠ W : ℕ in atTop, 1 ≤ Real.log (2 * (W : ℝ)) :=
  (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop
    (by norm_num : (0 : ℝ) < 2))).eventually_ge_atTop 1

theorem tendsto_columnDensityRate : Tendsto columnDensityRate atTop (𝓝 0) := by
  have ht : Tendsto (fun W : ℕ ↦ 2 * (W : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  have h := ((isLittleO_log_rpow_rpow_atTop (5/2)
    (by norm_num : (0 : ℝ) < 1/2)).tendsto_div_nhds_zero.comp ht).const_mul ((2 : ℝ) ^ (1/2 : ℝ))
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with W hw
  simp only [Function.comp_apply, columnDensityRate_eq hw, Real.mul_rpow (show (0:ℝ) ≤ 2 by norm_num)
    (Nat.cast_nonneg W), Real.rpow_neg (Nat.cast_nonneg W)]
  have h₂ : 0 < (2 : ℝ) ^ (1/2 : ℝ) := by positivity
  field_simp

theorem columnEta_le_rate {W : ℕ} (hl : 1 ≤ Real.log (2 * (W : ℝ))) :
    columnEta W ≤ columnDensityRate W :=
  le_mul_of_one_le_right (Real.sqrt_nonneg _) (one_le_pow₀ hl)

theorem columnInv_le_eta {W : ℕ} (hW : 1 ≤ W) (hl : 1 ≤ Real.log (2 * (W : ℝ))) :
    (W : ℝ)⁻¹ ≤ columnEta W := by
  have hw : (1 : ℝ) ≤ W := by exact_mod_cast hW
  have hw' : (0 : ℝ) < W := by linarith
  apply Real.le_sqrt_of_sq_le
  rw [← one_div, div_pow, one_pow]
  apply (div_le_div_of_nonneg_left zero_le_one hw' (le_self_pow₀ hw (by decide : (2:ℕ) ≠ 0))).trans
  exact div_le_div_of_nonneg_right hl hw'.le

theorem columnInv_fifth_le_rate {W : ℕ} (hW : 1 ≤ W) (hl : 1 ≤ Real.log (2 * (W : ℝ))) :
    (W : ℝ)⁻¹ ^ 5 ≤ columnDensityRate W := by
  have hw : (1 : ℝ) ≤ W := by exact_mod_cast hW
  exact (pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ hw) (by decide : (5:ℕ) ≠ 0)).trans
    ((columnInv_le_eta hW hl).trans (columnEta_le_rate hl))

theorem columnRing_error_scale {W n : ℕ} (hW : 1 ≤ W) {A : ℝ}
    (hl : 1 ≤ Real.log (2 * (W : ℝ)))
    (hn : (n : ℝ) ≤ A * ((W : ℝ) * Real.log (2 * (W : ℝ)))) :
    columnEta W + columnEta W ^ 3 * n ≤ (1 + A) * columnDensityRate W := by
  have hw : (0 : ℝ) < W := by exact_mod_cast (show 0 < W from hW)
  have hs : columnEta W ^ 2 = Real.log (2 * (W : ℝ)) / W :=
    Real.sq_sqrt (div_nonneg (zero_le_one.trans hl) hw.le)
  rw [add_mul,one_mul]
  apply add_le_add (columnEta_le_rate hl)
  calc
    _ ≤ columnEta W ^ 3 * (A * ((W : ℝ) * Real.log (2 * (W : ℝ)))) :=
      mul_le_mul_of_nonneg_left hn (pow_nonneg (Real.sqrt_nonneg _) _)
    _ = A * columnDensityRate W := by
      rw [pow_succ, hs, columnDensityRate]
      field_simp

theorem exists_columnLongRing_error {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) :
    ∃ K>0, ∃ C>0, ∀ κ≥K, ∀ W : ℕ, 0<W → ∀ n ≥ growingDensityReferenceRingBlocks κ W, ∀ z∈bulk δ,
      |(finiteRingDensity W n z).toReal-
        bulkMeanDensityLimit W z|≤C*(W:ℝ)⁻¹^5 := by
  obtain ⟨C,hC,c,hc,hRate⟩ := exists_bulkMeanDensityLimit_rate hδ hδ'
  refine ⟨641/(8*c),by positivity,C,hC,?_⟩
  intro κ hκ W hW n hn z hz
  have hκ₀ : 0<κ := (show 0<641/(8*c) by positivity).trans_le hκ
  let L := n
  let w := (W:ℝ)
  let l := Real.log (2*w)
  have hw : 0<w := by unfold w; positivity
  have hW₁ : 1≤w := by unfold w; exact_mod_cast Nat.succ_le_iff.mpr hW
  have hLog : Real.log w≤l := Real.log_le_log hw (by linarith)
  have hLog₀ : 0≤Real.log w := Real.log_nonneg hW₁
  obtain ⟨hL',hSize',_⟩ := growingDensityReferenceRingBlocks_bounds hκ₀ hW
  have hL : 6 ≤ L := hL'.trans hn
  have hSize := hSize'.trans (Nat.cast_le.mpr hn)
  have hCL : 641≤8*c*κ := (div_le_iff₀ (by positivity : 0<8*c)).mp hκ |>.trans_eq (mul_comm _ _)
  have hExp : -c*(L:ℝ)/w≤-(641:ℝ)*Real.log w := by
    apply (div_le_iff₀ hw).mpr
    have hPost : (8*κ)*(w*l)≤(L:ℝ) := hSize
    have hOne : (641:ℝ)*Real.log w≤8*c*κ*l :=
      (mul_le_mul_of_nonneg_right hCL hLog₀).trans (mul_le_mul_of_nonneg_left hLog (by positivity))
    have h₁ := mul_le_mul_of_nonneg_left hPost hc.le
    have h₂ := mul_le_mul_of_nonneg_right hOne hw.le
    nlinarith only [h₁,h₂]
  change |(finiteRingDensity W L z).toReal-bulkMeanDensityLimit W z|≤_
  calc
    _ ≤ C*w^636*Real.exp (-c*(L:ℝ)/w) := hRate W hW L hL z hz
    _ ≤ C*w^636*Real.exp (-(641:ℝ)*Real.log w) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp) (by positivity)
    _ = C*w⁻¹^5 := by
      rw [show Real.exp (-(641:ℝ)*Real.log w)=(w^641)⁻¹ by
        rw [neg_mul,Real.exp_neg,show (641:ℝ)=((641:ℕ):ℝ) from rfl,Real.exp_nat_mul,Real.exp_log hw],
        show (641:ℕ)=636+5 from rfl,pow_add,mul_inv_rev,inv_pow]
      calc
        _ = (w^636*(w^636)⁻¹)*(C*(w^5)⁻¹) := by ac_rfl
        _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero _ hw.ne'),one_mul]

end NHBandPoisson

