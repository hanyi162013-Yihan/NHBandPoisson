module

public import NHBandPoisson.OpenActualCutMargin

/-! Convert distances in blocks to distances between scalar sites
and the first or last retained site at a cut. -/

@[expose] public section

namespace NHBandPoisson

variable {W r : ℕ}

def siteDistanceToIntervalEnds (a : Site W r) : ℕ :=
  min (a.1.val*W+a.2.val) ((r-1-a.1.val)*W+(W-1-a.2.val))

def openIntervalSiteCutMargin (ℓ s : ℕ) (a : Site W r) : ℕ :=
  min (if s=0 then ℓ*W else a.1.val*W+a.2.val)
    (if s+r=ℓ then ℓ*W else (r-1-a.1.val)*W+(W-1-a.2.val))

private theorem min_sites_le {A B L R : ℕ} (hL : A≤(L+1)*W) (hR : B≤(R+1)*W) :
    min A B ≤ (min L R+1)*W := by
  by_cases h : L≤R
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans hL
  · rw [min_eq_right (le_of_not_ge h)]
    exact (min_le_right _ _).trans hR

theorem siteDistanceToIntervalEnds_le (a : Site W r) :
    siteDistanceToIntervalEnds a ≤ (blockDistanceToIntervalEnds a.1+1)*W := by
  apply min_sites_le
  · rw [Nat.succ_mul]
    exact Nat.add_le_add_left a.2.isLt.le _
  · rw [Nat.succ_mul]
    exact Nat.add_le_add_left (by omega) _

theorem openIntervalSiteCutMargin_le (ℓ s : ℕ) (a : Site W r) :
    openIntervalSiteCutMargin ℓ s a ≤ (openIntervalCutMargin ℓ s a.1+1)*W := by
  apply min_sites_le
  · by_cases h : s=0
    · rw [ite_eq_left h,ite_eq_left h]
      exact Nat.mul_le_mul_right W (by omega)
    · rw [ite_eq_right h,ite_eq_right h,Nat.succ_mul]
      exact Nat.add_le_add_left a.2.isLt.le _
  · by_cases h : s+r=ℓ
    · rw [ite_eq_left h,ite_eq_left h]
      exact Nat.mul_le_mul_right W (by omega)
    · rw [ite_eq_right h,ite_eq_right h,Nat.succ_mul]
      exact Nat.add_le_add_left (by omega) _

theorem exp_blockRate_le_siteRate (hW : 0<W) {b : ℝ} (hb : 0≤b)
    {D H : ℕ} (hDist : H≤(D+1)*W) :
    Real.exp (-b*(D:ℝ)/W) ≤ Real.exp b*Real.exp (-b*(H:ℝ)/(W:ℝ)^2) := by
  have hw : 1≤(W:ℝ) := by exact_mod_cast hW
  have hw' : 0<(W:ℝ) := zero_lt_one.trans_le hw
  have hR : (H:ℝ)≤((D:ℝ)+1)*(W:ℝ) := by exact_mod_cast hDist
  have hW₂ : (W:ℝ)≤(W:ℝ)^2 := by nlinarith only [mul_le_mul_of_nonneg_right hw hw'.le]
  have h : (H:ℝ)/(W:ℝ)^2≤(D:ℝ)/W+1 := by
    apply (div_le_iff₀ (sq_pos_of_pos hw')).mpr
    calc
      _ ≤ (D:ℝ)*(W:ℝ)+(W:ℝ)^2 := by nlinarith only [hR,hW₂]
      _ = _ := by field_simp
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hB := mul_le_mul_of_nonneg_left h hb
  calc
    _ ≤ -b*(D:ℝ)/W+(b*((D:ℝ)/W+1)-b*((H:ℝ)/(W:ℝ)^2)) :=
      le_add_of_nonneg_right (sub_nonneg.mpr hB)
    _ = _ := by ring

end NHBandPoisson
