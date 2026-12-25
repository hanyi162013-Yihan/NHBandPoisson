module

public import NHBandPoisson.ExpandedPartitionThreshold

/-! The scale of (7.5) and the residue test. The polynomial width cost
is charged only outside (6.3), where the fourth power of b equals √N.
Within (6.3) the factor √N/W is exactly b. Thus the same elementary
exponential bound applies without choosing subsequences. -/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace NHBandPoisson

def expandedPartitionCost (W L A : ℕ) : ℝ :=
  if poissonAspectRoot W L ^ 3 ≤ (W:ℝ) then 1 else (W:ℝ)^A

def expandedPartitionError (W L A : ℕ) (C d : ℝ) :=
  C * expandedPartitionCost W L A *
    Real.exp (-d*(expandedPartitionDepth W L:ℝ)/W)

/-- Ratio between the number of columns and the residue scale at
threshold c = 1. This dominates the factor √N/s in (7.5). -/
def expandedPartitionFactor (W L : ℕ) :=
  Real.sqrt ((W*L:ℕ):ℝ) / ((expandedPartitionThreshold W L 1)^2 * W)

theorem expandedPartitionFactor_ge {W : ℕ} (hw : 1 ≤ W) (L : ℕ) :
    Real.sqrt ((W*L:ℕ):ℝ) / expandedPartitionMark W L ≤ expandedPartitionFactor W L := by
  have hp := expandedPartitionThreshold_pos hw L zero_lt_one
  unfold expandedPartitionFactor
  apply div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity)
  have ht : expandedPartitionThreshold W L 1 ≤ 1 := by
    unfold expandedPartitionThreshold
    split
    · exact le_rfl
    · exact one_div_le_one_div_of_le zero_lt_one (by exact_mod_cast hw) |>.trans (by norm_num)
  rw [sq,mul_assoc,expandedPartitionThreshold_mul hw,one_mul]
  exact mul_le_of_le_one_left (expandedPartitionMark_pos hw L).le ht

theorem expandedPartitionError_nonneg (W L A : ℕ) {C : ℝ} (hC : 0 ≤ C) (d : ℝ) :
    0 ≤ expandedPartitionError W L A C d := by
  unfold expandedPartitionError expandedPartitionCost
  split <;> positivity

private theorem expandedPartitionCost_bound {W L : ℕ} (hw : 1 ≤ W) (hl : 1 ≤ L)
    (hb : 2 ≤ expandedPartitionScale W L) (A : ℕ) :
    expandedPartitionFactor W L * expandedPartitionCost W L A ≤
      Real.sqrt (expandedPartitionScale W L) ^ (8*(A+2)) := by
  let b := expandedPartitionScale W L
  have ht : 1 ≤ b := (show (1:ℝ) ≤ 2 by norm_num).trans hb
  have h₀ : 0 ≤ b := zero_le_one.trans ht
  have h₁ : 1 ≤ Real.sqrt b := by simpa using Real.sqrt_le_sqrt ht
  have hw' : (0:ℝ) < W := by positivity
  have hu : 1 ≤ poissonAspectRoot W L := ht.trans (min_le_left _ _)
  by_cases h : poissonAspectRoot W L ^ 3 ≤ (W:ℝ)
  · rw [expandedPartitionFactor,expandedPartitionCost,expandedPartitionThreshold,
      ite_eq_left h,ite_eq_left h,one_pow,one_mul,mul_one]
    calc
      _ = b := (expandedPartitionScale_near hw hl h).symm
      _ = (Real.sqrt b)^2 := (Real.sq_sqrt h₀).symm
      _ ≤ _ := pow_le_pow_right₀ h₁ (by omega)
  · let t := Real.sqrt ((W*L:ℕ):ℝ)
    have he : t = (Real.sqrt b)^8 := by
      rw [show 8 = 2*4 by norm_num,pow_mul,Real.sq_sqrt h₀]
      unfold b
      rw [expandedPartitionScale_far hw hl h,expandedPartition_scale_pow]
    have htw : (W:ℝ) ≤ t := by simpa only [one_mul] using (le_div_iff₀ hw').mp hu
    rw [expandedPartitionFactor,expandedPartitionCost,expandedPartitionThreshold,
      ite_eq_right h,ite_eq_right h]
    calc
      _ = t * (W:ℝ)^(A+1) := by
        change t / ((1/(W:ℝ))^2*W) * (W:ℝ)^A = _
        rw [pow_succ _ A]
        field_simp
      _ ≤ t*t^(A+1) := by gcongr
      _ = _ := by rw [he,pow_mul _ 8 (A+2),pow_succ _ (A+1),mul_comm]

theorem tendsto_expandedPartition_error {W L : ℕ → ℕ}
    (hw : ∀ n, 1 ≤ W n) (hl : ∀ n, 1 ≤ L n)
    (ha : Tendsto (fun n ↦ poissonAspectRoot (W n) (L n)) atTop atTop)
    (A : ℕ) {C d : ℝ} (hC : 0 ≤ C) (hd : 0 < d) :
    Tendsto (fun n ↦ expandedPartitionFactor (W n) (L n) *
      expandedPartitionError (W n) (L n) A C d) atTop (𝓝 0) := by
  have hb := tendsto_expandedPartitionScale hw ha
  let k := 8*(A+2)
  have he := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k:ℝ) d hd).comp
    (Real.tendsto_sqrt_atTop.comp hb)).const_mul C
  rw [mul_zero] at he
  refine squeeze_zero' (Eventually.of_forall fun n ↦ mul_nonneg
    ((div_nonneg (Real.sqrt_nonneg _) (expandedPartitionMark_pos (hw n) (L n)).le).trans
      (expandedPartitionFactor_ge (hw n) (L n))) (expandedPartitionError_nonneg _ _ _ hC d)) ?_ he
  filter_upwards [hb.eventually_ge_atTop 2] with n hn
  have hu := expandedPartitionCost_bound (hw n) (hl n) hn A
  have ht := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    (expandedPartitionDepth_ge (hw n) (L n)) (neg_nonpos.mpr hd.le))
  rw [← mul_div_assoc] at ht
  simp only [Function.comp_apply,Real.rpow_natCast]
  unfold expandedPartitionError
  rw [← mul_assoc, mul_left_comm (expandedPartitionFactor _ _) C, mul_assoc C]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul hu ht (Real.exp_nonneg _) (by positivity)) hC

end NHBandPoisson

