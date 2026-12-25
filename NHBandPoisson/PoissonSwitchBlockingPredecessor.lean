module

public import NHBandPoisson.PoissonSwitchBlockingScale

/-! The growing blocking lengths are asymptotically adjacent on
the multiplicative scale. Each large real length can therefore
be compared to its nearest blocking length below it. -/

@[expose] public noncomputable section

open Filter Function
open scoped Topology

namespace NHBandPoisson

theorem monotone_poissonSwitchBlockingLength : Monotone poissonSwitchBlockingLength := by
  intro n m h
  unfold poissonSwitchBlockingLength
  gcongr

theorem tendsto_poissonSwitchBlockingLength_div_succ :
    Tendsto (fun n : ℕ ↦ (poissonSwitchBlockingLength n:ℝ)/(poissonSwitchBlockingLength (n+1):ℝ))
      atTop (𝓝 1) := by
  have hInv : Tendsto (fun n : ℕ ↦ ((n:ℝ)+1)⁻¹) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).comp (tendsto_add_atTop_nat 1)
    apply h.congr
    intro n
    change (((n+1:ℕ):ℝ)⁻¹) = _
    rw [Nat.cast_add,Nat.cast_one]
  have hRat : Tendsto (fun n : ℕ ↦ (n:ℝ)/((n:ℝ)+1)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x:=(1:ℝ))).sub hInv
    rw [sub_zero] at h
    apply h.congr
    intro n
    field_simp [show (n:ℝ)+1 ≠ 0 by positivity]
    ring
  have hA := tendsto_cast_poissonSwitchBlockingLength_div_pow
  have hB := hA.comp (tendsto_add_atTop_nat 1)
  have h := (hA.div hB one_ne_zero).mul (hRat.pow 8)
  simp only [div_one,one_pow,mul_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hN : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hN' : (n:ℝ)+1 ≠ 0 := by positivity
  have hL : (poissonSwitchBlockingLength (n+1):ℝ) ≠ 0 := by
    apply ne_of_gt
    exact (pow_pos (by positivity : 0 < ((n+1:ℕ):ℝ)) _).trans_le
      (pow_eight_le_cast_poissonSwitchBlockingLength (n+1))
  change (((poissonSwitchBlockingLength n:ℝ)/(n:ℝ)^8)/
    ((poissonSwitchBlockingLength (n+1):ℝ)/((n+1:ℕ):ℝ)^8)) * ((n:ℝ)/((n:ℝ)+1))^8 = _
  rw [Nat.cast_add,Nat.cast_one]
  field_simp [hN,hN',hL]

theorem exists_lt_poissonSwitchBlockingLength (r : ℝ) :
    ∃ n : ℕ, r < (poissonSwitchBlockingLength n:ℝ) :=
  (tendsto_cast_poissonSwitchBlockingLength.eventually (eventually_gt_atTop r)).exists

def poissonSwitchBlockingPredecessor (r : ℝ) : ℕ :=
  Nat.find (exists_lt_poissonSwitchBlockingLength r)-1

theorem poissonSwitchBlockingPredecessor_bounds {r : ℝ} (hr : 0 ≤ r) :
    (poissonSwitchBlockingLength (poissonSwitchBlockingPredecessor r):ℝ) ≤ r ∧
      r < (poissonSwitchBlockingLength (poissonSwitchBlockingPredecessor r+1):ℝ) := by
  let e := exists_lt_poissonSwitchBlockingLength r
  have he : 0 < Nat.find e := by
    apply Nat.pos_of_ne_zero
    intro h
    have he' := Nat.find_spec e
    rw [h] at he'
    have hz : (poissonSwitchBlockingLength 0:ℝ) = 0 := by norm_num [poissonSwitchBlockingLength]
    exact hr.not_gt (hz ▸ he')
  have hFind : poissonSwitchBlockingPredecessor r+1 = Nat.find e := Nat.sub_add_cancel he
  exact ⟨le_of_not_gt (Nat.find_min e (show poissonSwitchBlockingPredecessor r < Nat.find e by omega)),
    hFind ▸ Nat.find_spec e⟩

theorem tendsto_poissonSwitchBlockingPredecessor :
    Tendsto poissonSwitchBlockingPredecessor atTop atTop := by
  apply tendsto_atTop.mpr
  intro n
  filter_upwards [eventually_ge_atTop (0:ℝ),eventually_ge_atTop (poissonSwitchBlockingLength n:ℝ)] with r hr hR
  by_contra! h
  have hle : (poissonSwitchBlockingLength (poissonSwitchBlockingPredecessor r+1):ℝ) ≤
      (poissonSwitchBlockingLength n:ℝ) := by
    exact_mod_cast monotone_poissonSwitchBlockingLength (Nat.succ_le_of_lt h)
  exact (poissonSwitchBlockingPredecessor_bounds hr).2.not_ge (hle.trans hR)

theorem tendsto_poissonSwitchBlockingPredecessor_length_div_self :
    Tendsto (fun r : ℝ ↦ (poissonSwitchBlockingLength (poissonSwitchBlockingPredecessor r):ℝ)/r)
      atTop (𝓝 1) := by
  have hLower := tendsto_poissonSwitchBlockingLength_div_succ.comp tendsto_poissonSwitchBlockingPredecessor
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hLower tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hr
      (poissonSwitchBlockingPredecessor_bounds hr.le).2.le
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    exact (div_le_one hr).mpr (poissonSwitchBlockingPredecessor_bounds hr.le).1

end NHBandPoisson
