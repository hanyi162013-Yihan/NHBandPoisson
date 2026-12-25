module

public import Mathlib.Topology.UnitInterval
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.Order.Floor.Ring

/-! Dyadic lower approximations of unit-interval times are compatible
with adjacent grid increments and converge to the original times. -/

@[expose] public noncomputable section

open Filter Metric
open scoped Topology

namespace NHBandPoisson

def unitDyadicGrid (m : ℕ) (i : Fin (2^m+1)) : unitInterval :=
  ⟨(i.val:ℝ)/(2:ℝ)^m,div_nonneg (Nat.cast_nonneg _) (by positivity),
    (div_le_one₀ (by positivity)).mpr (by
      exact_mod_cast Nat.le_of_lt_succ i.isLt)⟩

@[simp] theorem unitDyadicGrid_val (m : ℕ) (i : Fin (2^m+1)) :
    (unitDyadicGrid m i:ℝ) = (i.val:ℝ)/(2:ℝ)^m := rfl

theorem monotone_unitDyadicGrid (m : ℕ) : Monotone (unitDyadicGrid m) := by
  intro i j hij
  change ((i.val:ℝ)/(2:ℝ)^m) ≤ ((j.val:ℝ)/(2:ℝ)^m)
  exact div_le_div_of_nonneg_right (by exact_mod_cast hij) (by positivity)

@[simp] theorem unitDyadicGrid_zero (m : ℕ) : unitDyadicGrid m 0 = 0 := by
  apply Subtype.ext
  simp

@[simp] theorem unitDyadicGrid_last (m : ℕ) : unitDyadicGrid m (Fin.last (2^m)) = 1 := by
  apply Subtype.ext
  change ((2^m:ℕ):ℝ)/(2:ℝ)^m = 1
  rw [Nat.cast_pow,Nat.cast_ofNat,div_self (by positivity)]

theorem dist_unitDyadicGrid_adjacent (m : ℕ) (i : Fin (2^m)) :
    dist (unitDyadicGrid m i.succ) (unitDyadicGrid m i.castSucc) = ((2:ℝ)^m)⁻¹ := by
  change |((i.val+1:ℕ):ℝ)/(2:ℝ)^m-(i.val:ℝ)/(2:ℝ)^m| = _
  rw [← sub_div,Nat.cast_add,Nat.cast_one,add_sub_cancel_left,one_div,abs_of_nonneg (by positivity)]

def unitDyadicIndex (m : ℕ) (t : unitInterval) : Fin (2^m+1) :=
  ⟨⌊(2:ℝ)^m*(t:ℝ)⌋₊,Nat.lt_succ_of_le (Nat.floor_le_of_le (by
    simpa only [Nat.cast_pow,Nat.cast_ofNat,mul_one] using
      mul_le_mul_of_nonneg_left t.2.2 (show 0 ≤ (2:ℝ)^m by positivity)))⟩

def unitDyadicLower (m : ℕ) (t : unitInterval) : unitInterval :=
  unitDyadicGrid m (unitDyadicIndex m t)

theorem unitDyadicLower_le (m : ℕ) (t : unitInterval) :
    unitDyadicLower m t ≤ t := by
  change ((⌊(2:ℝ)^m*(t:ℝ)⌋₊:ℕ):ℝ)/(2:ℝ)^m ≤ (t:ℝ)
  rw [div_le_iff₀ (by positivity),mul_comm (t:ℝ)]
  exact Nat.floor_le (mul_nonneg (by positivity) t.2.1)

theorem dist_unitDyadicLower_le (m : ℕ) (t : unitInterval) :
    dist (unitDyadicLower m t) t ≤ ((2:ℝ)^m)⁻¹ := by
  change |(unitDyadicLower m t:ℝ)-(t:ℝ)| ≤ _
  have hT : (unitDyadicLower m t:ℝ) ≤ t := unitDyadicLower_le m t
  rw [abs_of_nonpos (sub_nonpos.mpr hT),neg_sub]
  unfold unitDyadicLower
  rw [unitDyadicGrid_val,← one_div]
  apply (le_div_iff₀ (by positivity)).mpr
  have hF := Nat.lt_floor_add_one ((2:ℝ)^m*(t:ℝ))
  have hE : (unitDyadicIndex m t).val = ⌊(2:ℝ)^m*(t:ℝ)⌋₊ := rfl
  rw [hE,sub_mul,div_mul_cancel₀ _ (by positivity),mul_comm (t:ℝ)]
  linarith

theorem tendsto_unitDyadicLower (t : unitInterval) :
    Tendsto (fun m : ℕ ↦ unitDyadicLower m t) atTop (𝓝 t) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun _ ↦ dist_nonneg) (fun m ↦ dist_unitDyadicLower_le m t)
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).inv_tendsto_atTop)

private theorem floor_two_mul (x : ℝ) (hx : 0 ≤ x) :
    ⌊2*x⌋₊ = 2*⌊x⌋₊ ∨ ⌊2*x⌋₊ = 2*⌊x⌋₊+1 := by
  have h₁ := Nat.floor_le hx
  have h₂ := Nat.lt_floor_add_one x
  have h₃ := Nat.floor_le (show 0 ≤ 2*x by positivity)
  have h₄ := Nat.lt_floor_add_one (2*x)
  have hLo : 2*⌊x⌋₊ ≤ ⌊2*x⌋₊ := by
    apply Nat.le_floor
    push_cast
    linarith
  have hHi : ⌊2*x⌋₊ < 2*⌊x⌋₊+2 := by
    exact_mod_cast (show (⌊2*x⌋₊:ℝ) < (2:ℝ)*(⌊x⌋₊:ℝ)+2 by linarith)
  omega

theorem unitDyadicIndex_succ_val (m : ℕ) (t : unitInterval) :
    (unitDyadicIndex (m+1) t).val = 2*(unitDyadicIndex m t).val ∨
      (unitDyadicIndex (m+1) t).val = 2*(unitDyadicIndex m t).val+1 := by
  unfold unitDyadicIndex
  change ⌊(2:ℝ)^(m+1)*(t:ℝ)⌋₊ = 2*⌊(2:ℝ)^m*(t:ℝ)⌋₊ ∨
    ⌊(2:ℝ)^(m+1)*(t:ℝ)⌋₊ = 2*⌊(2:ℝ)^m*(t:ℝ)⌋₊+1
  rw [show (2:ℝ)^(m+1)*(t:ℝ) = 2*((2:ℝ)^m*(t:ℝ)) by rw [pow_succ]; ring]
  exact floor_two_mul _ (mul_nonneg (by positivity) t.2.1)

theorem unitDyadicIndex_le_add_one {m : ℕ} {s t : unitInterval}
    (hst : s ≤ t) (hd : dist t s ≤ ((2:ℝ)^m)⁻¹) :
    (unitDyadicIndex m t).val ≤ (unitDyadicIndex m s).val+1 := by
  have hs : (s:ℝ) ≤ (t:ℝ) := hst
  change |(t:ℝ)-(s:ℝ)| ≤ _ at hd
  rw [abs_of_nonneg (sub_nonneg.mpr hs),← one_div,le_div_iff₀ (by positivity)] at hd
  have h := Nat.lt_floor_add_one ((2:ℝ)^m*(s:ℝ))
  have hF := Nat.floor_le (show 0 ≤ (2:ℝ)^m*(t:ℝ) from mul_nonneg (by positivity) t.2.1)
  have hN : (⌊(2:ℝ)^m*(t:ℝ)⌋₊:ℕ) < ⌊(2:ℝ)^m*(s:ℝ)⌋₊+2 := by
    exact_mod_cast (show (⌊(2:ℝ)^m*(t:ℝ)⌋₊:ℝ) < (⌊(2:ℝ)^m*(s:ℝ)⌋₊:ℝ)+2 by
      rw [sub_mul,mul_comm (t:ℝ),mul_comm (s:ℝ)] at hd
      linarith)
  exact Nat.le_of_lt_succ hN

theorem monotone_unitDyadicIndex (m : ℕ) : Monotone (unitDyadicIndex m) := fun _ _ h ↦
  Nat.floor_mono (mul_le_mul_of_nonneg_left h (by positivity))

theorem monotone_unitDyadicLower_mesh (t : unitInterval) :
    Monotone (fun m : ℕ ↦ unitDyadicLower m t) := by
  apply monotone_nat_of_le_succ
  intro m
  have h : 2*(unitDyadicIndex m t).val ≤ (unitDyadicIndex (m+1) t).val := by
    rcases unitDyadicIndex_succ_val m t with h | h <;> omega
  change ((unitDyadicIndex m t).val:ℝ)/(2:ℝ)^m ≤ ((unitDyadicIndex (m+1) t).val:ℝ)/(2:ℝ)^(m+1)
  rw [show (2:ℝ)^(m+1) = (2:ℝ)^m*2 from pow_succ _ _,le_div_iff₀ (by positivity)]
  have he : ((unitDyadicIndex m t).val:ℝ)/(2:ℝ)^m*((2:ℝ)^m*2) = 2*(unitDyadicIndex m t).val := by
    field_simp
  rw [he]
  exact_mod_cast h

end NHBandPoisson
