module

public import PeriodicBands.TiltedBandWeights

/-! # The actual doubly stochastic comparable band profiles of Theorem 1.3 -/

@[expose] public section
noncomputable section
open scoped BigOperators Fin.NatCast
namespace PeriodicBands
open EllipticLaw EllipticLaw.Section4
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

def stepOffset (n W : ℕ) (k : BandStep W) : Fin (n + 1) := (k.val : Fin (n + 1)) - (W : Fin (n + 1))

def OnCompleteBand (n W : ℕ) (i j : Fin (n + 1)) : Prop :=
  ∃ k : BandStep W, j = i + stepOffset n W k

def tiltedBandProfile (n W : ℕ) : Profile (Fin (n + 1)) :=
  fun i j => ∑ k : BandStep W, if j = i + stepOffset n W k then tiltedBandWeight W k else 0

theorem tiltedBandProfile_nonneg (n W : ℕ) (i j : Fin (n + 1)) : 0 ≤ tiltedBandProfile n W i j := by
  apply Finset.sum_nonneg
  intro k hk
  split_ifs
  · exact (tiltedBandWeight_pos W k).le
  · exact le_rfl

theorem tiltedBandProfile_row_sum (n W : ℕ) (i : Fin (n + 1)) :
    (∑ j, tiltedBandProfile n W i j) = 1 := by
  simp only [tiltedBandProfile]
  rw [Finset.sum_comm]
  simpa only [Finset.sum_ite_eq', Finset.mem_univ, if_true] using tiltedBandWeight_sum W

theorem tiltedBandProfile_col_sum (n W : ℕ) (j : Fin (n + 1)) :
    (∑ i, tiltedBandProfile n W i j) = 1 := by
  simp only [tiltedBandProfile]
  rw [Finset.sum_comm]
  have hEq (i : Fin (n + 1)) (k : BandStep W) :
      j = i + stepOffset n W k ↔ i = j - stepOffset n W k := by
    constructor
    · intro h; exact eq_sub_iff_add_eq.mpr h.symm
    · intro h; exact (eq_sub_iff_add_eq.mp h).symm
  simp_rw [hEq]
  simpa only [Finset.sum_ite_eq', Finset.mem_univ, if_true] using tiltedBandWeight_sum W

theorem stepOffset_injective {n W : ℕ} (hSize : 2 * W + 1 ≤ n + 1) :
    Function.Injective (stepOffset n W) := by
  intro k l h
  have hc : (k.val : Fin (n + 1)) = (l.val : Fin (n + 1)) := by
    have hh := congrArg (fun z : Fin (n + 1) => z + (W : Fin (n + 1))) h
    simpa only [stepOffset, sub_add_cancel] using hh
  have hk : k.val < n + 1 := k.isLt.trans_le hSize
  have hl : l.val < n + 1 := l.isLt.trans_le hSize
  have hv := congrArg Fin.val hc
  simp only [Fin.val_natCast, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hl] at hv
  exact Fin.ext hv

theorem tiltedBandProfile_entry {n W : ℕ} (hSize : 2 * W + 1 ≤ n + 1)
    (i j : Fin (n + 1)) (k : BandStep W) (hj : j = i + stepOffset n W k) :
    tiltedBandProfile n W i j = tiltedBandWeight W k := by
  calc
    _ = if j = i + stepOffset n W k then tiltedBandWeight W k else 0 := by
      apply Finset.sum_eq_single k
      · intro l hl hlk
        apply if_neg
        intro hjl
        exact hlk (stepOffset_injective hSize (add_left_cancel (hjl.symm.trans hj)))
      · simp
    _ = _ := if_pos hj

theorem tiltedBandProfile_off_band (n W : ℕ) (i j : Fin (n + 1))
    (h : ¬ OnCompleteBand n W i j) : tiltedBandProfile n W i j = 0 := by
  apply Finset.sum_eq_zero
  intro k hk
  exact if_neg (fun hj => h ⟨k, hj⟩)

theorem tiltedBandProfile_comparable {n W : ℕ} (hW : 0 < W) (hSize : 2 * W + 1 ≤ n + 1)
    (i j : Fin (n + 1)) (hBand : OnCompleteBand n W i j) :
    Real.exp (-8) / (2 * W + 1) ≤ tiltedBandProfile n W i j ∧
      tiltedBandProfile n W i j ≤ Real.exp 8 / (2 * W + 1) := by
  obtain ⟨k, hk⟩ := hBand
  rw [tiltedBandProfile_entry hSize i j k hk]
  exact tiltedBandWeight_comparable hW k

theorem tiltedBandProfile_entry_upper {n W : ℕ} (hW : 0 < W) (hSize : 2 * W + 1 ≤ n + 1)
    (i j : Fin (n + 1)) : tiltedBandProfile n W i j ≤ Real.exp 8 / (2 * W + 1) := by
  by_cases h : OnCompleteBand n W i j
  · exact (tiltedBandProfile_comparable hW hSize i j h).2
  · rw [tiltedBandProfile_off_band n W i j h]
    positivity

end PeriodicBands
