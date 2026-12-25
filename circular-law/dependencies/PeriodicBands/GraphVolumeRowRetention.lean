module

public import PeriodicBands.RowGraphWhitening

/-! # The deterministic row choice and volume identities in (C.23) -/

@[expose] public section
noncomputable section
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem exists_retaining_row_set {w : ℕ} (hw : 0 < w) (D : Matrix (Fin w) (Fin w) ℂ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ∃ I : Finset (Fin w), I.card = w - ⌊δ * w⌋₊ ∧
      (1 - δ) * graphLogVolume D ≤ selectedRowGraphValue D I ∧
      graphLogVolume (whitenedComplement D I) = graphLogVolume D - selectedRowGraphValue D I ∧
      graphLogVolume (whitenedComplement D I) ≤ δ * graphLogVolume D := by
  have hwPos : (0 : ℝ) < w := by exact_mod_cast hw
  have hFloor : (⌊δ * w⌋₊ : ℝ) ≤ δ * w := Nat.floor_le (mul_nonneg hδ hwPos.le)
  have hFloorLe : ⌊δ * w⌋₊ ≤ w := by
    have h : (⌊δ * w⌋₊ : ℝ) ≤ w := hFloor.trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hδ1 hwPos.le)
    exact_mod_cast h
  obtain ⟨I, hCard, hRetain⟩ := exists_row_subset_retaining_graph_volume D (w - ⌊δ * w⌋₊)
    (by simpa using Nat.sub_le w ⌊δ * w⌋₊)
  have hRetention : (1 - δ) * graphLogVolume D ≤ selectedRowGraphValue D I := by
    have hRatio : (1 - δ) * (w : ℝ) ≤ (w - ⌊δ * w⌋₊ : ℕ) := by
      rw [Nat.cast_sub hFloorLe]
      nlinarith
    have hScaled := mul_le_mul_of_nonneg_right hRatio (graphLogVolume_nonneg D)
    rw [Fintype.card_fin, ← selectedRowGraphValue_eq_masked_graph_volume] at hRetain
    have hCombined : (w : ℝ) * ((1 - δ) * graphLogVolume D) ≤ (w : ℝ) * selectedRowGraphValue D I := by
      nlinarith
    exact (mul_le_mul_iff_of_pos_left hwPos).mp hCombined
  have hExact : graphLogVolume (whitenedComplement D I) = graphLogVolume D - selectedRowGraphValue D I := by
    linarith [row_graph_volume_exact_complement D I]
  refine ⟨I, hCard, hRetention, hExact, ?_⟩
  rw [hExact]
  nlinarith

end PeriodicBands
