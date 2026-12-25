module

public import NHBandPoisson.ExpandedPartitionGeometry

/-! Mark threshold in the residue test. In the long-path regime the
threshold is divided by W so that its product with W is constant. -/

@[expose] public noncomputable section

namespace NHBandPoisson

def expandedPartitionThreshold (W L : ℕ) (c : ℝ) :=
  if poissonAspectRoot W L ^ 3 ≤ (W:ℝ) then c else c / (W:ℝ)

theorem expandedPartitionThreshold_pos {W : ℕ} (hw : 1 ≤ W) (L : ℕ) {c : ℝ} (hc : 0 < c) :
    0 < expandedPartitionThreshold W L c := by
  unfold expandedPartitionThreshold
  split <;> positivity

theorem expandedPartitionThreshold_mul {W : ℕ} (hw : 1 ≤ W) (L : ℕ) (c : ℝ) :
    expandedPartitionThreshold W L c * W = c * expandedPartitionMark W L := by
  unfold expandedPartitionThreshold expandedPartitionMark
  split
  · rfl
  · rw [div_mul_cancel₀ _ (by positivity : (W:ℝ) ≠ 0),mul_one]

end NHBandPoisson
