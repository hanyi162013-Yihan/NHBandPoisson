module

public import PeriodicBands.SelectedRowMarginal
public import PeriodicBands.SubmodularSubsetRetention

/-! # Graph-volume retention by an actual deterministic row subset -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]

def rowSubsetMatrix (D : Matrix ι ι ℂ) (S : Finset ι) : Matrix ι ι ℂ :=
  fun i j => if i ∈ S then D i j else 0

theorem selectedRowGram_eq_masked_gram (D : Matrix ι ι ℂ) (S : Finset ι) :
    selectedRowGram D S = 1 + (rowSubsetMatrix D S).conjTranspose * rowSubsetMatrix D S := by
  classical
  ext i j
  simp only [selectedRowGram, Matrix.add_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  congr 1
  calc
    (∑ k ∈ S, star (D k i) * D k j) = ∑ k : ι, if k ∈ S then star (D k i) * D k j else 0 := by simp
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : k ∈ S <;> simp [rowSubsetMatrix, hk]

theorem selectedRowGraphValue_eq_masked_graph_volume (D : Matrix ι ι ℂ) (S : Finset ι) :
    selectedRowGraphValue D S = graphLogVolume (rowSubsetMatrix D S) := by
  rw [graphLogVolume_eq_half_log_gramEnergy]
  unfold selectedRowGraphValue BernoulliLinearAlgebra.gramEnergy
  rw [selectedRowGram_eq_masked_gram]

theorem rowSubsetMatrix_univ (D : Matrix ι ι ℂ) : rowSubsetMatrix D Finset.univ = D := by
  ext i j
  simp [rowSubsetMatrix]

theorem selectedRowGraphValue_univ (D : Matrix ι ι ℂ) :
    selectedRowGraphValue D Finset.univ = graphLogVolume D := by
  rw [selectedRowGraphValue_eq_masked_graph_volume, rowSubsetMatrix_univ]

theorem selectedRowGraphValue_nonneg (D : Matrix ι ι ℂ) (S : Finset ι) :
    0 ≤ selectedRowGraphValue D S := by
  rw [selectedRowGraphValue_eq_masked_graph_volume]
  exact graphLogVolume_nonneg _

theorem exists_row_subset_retaining_graph_volume (D : Matrix ι ι ℂ) (k : ℕ) (hk : k ≤ Fintype.card ι) :
    ∃ I : Finset ι, I.card = k ∧ (k : ℝ) * graphLogVolume D ≤
      (Fintype.card ι : ℝ) * graphLogVolume (rowSubsetMatrix D I) := by
  obtain ⟨I, _, hCard, hRetain⟩ := diminishing_returns_subset_retention
    (selectedRowGraphValue_diminishing_returns D) (selectedRowGraphValue_empty D)
      Finset.univ k (by simpa using hk)
  refine ⟨I, hCard, ?_⟩
  simpa only [selectedRowGraphValue_univ, selectedRowGraphValue_eq_masked_graph_volume, rowSubsetMatrix_univ,
    Finset.card_univ] using hRetain

end PeriodicBands
