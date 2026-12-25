module

public import PeriodicBands.GraphVolumeProduct
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! # Positive row-Gram matrices and inverse order under row inclusion -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def selectedRowGram (D : Matrix ι κ ℂ) (S : Finset ι) : Matrix κ κ ℂ :=
  1 + ∑ i ∈ S, Matrix.vecMulVec (star (D i)) (D i)

theorem selectedRowGram_posDef (D : Matrix ι κ ℂ) (S : Finset ι) :
    (selectedRowGram D S).PosDef := by
  apply Matrix.PosDef.one.add_posSemidef
  apply Matrix.nonneg_iff_posSemidef.mp
  exact Finset.sum_nonneg (fun i _ => (Matrix.posSemidef_vecMulVec_star_self (D i)).nonneg)

theorem selectedRowGram_mono (D : Matrix ι κ ℂ) {S T : Finset ι} (hST : S ⊆ T) :
    selectedRowGram D S ≤ selectedRowGram D T := by
  unfold selectedRowGram
  apply add_le_add le_rfl
  exact Finset.sum_le_sum_of_subset_of_nonneg hST
    (fun i _ _ => (Matrix.posSemidef_vecMulVec_star_self (D i)).nonneg)

theorem selectedRowGram_insert (D : Matrix ι κ ℂ) {S : Finset ι} {i : ι} (hi : i ∉ S) :
    selectedRowGram D (insert i S) = selectedRowGram D S + Matrix.vecMulVec (star (D i)) (D i) := by
  unfold selectedRowGram
  rw [Finset.sum_insert hi]
  abel

theorem selectedRowGram_inverse_antitone (D : Matrix ι κ ℂ) {S T : Finset ι} (hST : S ⊆ T) :
    (selectedRowGram D T)⁻¹ ≤ (selectedRowGram D S)⁻¹ := by
  have h := CStarAlgebra.antitoneOn_ringInverse
    (selectedRowGram_posDef D S).isStrictlyPositive (selectedRowGram_posDef D T).isStrictlyPositive
    (selectedRowGram_mono D hST)
  simpa only [← Matrix.nonsing_inv_eq_ringInverse] using h

end PeriodicBands
