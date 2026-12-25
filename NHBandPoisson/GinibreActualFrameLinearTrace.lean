module

public import NHBandPoisson.GinibreSpecialLinearTrace
public import NHBandPoisson.GinibreFrameClosedCoordinates

/-! The actual cyclic frame chart supplies the two relative increments
in the scalar determinant and their summed trace bounds. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "next" => finRotate (l+1)
local notation "prev" => Equiv.symm (finRotate (l+1))


private theorem ginibre_val_units_inv_eq_matrix_inv (f : Mˣ) : (f⁻¹).val=f.val⁻¹ := by
  symm
  apply Matrix.inv_eq_right_inv
  change (f*f⁻¹).val=(1:Mˣ).val
  rw [mul_inv_cancel]

theorem ginibreFrameRelativeIncrements_of_closedTangent
    (x : GinibreHermitianComponent (k+1) → RingIncrements (l+1)) (i : J) :
    let y := (ginibreFrameSuccessiveClosure l (k+1) (ginibreFrameTangentFreeCoordinates x)).1
    let H := ginibreFrameUnitPath l 1 y
    let f (j : J) := ginibreFrameTriangular (ginibreFrameClosedTangentField x j)
    (H i).val⁻¹*(H (prev i)).val=(f (prev i))⁻¹ ∧
      (H i).val⁻¹*(H (next i)).val=f i := by
  intro y H f
  let e := finRotate (l+1)
  have hF (j : J) : (frameMassIncrement e H j).val=f j := ginibreFrameCloseCoordinates_increment y j
  have hBack : (H i)⁻¹*H (e.symm i)=(frameMassIncrement e H (e.symm i))⁻¹ := by
    rw [frameMassIncrement,Equiv.apply_symm_apply]
    group
  have h := congrArg (fun u : Mˣ ↦ u.val) hBack
  refine ⟨?_,?_⟩
  · simpa only [Units.val_mul,ginibre_val_units_inv_eq_matrix_inv,hF] using h
  · simpa only [frameMassIncrement,Units.val_mul,ginibre_val_units_inv_eq_matrix_inv] using hF i

theorem ginibreActualFrameLinearTrace_le
    (x : GinibreHermitianComponent (k+1) → RingIncrements (l+1))
    (hSize : ∀ i j, |(ginibreFrameClosedTangentField x i).1 j/2|≤1) :
    let y := ginibreFrameClosedTangentField x
    let H := ginibreFrameUnitPath l 1
      (ginibreFrameSuccessiveClosure l (k+1) (ginibreFrameTangentFreeCoordinates x)).1
    let g (i : J) := (H i).val⁻¹*(H (prev i)).val
    let h (i : J) := (H i).val⁻¹*(H (next i)).val
    let E := ∑ i, ∑ j, ((y i).1 j/2)^2
    let B := GinibreSpecialLinearBlocks.sum (fun i ↦
      (ginibreSpecialLinearFrameBlocks (g i-1) (h i-1)).map Matrix.trace)
    ‖B.leftMean‖≤4*E ∧ ‖B.rightMean‖≤4*E ∧ ‖B.topLeft‖≤4*E ∧
      ‖B.topRight‖≤4*E ∧ ‖B.bottomLeft‖≤4*E ∧ ‖B.bottomRight‖≤4*E := by
  intro y H g h E B
  let f (i : J) := ginibreFrameTriangular (y i)
  let e := finRotate (l+1)
  have hg (i : J) : g i=(f (e.symm i))⁻¹ := (ginibreFrameRelativeIncrements_of_closedTangent x i).1
  have hh (i : J) : h i=f i := (ginibreFrameRelativeIncrements_of_closedTangent x i).2
  unfold B
  simp only [hg,hh]
  exact ginibreSpecialLinearFrameBlocks_closedTangent_trace_bounds x hSize e.symm (Equiv.refl _)

end NHBandPoisson
