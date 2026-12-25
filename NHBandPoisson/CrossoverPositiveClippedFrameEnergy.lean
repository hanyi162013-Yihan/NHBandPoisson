module

public import NHBandPoisson.CrossoverPositivePhysicalDefectSites
public import NHBandPoisson.CrossoverPositiveClippedTrace

/-! The retained frame has the original quadratic local energy.
The trace error from restoring closure charges only the deleted sites. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "X" => GinibreHermitianComponent (k+1) → RingIncrements (l+1)
local notation "prev" => Equiv.symm (finRotate (l+1))

theorem ginibreRingClippedFrame_sum_size_sq_le (x : X) (D : Finset J)
    (hSmall : ∀ i ∉ D, ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i) ≤ 1/8) :
    let y := crossoverPositiveClippedCoordinates (ginibreFrameClosedTangentField x) D
    (∑ i, (ginibreRingScalarFrameSize (crossoverPhysicalFrameClippedBackward x D)
      (crossoverPhysicalFrameClippedForward x D) i)^2) ≤ 160*ginibreFrameFieldEnergy y := by
  intro y
  let s (i : J) := ginibreFrameCoordinateSize (y i)
  have hSmall' (i : J) : s i ≤ 1/8 := by
    by_cases hi : i∈D
    · simp [s,y,crossoverPositiveClippedCoordinates,hi,ginibreFrameCoordinateSize,
        ginibreComplexFrobeniusSq,hermitianMatrixOfCoordinates]
    · simpa only [s,y,crossoverPositiveClippedCoordinates,ite_eq_right hi] using hSmall i hi
  have hLocal (i : J) :
      (ginibreRingScalarFrameSize (crossoverPhysicalFrameClippedBackward x D)
        (crossoverPhysicalFrameClippedForward x D) i)^2 ≤
        128*(s (prev i))^2+32*(s i)^2 := by
    have hBack := (norm_ginibreFrameTriangular_and_inv_sub_one_le_size _ (hSmall' (prev i))).2
    have hForward := (norm_ginibreFrameTriangular_and_inv_sub_one_le_size _ (hSmall' i)).1
    simp only [y,ginibreFrameTriangular_crossoverPositiveClippedCoordinates] at hBack hForward
    have h := pow_le_pow_left₀ (add_nonneg (norm_nonneg _) (norm_nonneg _)) (add_le_add hBack hForward) 2
    exact h.trans (by nlinarith only [sq_nonneg (8*s (prev i)-4*s i)])
  have hPerm : (∑ i, (s (prev i))^2)=(∑ i, (s i)^2) := Equiv.sum_comp prev (fun i => (s i)^2)
  refine (Finset.sum_le_sum (fun i _ => hLocal i)).trans_eq ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hPerm]
  have hE : (∑ i, (s i)^2)=ginibreFrameFieldEnergy y :=
    Finset.sum_congr rfl (fun i _ => ginibreFrameCoordinateSize_sq _)
  rw [hE]
  ring

theorem ginibreRingClippedFrame_linear_trace_le (x : X) (D : Finset J)
    (hSmall : ∀ i ∉ D, ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i) ≤ 1/8) :
    let y := crossoverPositiveClippedCoordinates (ginibreFrameClosedTangentField x) D
    let c := ∑ i∈D, (1+crossoverPositiveDefectSiteCost (ginibreFrameClosedTangentField x i)/
      schurScalarCoercivityConstant)
    let B (i : J) := ginibreSpecialLinearFrameBlocks
      (crossoverPhysicalFrameClippedBackward x D i-1) (crossoverPhysicalFrameClippedForward x D i-1)
    let E := 4*(ginibreFrameFieldEnergy y + (k+1:ℝ)*c/2)
    ‖∑ i, (B i).leftMean.trace‖≤E ∧ ‖∑ i, (B i).rightMean.trace‖≤E ∧
      ‖∑ i, (B i).topLeft.trace‖≤E ∧ ‖∑ i, (B i).topRight.trace‖≤E ∧
      ‖∑ i, (B i).bottomLeft.trace‖≤E ∧ ‖∑ i, (B i).bottomRight.trace‖≤E := by
  intro y c B E
  have hClosed (i : F) : ∑ j, (ginibreFrameClosedTangentField x j).1 i = 0 :=
    ginibreFrameCloseCoordinates_diag_sum_zero _ _
  have hSize (i : J) (hi : i∉D) (j : F) : |(ginibreFrameClosedTangentField x i).1 j/2|≤1 := by
    have h := (abs_ginibreHermitianTangentComponent_le_size (ginibreFrameClosedTangentField x i) (.inl j)).trans
      (hSmall i hi)
    change |(ginibreFrameClosedTangentField x i).1 j| ≤ 1/8 at h
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [h]
  obtain ⟨hf,hi⟩ := norm_sum_trace_crossoverPositiveClippedTransfer_minus_one_le
    (ginibreFrameClosedTangentField x) D hClosed hSize
  let L := ginibreFrameFieldEnergy y+(k+1:ℝ)*c/2
  have hL : 0 ≤ L := add_nonneg (ginibreFrameFieldEnergy_nonneg y)
    (div_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
      add_nonneg zero_le_one (div_nonneg (crossoverPositiveDefectSiteCost_nonneg _)
        schurScalarCoercivityConstant_pos.le))) (by norm_num))
  have hDiag : (∑ i, ∑ j : F, ((y i).1 j/2)^2) ≤ ginibreFrameFieldEnergy y :=
    sum_ginibreFrameDiagonalLogSquares_le_energy y
  have hF : ‖∑ i, (crossoverPhysicalFrameClippedForward x D i-1).trace‖ ≤ L :=
    hf.trans (add_le_add_left hDiag _)
  have hB : ‖∑ i, (crossoverPhysicalFrameClippedBackward x D i-1).trace‖ ≤ L := by
    unfold crossoverPhysicalFrameClippedBackward
    rw [Equiv.sum_comp prev (fun i => ((crossoverPhysicalFrameClippedForward x D i)⁻¹-1).trace)]
    exact hi.trans (add_le_add_left hDiag _)
  let g (i : J) := crossoverPhysicalFrameClippedBackward x D i-1
  let f (i : J) := crossoverPhysicalFrameClippedForward x D i-1
  have h := sum_trace_ginibreSpecialLinearFrameBlocks g f
  have hBounds := ginibreSpecialLinearFormula_trace_bounds (∑ i, (g i).trace) (∑ i, (f i).trace) hL hB hF
  rw [← h] at hBounds
  exact hBounds

end NHBandPoisson
