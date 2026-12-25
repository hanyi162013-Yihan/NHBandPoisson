module

public import NHBandPoisson.GinibreClosedFrameIncrementBounds
public import NHBandPoisson.GinibreRingScalarLocalRadii

/-! The physical relative-frame deviations and the six first-order trace
sums are bounded by the energy of the true closed chart. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator BigOperators

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "U" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))
local notation "next" => finRotate (l+1)
local notation "prev" => Equiv.symm (finRotate (l+1))

def ginibrePhysicalFrameBackward (x : U) (i : J) : M :=
  (ginibreFramePhysicalPrefix x i)⁻¹*ginibreFramePhysicalPrefix x (prev i)

def ginibrePhysicalFrameForward (x : U) (i : J) : M :=
  (ginibreFramePhysicalPrefix x i)⁻¹*ginibreFramePhysicalPrefix x (next i)

theorem ginibreRingClosedFrame_local_size (x : U)
    (hSmall : ∀ i, ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i)≤1/8) (i : J) :
    let s (j : J) := ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x j)
    ‖ginibrePhysicalFrameBackward x i-1‖≤8*s (prev i) ∧
      ‖ginibrePhysicalFrameForward x i-1‖≤4*s i := by
  intro s
  obtain ⟨hBack,hForward⟩ := ginibreFramePhysicalPrefix_relative_fields x i
  unfold ginibrePhysicalFrameBackward ginibrePhysicalFrameForward
  rw [hBack,hForward]
  exact ⟨(norm_ginibreFrameTriangular_and_inv_sub_one_le_size _ (hSmall (prev i))).2,
    (norm_ginibreFrameTriangular_and_inv_sub_one_le_size _ (hSmall i)).1⟩

theorem ginibreRingClosedFrame_sum_size_sq_le (x : U)
    (hSmall : ∀ i, ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i)≤1/8) :
    (∑ i, (ginibreRingScalarFrameSize (ginibrePhysicalFrameBackward x) (ginibrePhysicalFrameForward x) i)^2)≤
      160*ginibreFrameFieldEnergy (ginibreFrameClosedTangentField x) := by
  let s (j : J) := ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x j)
  have hLocal (i : J) :
      (ginibreRingScalarFrameSize (ginibrePhysicalFrameBackward x) (ginibrePhysicalFrameForward x) i)^2≤
        128*(s (prev i))^2+32*(s i)^2 := by
    obtain ⟨hBack,hForward⟩ := ginibreRingClosedFrame_local_size x hSmall i
    have h := pow_le_pow_left₀ (add_nonneg (norm_nonneg _) (norm_nonneg _))
      (add_le_add hBack hForward) 2
    exact h.trans (by nlinarith only [sq_nonneg (8*s (prev i)-4*s i)])
  have hPerm : (∑ i, (s (prev i))^2)=(∑ i, (s i)^2) := Equiv.sum_comp prev (fun i ↦ (s i)^2)
  refine (Finset.sum_le_sum fun i _ ↦ hLocal i).trans_eq ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hPerm]
  have hE : (∑ i, (s i)^2)=ginibreFrameFieldEnergy (ginibreFrameClosedTangentField x) := by
    apply Finset.sum_congr rfl
    intro i _
    exact ginibreFrameCoordinateSize_sq _
  rw [hE]
  ring

theorem ginibreRingClosedFrame_linear_trace_le (x : U)
    (hSmall : ∀ i, ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i)≤1/8) :
    let B (i : J) := ginibreSpecialLinearFrameBlocks
      (ginibrePhysicalFrameBackward x i-1) (ginibrePhysicalFrameForward x i-1)
    let E := 4*ginibreFrameFieldEnergy (ginibreFrameClosedTangentField x)
    ‖∑ i, (B i).leftMean.trace‖≤E ∧ ‖∑ i, (B i).rightMean.trace‖≤E ∧
      ‖∑ i, (B i).topLeft.trace‖≤E ∧ ‖∑ i, (B i).topRight.trace‖≤E ∧
      ‖∑ i, (B i).bottomLeft.trace‖≤E ∧ ‖∑ i, (B i).bottomRight.trace‖≤E := by
  intro B E
  let y := ginibreFrameClosedTangentField x
  let f (i : J) := ginibreFrameTriangular (y i)
  have hSize (i : J) (j : F) : |(y i).1 j/2|≤1 := by
    have h := (abs_ginibreHermitianTangentComponent_le_size (y i) (.inl j)).trans (hSmall i)
    change |(y i).1 j|≤1/8 at h
    rw [abs_div,abs_of_pos (by norm_num : 0<(2:ℝ))]
    linarith only [h]
  have hg (i : J) : ginibrePhysicalFrameBackward x i=(f (prev i))⁻¹ :=
    (ginibreFramePhysicalPrefix_relative_fields x i).1
  have hh (i : J) : ginibrePhysicalFrameForward x i=f i :=
    (ginibreFramePhysicalPrefix_relative_fields x i).2
  have hE : 4*(∑ i,∑ j, ((y i).1 j/2)^2)≤E :=
    mul_le_mul_of_nonneg_left (sum_ginibreFrameDiagonalLogSquares_le_energy y) (by norm_num)
  have h := ginibreSpecialLinearFrameBlocks_closedTangent_trace_bounds x hSize prev (Equiv.refl _)
  dsimp only [Equiv.refl_apply, GinibreSpecialLinearBlocks.sum, GinibreSpecialLinearBlocks.map] at h
  unfold B
  simp_rw [hg,hh]
  exact ⟨h.1.trans hE,h.2.1.trans hE,h.2.2.1.trans hE,h.2.2.2.1.trans hE,
    h.2.2.2.2.1.trans hE,h.2.2.2.2.2.trans hE⟩

end NHBandPoisson
