module

public import NHBandPoisson.CrossoverPositiveDefectVolterraTransfer
public import NHBandPoisson.CrossoverPositiveAugmentedRowLocality
public import NHBandPoisson.GinibreRingClosedFrameEnergy

/-! Only neighboring physical rows are affected when a positive
transfer is cut. The retained rows agree with the clipped frame. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "X" => GinibreHermitianComponent (k+1) → RingIncrements (l+1)
local notation "next" => finRotate (l+1)
local notation "prev" => Equiv.symm (finRotate (l+1))

def crossoverPositiveFrameDefectSites (D : Finset J) : Finset J :=
  D ∪ D.map (next).toEmbedding

def crossoverPositiveFrameDefectRows (D : Finset J) : Finset J :=
  let T := crossoverPositiveFrameDefectSites D
  T ∪ T.map (next).toEmbedding ∪ T.map (prev).toEmbedding

theorem card_crossoverPositiveFrameDefectRows_le (D : Finset J) :
    (crossoverPositiveFrameDefectRows D).card ≤ 6*D.card := by
  let T := crossoverPositiveFrameDefectSites D
  have hT : T.card ≤ 2*D.card := by
    unfold T crossoverPositiveFrameDefectSites
    exact (Finset.card_union_le _ _).trans_eq (by simp [two_mul])
  have hU : (T ∪ T.map (next).toEmbedding).card ≤ 2*T.card :=
    (Finset.card_union_le _ _).trans_eq (by simp [two_mul])
  change (T ∪ T.map (next).toEmbedding ∪ T.map (prev).toEmbedding).card ≤ 6*D.card
  refine (Finset.card_union_le _ _).trans ?_
  simp only [Finset.card_map]
  omega

theorem notMem_positive_increments_near_of_notMem_frameDefectRows {D : Finset J} {i j : J}
    (hi : i ∉ crossoverPositiveFrameDefectRows D) (hj : cyclicBlockDistance i j ≤ 1) :
    prev j ∉ D ∧ j ∉ D := by
  let T := crossoverPositiveFrameDefectSites D
  have hT : j ∉ T := by
    intro hjT
    apply hi
    change i ∈ T ∪ T.map (next).toEmbedding ∪ T.map (prev).toEmbedding
    rcases ginibre_cyclicBlockDistance_le_one_cases i j hj with he | he | he
    · subst j
      exact Finset.mem_union_left _ (Finset.mem_union_left _ hjT)
    · exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨j,hjT,by
      change prev j = i
      rw [he,Equiv.symm_apply_apply]⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_map.mpr ⟨j,hjT,by
          change next j = i
          rw [he,Equiv.apply_symm_apply]⟩))
  exact ⟨fun h => hT (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨prev j,h,Equiv.apply_symm_apply (next) j⟩)),
    fun h => hT (Finset.mem_union_left _ h)⟩

def crossoverPhysicalFrameClippedForward (x : X) (D : Finset J) (i : J) : M :=
  (crossoverPositiveClippedTransfer (ginibreFrameClosedTangentField x) D i).val

def crossoverPhysicalFrameClippedBackward (x : X) (D : Finset J) (i : J) : M :=
  (crossoverPhysicalFrameClippedForward x D (prev i))⁻¹

theorem crossoverPhysicalFrameClipped_agrees_near_retained
    (x : X) (D : Finset J) {i j : J}
    (hi : i ∉ crossoverPositiveFrameDefectRows D) (hj : cyclicBlockDistance i j ≤ 1) :
    ginibrePhysicalFrameBackward x j = crossoverPhysicalFrameClippedBackward x D j ∧
    ginibrePhysicalFrameForward x j = crossoverPhysicalFrameClippedForward x D j := by
  obtain ⟨hPrev,hj₀⟩ := notMem_positive_increments_near_of_notMem_frameDefectRows hi hj
  obtain ⟨hg,hh⟩ := ginibreFramePhysicalPrefix_relative_fields x j
  unfold ginibrePhysicalFrameBackward ginibrePhysicalFrameForward
  rw [hg,hh]
  simp only [crossoverPhysicalFrameClippedBackward,crossoverPhysicalFrameClippedForward,
    crossoverPositiveClippedTransfer,ite_eq_right hPrev,ite_eq_right hj₀]
  exact ⟨rfl,rfl⟩

theorem crossoverPhysicalFrameClipped_locally_small
    (x : X) (D : Finset J) {d : ℝ} (hd : 0 ≤ d) (hd₁ : d ≤ 1)
    (hSize : ∀ i ∉ D, ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i) ≤ d/8) (i : J) :
    ‖crossoverPhysicalFrameClippedBackward x D i-1‖ ≤ d ∧
      ‖crossoverPhysicalFrameClippedForward x D i-1‖ ≤ d := by
  constructor
  · unfold crossoverPhysicalFrameClippedBackward crossoverPhysicalFrameClippedForward crossoverPositiveClippedTransfer
    split_ifs with hi
    · simpa only [Units.val_one,inv_one,sub_self,norm_zero] using hd
    · have h := hSize (prev i) hi
      have hs := h.trans (div_le_div_of_nonneg_right hd₁ (by norm_num : (0:ℝ) ≤ 8))
      exact (norm_ginibreFrameTriangular_and_inv_sub_one_le_size _ hs).2.trans (by linarith only [h])
  · unfold crossoverPhysicalFrameClippedForward crossoverPositiveClippedTransfer
    split_ifs with hi
    · simpa only [Units.val_one,sub_self,norm_zero] using hd
    · have h := hSize i hi
      have hs := h.trans (div_le_div_of_nonneg_right hd₁ (by norm_num : (0:ℝ) ≤ 8))
      exact (norm_ginibreFrameTriangular_and_inv_sub_one_le_size _ hs).1.trans (by linarith only [h,hd])

end NHBandPoisson
