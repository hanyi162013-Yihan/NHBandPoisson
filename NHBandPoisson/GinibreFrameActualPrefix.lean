module

public import NHBandPoisson.GinibreFrameConditionalWeights
public import NHBandPoisson.GinibreFramePrefixShearBounds
public import NHBandPoisson.GinibreFrameSmoothClosedLikelihood
public import NHBandPoisson.BoxResolventMoments

/-! The partial products of the actual successively closed field obey
the frozen-row recursion under the tangent-law coordinates. -/

@[expose] public noncomputable section

open MeasureTheory Matrix

namespace NHBandPoisson

section

variable {k n : ℕ}
local notation "X" => HermitianMatrixCoordinates k
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "U" => (GinibreHermitianComponent k → RingIncrements (n+1))

def ginibreFrameActualTangentPrefix (x : U) (i : Fin (n+1)) : Mˣ :=
  ginibreFrameTriangularPrefix (ginibreFrameCloseCoordinates
    (ginibreFrameSuccessiveClosure n k (ginibreFrameTangentFreeCoordinates x)).1) i

theorem measurable_ginibreFrameActualTangentPrefix_val (i : Fin (n+1)) :
    Measurable (fun x : U ↦ (ginibreFrameActualTangentPrefix x i).val) := by
  let y (x : U) := ginibreFrameCloseCoordinates
    (ginibreFrameSuccessiveClosure n k (ginibreFrameTangentFreeCoordinates x)).1
  have hy : Measurable y := measurable_ginibreFrameCloseCoordinates.comp
    ((measurable_ginibreFrameSuccessiveClosure n k).fst.comp measurable_ginibreFrameTangentFreeCoordinates)
  have h (x : U) : (ginibreFrameActualTangentPrefix x i).val =
      (List.ofFn (fun j ↦ ginibreFrameTriangular (ginibreFramePrefix (y x) i j))).prod := by
    let e := Units.coeHom M
    change e (List.ofFn _).prod=_
    rw [map_list_prod,List.map_ofFn]
    rfl
  simp_rw [h]
  apply measurable_ginibreFrameOrderedMatrixProd
  intro j
  let a : Fin (n+1) := ⟨j.val,j.isLt.trans i.isLt⟩
  exact continuous_ginibreFrameTriangular_allRanks.measurable.comp ((measurable_pi_apply a).comp hy)

theorem measurable_ginibreFrameActualTangentPrefix_inv_val (i : Fin (n+1)) :
    Measurable (fun x : U ↦ ((ginibreFrameActualTangentPrefix x i)⁻¹ : Mˣ).val) := by
  simp only [ginibreFrameMatrixUnits_inv_val]
  exact measurable_complexMatrixInverse.comp (measurable_ginibreFrameActualTangentPrefix_val i)

end

section

variable {k n : ℕ}
local notation "I" => Fin (n+1)
local notation "D" => Fin k
local notation "U" => (GinibreHermitianComponent (k+1) → RingIncrements (n+1))

theorem ginibreFrameClosedTangentField_eq_extendFrozenRow (x : U) :
    let y := ginibreTangentRowSplit k n x
    let a := fun i : Fin n ↦ ginibreTangentFrozenDiagonal y.1 i.castSucc
    let z := fun i : Fin n ↦ star (ginibreTangentConjugateShearRow y.2 i.castSucc)
    let u := (ginibreFrameSuccessiveClosure n k
      (ginibreFrameTangentFreeCoordinates (ginibreTangentFrozenLeadingComponents y.1))).1
    ginibreFrameClosedTangentField x = ginibreFrameExtendClosedRow a u z := by
  intro y a z u
  let P := ginibreFrameTangentFreeCoordinates (ginibreTangentFrozenLeadingComponents y.1)
  have h := ginibreTangentFreeCoordinates_rankReadout_frozen x
  change ginibreFrameRankReadout (ginibreFrameTangentFreeCoordinates x) = (P,(a,z)) at h
  have he : ginibreFrameRankAssemble P a z=ginibreFrameTangentFreeCoordinates x := by
    have heq := congrArg (fun r : (Fin n → HermitianMatrixCoordinates k) ×
        ((Fin n → ℝ) × (Fin n → D → ℂ)) ↦ ginibreFrameRankAssemble r.1 r.2.1 r.2.2) h.symm
    exact heq.trans (ginibreFrameRankAssemble_readout _)
  unfold ginibreFrameClosedTangentField
  rw [← he,ginibreFrameSuccessiveClosure_assemble,ginibreFrameExtendClosedRow_eq_close]
  rfl

set_option maxHeartbeats 3500000 in
theorem ginibreFrameActualTangentPrefix_eq_row (x : U) (i : I) :
    let e : (D ⊕ Fin 1) ≃ Fin (k+1) := finSumFinEquiv
    let y := ginibreTangentRowSplit k n x
    let a := fun j : Fin n ↦ ginibreTangentFrozenDiagonal y.1 j.castSucc
    let H := ginibreFrameActualTangentPrefix (ginibreTangentFrozenLeadingComponents y.1) i
    let η := ginibreTangentConjugateShearRow y.2
    let E := ginibreTangentFrozenClosingWeight y.1
    let c := ginibreFrameRowMeanShift E η
    (ginibreFrameActualTangentPrefix x i).val.submatrix e e =
      ginibreFrameRow H (∑ j, ginibreFramePrefix (ginibreFrameClosingRowLogDiagonal a) i j)
        (∑ j, ginibreFramePrefix (fun t ↦ (η t+c) ᵥ* E t) i j) := by
  intro e y a H η E c
  let z := fun j : Fin n ↦ star (η j.castSucc)
  let u := (ginibreFrameSuccessiveClosure n k
    (ginibreFrameTangentFreeCoordinates (ginibreTangentFrozenLeadingComponents y.1))).1
  have hField : ginibreFrameClosedTangentField x=ginibreFrameExtendClosedRow a u z :=
    ginibreFrameClosedTangentField_eq_extendFrozenRow x
  change (ginibreFrameTriangularPrefix (ginibreFrameClosedTangentField x) i).val.submatrix e e=_
  rw [hField]
  have h := ginibreFrameExtendClosedRow_prefix a u z i
  dsimp only at h
  have hRow : (Fin.snoc (α:=fun _ ↦ D → ℂ) (fun j : Fin n ↦ star (z j)) (-∑ j, star (z j))) = η := by
    simp only [z,star_star]
    exact ginibreTangentConjugateShearRow_snoc y.2
  rw [hRow] at h
  exact h

end

end NHBandPoisson
