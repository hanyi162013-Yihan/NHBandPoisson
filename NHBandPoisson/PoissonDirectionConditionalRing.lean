module

public import NHBandPoisson.PoissonDirectionConditionalArc
public import NHBandPoisson.PoissonDirectionRingMax

/-! The test operator can be indexed by the actual periodic neighborhood.
The change of labels, including a possible wrap around the cut, preserves
the restricted norm, the energy event, and the squared Hilbert–Schmidt norm. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped Matrix Fin.CommRing Fin.NatCast

namespace NHBandPoisson

variable {W L n : ℕ} {a : Fin n} {I : Type*} [Fintype I]

def directionRingWindow (r : Fin L) (v : BandVector W L) :
    EuclideanSpace ℂ (DirectionRingIndex W r) :=
  WithLp.toLp 2 (fun j ↦ v j.val)

def directionRingClippedSquare {r : Fin L} (w : ℂ) (c : ℝ)
    (A : Matrix I (DirectionRingIndex W r) ℂ) (v : BandVector W L) : ℝ :=
  if periodicColumnEnergy w v r ≤ 1-c then
    ‖A.toEuclideanLin (directionRingWindow r v)‖^2 / ‖directionRingWindow r v‖^2 else 0

theorem directionRingWindow_sq (hW : 0<W) (hL : 3≤L) (r : Fin L) (v : BandVector W L) :
    ‖directionRingWindow r v‖^2 = neighborhoodMass v r := by
  rw [EuclideanSpace.norm_sq_eq]
  exact rowSupportMass_eq_neighborhoodMass hW hL (r,⟨0,hW⟩) v

namespace RevisedCoreArc

variable (B : RevisedCoreArc (Adjacent (ℓ:=L)) n)

def directionTest (ha : ¬ revisedCoreEnd a)
    (A : Matrix I (DirectionRingIndex W (B.block a)) ℂ) :
    Matrix I (RevisedCoreIndex W a) ℂ :=
  A.submatrix id (B.directionEquiv W ha)

theorem directionTest_mass (ha : ¬ revisedCoreEnd a)
    (A : Matrix I (DirectionRingIndex W (B.block a)) ℂ) :
    matrixSquareMass (B.directionTest ha A) = matrixSquareMass A :=
  (B.directionEquiv W ha).sum_comp (fun j ↦ ∑ i, ‖A i j‖^2)

theorem directionTest_clipped (hW : 0<W) (hL : 3≤L) (ha : ¬ revisedCoreEnd a)
    (A : Matrix I (DirectionRingIndex W (B.block a)) ℂ) (w : ℂ) (c : ℝ) (v : BandVector W L) :
    directionClippedSquare w c (B.directionTest ha A) (revisedCoreWindow a (v ∘ B.site W)) =
      directionRingClippedSquare w c A v := by
  let u := revisedCoreWindow a (v ∘ B.site W)
  let U := directionRingWindow (B.block a) v
  have hnorm : ‖u‖^2 = ‖U‖^2 := by
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    exact (B.directionEquiv W ha).sum_comp (fun j ↦ ‖U j‖^2)
  have henergy : directionEnergy w u = periodicColumnEnergy w v (B.block a) := by
    rw [directionEnergy,hnorm,show ‖U‖^2 = _ from directionRingWindow_sq hW hL _ v]
    rfl
  have hact : (B.directionTest ha A).toEuclideanLin u = A.toEuclideanLin U := by
    ext i : 1
    exact (B.directionEquiv W ha).sum_comp (fun j ↦ A i j * U j)
  change directionClippedSquare w c (B.directionTest ha A) u = _
  rw [directionClippedSquare,henergy,hact,hnorm]
  rfl

end RevisedCoreArc

theorem exists_directionRingArc (hL : 3≤L) (r : Fin L) (i : Site W L) :
    ∃ B : RevisedCoreArc (Adjacent (ℓ:=L)) L, ∃ a : Fin L, ∃ k : Site W L,
      ¬ revisedCoreEnd a ∧ B.block a=r ∧ B.site W k=i := by
  let : NeZero L := ⟨by omega⟩
  let a : Fin L := ⟨1,by omega⟩
  let B := RevisedCoreArc.cyclic (r-a) (le_refl L)
  have he (j : Fin L) : B.block j = j+(r-a) := by
    change boxIntervalBlockEmbedding 0 (show 0+L≤L by omega) j + (r-a) = _
    rw [show boxIntervalBlockEmbedding 0 (show 0+L≤L by omega) j = j from
      Fin.ext (Nat.zero_add _)]
  refine ⟨B,a,(i.1-(r-a),i.2),?_,?_,?_⟩
  · simp only [revisedCoreEnd,a]
    omega
  · rw [he]
    abel
  · exact Prod.ext ((he _).trans (sub_add_cancel _ _)) rfl

end NHBandPoisson
