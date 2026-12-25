module

public import NHBandPoisson.GinibreFrameMassJacobian
public import NHBandPoisson.GinibreActualFrameLinearTrace

/-! The product prefix used by the moment theorem and the recursive
Schur frame have exactly the same physical relative increments. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

variable {k n : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "X" => HermitianMatrixCoordinates k
local notation "U" => (GinibreHermitianComponent k → RingIncrements (n+1))
local notation "I" => Fin (n+1)

theorem ginibreFrameUnitPath_eq_triangularPrefix (n : ℕ) (H : Mˣ)
    (f : Fin (n+1) → X) (i : Fin (n+1)) :
    ginibreFrameUnitPath n H (f ∘ Fin.castSucc) i=H*ginibreFrameTriangularPrefix f i := by
  induction n generalizing H with
  | zero =>
    have hi : i=0 := Fin.ext (by have h := i.isLt; omega)
    subst i
    simp [ginibreFrameTriangularPrefix,ginibreFramePrefix]
  | succ n ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rw [ginibreFrameUnitPath_zero]
      have h : ginibreFrameTriangularPrefix f (0:Fin (n+1+1))=1 := rfl
      rw [h,mul_one]
    · rw [ginibreFrameUnitPath,Fin.cons_succ]
      have hTail : Fin.tail (f ∘ Fin.castSucc)=Fin.tail f ∘ Fin.castSucc := by
        funext j
        apply congrArg f
        rfl
      rw [hTail,ih]
      unfold ginibreFrameTriangularPrefix
      rw [List.ofFn_succ,List.prod_cons,mul_assoc]
      rfl

theorem ginibreFrameAnchoredPrefix_eq_unitPath (x : U) (i : I) :
    let y := (ginibreFrameSuccessiveClosure n k (ginibreFrameTangentFreeCoordinates x)).1
    ginibreFrameAnchoredPrefix x i=(ginibreFrameUnitPath n 1 y i).val := by
  intro y
  have hy : ginibreFrameCloseCoordinates y ∘ Fin.castSucc=y := by
    funext j
    simp only [Function.comp_apply,ginibreFrameCloseCoordinates,Fin.snoc_castSucc]
  have h := ginibreFrameUnitPath_eq_triangularPrefix n (1:Mˣ) (ginibreFrameCloseCoordinates y) i
  rw [hy,one_mul] at h
  exact (congrArg Units.val h).symm

theorem ginibreFramePhysicalPrefix_relative_fields {k l : ℕ}
    (x : GinibreHermitianComponent (k+1) → RingIncrements (l+1)) (i : Fin (l+1)) :
    let H := ginibreFramePhysicalPrefix x
    let f (j : Fin (l+1)) := ginibreFrameTriangular (ginibreFrameClosedTangentField x j)
    let e := finRotate (l+1)
    (H i)⁻¹*H (e.symm i)=(f (e.symm i))⁻¹ ∧ (H i)⁻¹*H (e i)=f i := by
  intro H f e
  simp only [H,ginibreFramePhysicalPrefix_relative,ginibreFrameAnchoredPrefix_eq_unitPath]
  exact ginibreFrameRelativeIncrements_of_closedTangent x i

end NHBandPoisson
