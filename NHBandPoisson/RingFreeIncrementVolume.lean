module

public import NHBandPoisson.IncrementMeasure
public import NHBandPoisson.QuadraticOpenBulkPrecision
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Free increments and the pinned log profile have the same Lebesgue normalization. -/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Matrix

namespace NHBandPoisson

variable {n : ℕ}
local notation "V" => (Fin n → ℝ)
local notation "T" => RingIncrements (n+1)

def ringFreeIncrements (x : T) : V := fun i ↦ x.val i.castSucc

theorem continuous_ringFreeIncrements : Continuous (ringFreeIncrements (n:=n)) :=
  continuous_pi fun i ↦ (continuous_apply i.castSucc).comp continuous_subtype_val

private def freePinnedDifferenceMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  (openIncrementDifferenceMatrix n).submatrix id Fin.succ

private theorem det_freePinnedDifferenceMatrix (n : ℕ) : (freePinnedDifferenceMatrix n).det=1 := by
  have hT : (freePinnedDifferenceMatrix n).IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    have hij' : i.val < j.val := hij
    have h₁ : j.succ≠i.succ := (Fin.succ_injective _).ne hij.ne'
    have h₂ : j.succ≠i.castSucc := by
      intro h
      have he := congrArg Fin.val h
      change j.val+1=i.val at he
      omega
    simp [freePinnedDifferenceMatrix,openIncrementDifferenceMatrix,h₁,h₂]
  rw [Matrix.det_of_isLowerTriangular _ hT]
  have h (i : Fin n) : i.succ≠i.castSucc := by
    intro h
    have he := congrArg Fin.val h
    change i.val+1=i.val at he
    omega
  simp [freePinnedDifferenceMatrix,openIncrementDifferenceMatrix,h]

theorem map_pinnedIncrementMeasure_ringFreeIncrements (n : ℕ) :
    (pinnedIncrementMeasure n).map ringFreeIncrements=volume := by
  let A := freePinnedDifferenceMatrix n
  let L := A.toLin'
  have hA (x : Fin n → ℝ) : L x=ringFreeIncrements (pinnedIncrementEquiv n x) := by
    funext i
    change (A *ᵥ x) i=logMassIncrements (pinnedRealProfile x) i.castSucc
    have hNext : finRotate (n+1) i.castSucc=i.succ := finRotate_of_lt i.isLt
    rw [logMassIncrements,hNext]
    rw [← openIncrementDifferenceMatrix_mulVec n (pinnedRealProfile x) i]
    change (∑ j : Fin n, openIncrementDifferenceMatrix n i j.succ*x j)=
      ∑ j : Fin (n+1), openIncrementDifferenceMatrix n i j*pinnedRealProfile x j
    rw [Fin.sum_univ_succ]
    simp only [pinnedRealProfile_at_zero,mul_zero,zero_add,pinnedRealProfile_succ]
  unfold pinnedIncrementMeasure
  rw [Measure.map_map continuous_ringFreeIncrements.measurable (pinnedIncrementEquiv n).continuous.measurable,
    show ringFreeIncrements ∘ pinnedIncrementEquiv n=(L : (Fin n → ℝ) → (Fin n → ℝ)) from
      funext fun x ↦ (hA x).symm]
  have hD : L.det=1 := by
    unfold L
    rw [LinearMap.det_toLin',det_freePinnedDifferenceMatrix]
  have hDet : L.det≠0 := hD.symm ▸ one_ne_zero
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hDet,hD,inv_one,abs_one,ENNReal.ofReal_one,one_smul]

end NHBandPoisson
