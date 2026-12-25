module

public import NHBandPoisson.GinibreFrameAdditiveClosure

/-! The free Hermitian array and the zero-sum tangent coordinates are
measurably equivalent, including the reconstructed closing increments. -/

@[expose] public noncomputable section

namespace NHBandPoisson

variable {k l : ℕ}
local notation "K" => GinibreHermitianComponent k
local notation "X" => Fin l→HermitianMatrixCoordinates k
local notation "T" => RingIncrements (l+1)

def ginibreFrameTangentIncrementsOfFree (x : X) (p : K) : T :=
  ⟨Fin.snoc (fun i ↦ ginibreHermitianTangentComponent (x i) p)
      (-∑ i,ginibreHermitianTangentComponent (x i) p),by
    change (∑ i,Fin.snoc (fun i ↦ ginibreHermitianTangentComponent (x i) p)
      (-∑ i,ginibreHermitianTangentComponent (x i) p) i)=0
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc,Fin.snoc_last,add_neg_cancel]⟩

theorem ginibreFrameTangentIncrementsOfFree_castSucc (x : X) (p : K) (i : Fin l) :
    (ginibreFrameTangentIncrementsOfFree x p).val i.castSucc=ginibreHermitianTangentComponent (x i) p := by
  exact Fin.snoc_castSucc (α:=fun _ : Fin (l+1) ↦ ℝ) (-∑ j,ginibreHermitianTangentComponent (x j) p)
    (fun j ↦ ginibreHermitianTangentComponent (x j) p) i

theorem ginibreFrameTangentIncrementsOfFree_last (x : X) (p : K) :
    (ginibreFrameTangentIncrementsOfFree x p).val (Fin.last l)=-∑ j,ginibreHermitianTangentComponent (x j) p := by
  exact Fin.snoc_last (α:=fun _ : Fin (l+1) ↦ ℝ) (-∑ j,ginibreHermitianTangentComponent (x j) p)
    (fun j ↦ ginibreHermitianTangentComponent (x j) p)

theorem continuous_ginibreFrameTangentIncrementsOfFree :
    Continuous (ginibreFrameTangentIncrementsOfFree (k:=k) (l:=l)) := by
  refine continuous_pi fun p ↦ Continuous.subtype_mk ?_ _
  apply continuous_pi
  intro i
  have h (i : Fin l) : Continuous (fun x : X ↦ ginibreHermitianTangentComponent (x i) p) :=
    (ginibreHermitianTangentComponentLinear p).toContinuousLinearMap.continuous.comp (continuous_apply i)
  change Continuous (fun x : X ↦ (ginibreFrameTangentIncrementsOfFree x p).val i)
  induction i using Fin.lastCases with
  | last =>
    simp_rw [ginibreFrameTangentIncrementsOfFree_last]
    exact (continuous_finsetSum _ fun i _ ↦ h i).neg
  | cast i =>
    simp_rw [ginibreFrameTangentIncrementsOfFree_castSucc]
    exact h i

def ginibreFrameTangentFreeEquiv (k l : ℕ) :
    (GinibreHermitianComponent k→RingIncrements (l+1)) ≃ᵐ (Fin l→HermitianMatrixCoordinates k) where
  toFun := ginibreFrameTangentFreeCoordinates
  invFun := ginibreFrameTangentIncrementsOfFree
  left_inv x := by
    funext p
    apply Subtype.ext
    funext i
    have h (j : Fin l) : ginibreHermitianTangentComponent (ginibreFrameTangentFreeCoordinates x j) p=(x p).val j.castSucc :=
      ginibreHermitianTangentComponent_tangentField x p j.castSucc
    induction i using Fin.lastCases with
    | cast j => rw [ginibreFrameTangentIncrementsOfFree_castSucc,h]
    | last =>
      have hSum := (x p).property
      change (∑ i,(x p).val i)=0 at hSum
      rw [Fin.sum_univ_castSucc] at hSum
      rw [ginibreFrameTangentIncrementsOfFree_last]
      simp_rw [h]
      exact (eq_neg_of_add_eq_zero_right hSum).symm
  right_inv x := by
    funext i
    change ginibreHermitianTangentOfComponents (fun p ↦ (ginibreFrameTangentIncrementsOfFree x p).val i.castSucc)=x i
    simp_rw [ginibreFrameTangentIncrementsOfFree_castSucc,ginibreHermitianTangentOfComponents_component]
  measurable_toFun := measurable_ginibreFrameTangentFreeCoordinates
  measurable_invFun := continuous_ginibreFrameTangentIncrementsOfFree.measurable

end NHBandPoisson
