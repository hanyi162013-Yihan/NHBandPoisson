module

public import NHBandPoisson.JointConstraintCoarea
public import NHBandPoisson.JointSquareUnlabelled

/-! The free coordinates of the affine eigenpair chart form the
kernel graph, translated by the spectral diagonal. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.Elementwise ENNReal

namespace NHBandPoisson

variable {n : ℕ}

abbrev JointSeparatedCoordinates (S : Fin (n+1) → Fin (n+1) → Prop) :=
  (ℂ × (Fin n → ℂ)) × ((Fin n → ℂ) × (JointOffPivotEntry S → ℂ))

noncomputable def jointSeparatedCoordinatesEquiv (S : Fin (n+1) → Fin (n+1) → Prop)
    [DecidableRel S] (hS : ∀ i j, JointScalarPivot i j → S i j) :
    (JointSupportedEntry S → ℂ) ≃ᵐ JointSeparatedCoordinates S where
  toFun u := jointSplitSpectralCoordinates S (jointSplitChartEntryEquiv S hS u)
  invFun p := (jointSplitChartEntryEquiv S hS).symm
    ((Fin.snoc (α := fun _ : Fin (n+1) ↦ ℂ) p.1.2 p.1.1,p.2.1),p.2.2)
  left_inv u := by
    let e := jointSplitChartEntryEquiv S hS
    let x := e u
    change e.symm ((Fin.snoc (α := fun _ : Fin (n+1) ↦ ℂ) (x.1.1 ∘ Fin.castSucc)
      (x.1.1 (Fin.last n)),x.1.2),x.2)=u
    apply e.injective
    rw [LinearEquiv.apply_symm_apply]
    apply Prod.ext
    · apply Prod.ext
      · funext j
        refine Fin.lastCases ?_ (fun e ↦ ?_) j <;> simp <;> rfl
      · rfl
    · rfl
  right_inv p := by
    change jointSplitSpectralCoordinates S
      ((jointSplitChartEntryEquiv S hS) ((jointSplitChartEntryEquiv S hS).symm _))=p
    rw [LinearEquiv.apply_symm_apply]
    simp [jointSplitSpectralCoordinates]
  measurable_toFun :=
    (measurePreserving_jointSplitSpectralCoordinates S).measurable.comp
      (measurePreserving_jointSplitChartEntryEquiv S hS).measurable
  measurable_invFun := by
    let X := JointSeparatedCoordinates S
    let M (p : X) : JointSplitChartCoordinates S :=
      ((Fin.snoc (α := fun _ : Fin (n+1) ↦ ℂ) p.1.2 p.1.1,p.2.1),p.2.2)
    change Measurable (fun p : X ↦ (jointSplitChartEntryEquiv S hS).symm (M p))
    have hM : Measurable M := by
      have hp (j : Fin (n+1)) : Measurable (fun p : X ↦ Fin.snoc (α := fun _ : Fin (n+1) ↦ ℂ)
          p.1.2 p.1.1 j) := by
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · simpa only [Fin.snoc_last] using (measurable_fst.fst:Measurable (fun p : X ↦ p.1.1))
        · simp only [Fin.snoc_castSucc]
          change Measurable ((fun y : Fin n → ℂ ↦ y i) ∘ (fun p : X ↦ p.1.2))
          exact (measurable_pi_apply i).comp measurable_fst.snd
      exact ((measurable_pi_iff.mpr hp).prodMk measurable_snd.fst).prodMk measurable_snd.snd
    exact (jointSplitChartEntryEquiv S hS).symm.toContinuousLinearEquiv.continuous.measurable.comp hM

theorem measurePreserving_jointSeparatedCoordinatesEquiv (S : Fin (n+1) → Fin (n+1) → Prop)
    [DecidableRel S] (hS : ∀ i j, JointScalarPivot i j → S i j) :
    MeasurePreserving (jointSeparatedCoordinatesEquiv S hS) volume volume :=
  (measurePreserving_jointSplitSpectralCoordinates S).comp (measurePreserving_jointSplitChartEntryEquiv S hS)

theorem jointChartParametersOfEntry_separated (S : Fin (n+1) → Fin (n+1) → Prop)
    [DecidableRel S] (hS : ∀ i j, JointScalarPivot i j → S i j) (p : JointSeparatedCoordinates S) :
    jointChartParametersOfEntry S hS ((jointSeparatedCoordinatesEquiv S hS).symm p)=(p.1.2,p.2.1,p.1.1,p.2.2) := by
  let e := jointChartEntryEquiv S hS
  let q := jointSplitChartPack S
  let x : JointSplitChartCoordinates S := ((Fin.snoc (α := fun _ : Fin (n+1) ↦ ℂ) p.1.2 p.1.1,p.2.1),p.2.2)
  change e (e.symm (q.symm x))=_
  rw [LinearEquiv.apply_symm_apply]
  simp [q,jointSplitChartPack,x]

def jointSpectralDiagonalEntries (S : Fin (n+1) → Fin (n+1) → Prop) (z : ℂ) :
    JointSupportedEntry S → ℂ :=
  fun p ↦ if p.val.1=p.val.2 then z else 0

theorem jointConstraintGraph_free (S : Fin (n+1) → Fin (n+1) → Prop)
    [DecidableRel S] (hS : ∀ i j, JointScalarPivot i j → S i j) (l r : Fin (n+1) → ℂ)
    (f : JointOffPivotEntry S → ℂ) (j : JointOffPivotEntry S) :
    (jointConstraintGraphMatrix S hS l r*ᵥf) ⟨j.val,j.property.1⟩=f j := by
  let e := jointSplitIndexEquiv S hS
  let b := constraintKernelGraph (jointConstraintGraphCoefficients S hS l r)
  have he : e (.inr j)=⟨j.val,j.property.1⟩ := rfl
  change (b*ᵥf) (e.symm ⟨j.val,j.property.1⟩)=f j
  rw [← he,Equiv.symm_apply_apply]
  exact congrFun (Matrix.one_mulVec f) j

set_option maxHeartbeats 2200000 in
theorem jointSquareEigenpairChart_eq_kernel_plus_diagonal (S : Fin (n+1) → Fin (n+1) → Prop)
    [DecidableRel S] (hS : ∀ i j, JointScalarPivot i j → S i j)
    (z : ℂ) (l r : Fin n → ℂ) (hl : ∀ j,l j≠0) (hr : ∀ j,r j≠0)
    (f : JointOffPivotEntry S → ℂ) :
    let u := (jointSeparatedCoordinatesEquiv S hS).symm ((z,l),(r,f))
    let B := jointConstraintGraphMatrix S hS (jointChartLine l) (jointChartLine r)
    jointSquareEigenpairChart S hS u=B*ᵥf+jointSpectralDiagonalEntries S z := by
  intro u B
  let L := jointChartLine l
  let R := jointChartLine r
  let v := B*ᵥf
  let Y := jointMatrixOfEntries S v
  let A := Y+z • (1:Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
  have hY : Y*ᵥR=0 ∧ L ᵥ*Y=0 :=
    (jointConstraintGraph_range S hS L R (jointChartLine_nonzero hl) (jointChartLine_nonzero hr) v).mp
      ⟨f,rfl⟩
  have hA (i j : Fin (n+1)) (h : ¬S i j) : A i j=0 := by
    have hj : i≠j := fun he ↦ h (hS i j (Or.inl he))
    simp [A,Y,jointMatrixOfEntries,h,Matrix.one_apply,hj]
  have hShift : A-z • 1=Y := add_sub_cancel_right Y (z • 1)
  have hFree (q : JointOffPivotEntry S) : A q.val.1 q.val.2=f q := by
    have hN : q.val.1≠q.val.2 := fun he ↦ q.property.2 (Or.inl he)
    have hF := jointConstraintGraph_free S hS L R f q
    change v ⟨q.val,q.property.1⟩=f q at hF
    simp [A,Y,jointMatrixOfEntries,q.property.1,Matrix.one_apply,hN,hF]
  have hRecovered := jointSupportedEigenpairChart_recovers S A hA l r hl hr z
    (hShift.symm ▸ hY.1) (hShift.symm ▸ hY.2)
  simp_rw [hFree] at hRecovered
  have hp : jointChartParametersOfEntry S hS u=(l,r,z,f) :=
    jointChartParametersOfEntry_separated S hS ((z,l),(r,f))
  funext q
  change jointSupportedEigenpairChart S (jointChartParametersOfEntry S hS u) q.val.1 q.val.2=
    v q+jointSpectralDiagonalEntries S z q
  rw [hp,hRecovered]
  change jointMatrixOfEntries S v q.val.1 q.val.2+z*(1:Matrix (Fin (n+1)) (Fin (n+1)) ℂ) q.val.1 q.val.2=_
  rw [show jointMatrixOfEntries S v q.val.1 q.val.2=v q by simp [jointMatrixOfEntries,q.property]]
  by_cases h : q.val.1=q.val.2 <;> simp [Matrix.one_apply,jointSpectralDiagonalEntries,h]

end NHBandPoisson
