module

public import NHBandPoisson.JointPinnedAdjugateLines
public import NHBandPoisson.Eigenvalues
public import NHBandPoisson.ResidueProjector

/-! The square joint chart has one inverse branch for each labeled
regular eigenvalue. -/

@[expose] public section

open Set MeasureTheory
open scoped Matrix Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {n : ℕ}

def jointMatrixOfEntries (S : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel S]
    (v : JointSupportedEntry S → ℂ) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  Matrix.of fun i j ↦ if h : S i j then v ⟨(i,j),h⟩ else 0

theorem continuous_jointMatrixOfEntries (S : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel S] :
    Continuous (jointMatrixOfEntries S) := by
  apply continuous_matrix
  intro i j
  unfold jointMatrixOfEntries
  simp only [Matrix.of_apply]
  split
  · exact continuous_apply _
  · exact continuous_const

theorem jointMatrixOfEntries_chart (S : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel S]
    (hS : ∀ i j, JointScalarPivot i j → S i j) (u : JointSupportedEntry S → ℂ) :
    jointMatrixOfEntries S (jointSquareEigenpairChart S hS u)=
      jointSupportedEigenpairChart S (jointChartParametersOfEntry S hS u) := by
  ext i j
  by_cases h : S i j
  · simp [jointMatrixOfEntries,jointSquareEigenpairChart,h]
  · have hZero := jointSupportedEigenpairChart_support S hS (jointChartParametersOfEntry S hS u) h
    simpa only [jointMatrixOfEntries,Matrix.of_apply,dite_eq_right h] using hZero.symm

abbrev JointSpectralLabel (n : ℕ) := Fin (Fintype.card (Fin (n+1)))

noncomputable def jointLabeledEigenvalue (S : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel S]
    (j : JointSpectralLabel n) (v : JointSupportedEntry S → ℂ) : ℂ :=
  orderedEigenvalues (jointMatrixOfEntries S v) j

noncomputable def jointLabeledShift (S : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel S]
    (j : JointSpectralLabel n) (v : JointSupportedEntry S → ℂ) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  jointMatrixOfEntries S v-jointLabeledEigenvalue S j v • 1

theorem det_jointLabeledShift (S : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel S]
    (j : JointSpectralLabel n) (v : JointSupportedEntry S → ℂ) :
    (jointLabeledShift S j v).det=0 := by
  let A := jointMatrixOfEntries S v
  let z := jointLabeledEigenvalue S j v
  have hz : A.charpoly.eval z=0 := orderedEigenvalues_isRoot A j
  rw [eval_charpoly_eq_det_smul_sub] at hz
  change (A-z • 1).det=0
  rw [← neg_sub,Matrix.det_neg,hz,mul_zero]

def JointLabeledCofactorsNonzero (S : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel S]
    (j : JointSpectralLabel n) (v : JointSupportedEntry S → ℂ) : Prop :=
  ∀ i, (jointLabeledShift S j v).adjugate i i≠0

noncomputable def jointSquareBranchInverse (S : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel S]
    (j : JointSpectralLabel n) (v : JointSupportedEntry S → ℂ) : JointSupportedEntry S → ℂ :=
  let Y := jointLabeledShift S j v
  let i := Fin.last n
  jointEntriesOfChartParameters S
    (jointPinnedAdjugateLine Yᵀ i ∘ Fin.castSucc,jointPinnedAdjugateLine Y i ∘ Fin.castSucc,
      jointLabeledEigenvalue S j v,fun q ↦ v ⟨q.val,q.property.1⟩)

def jointSquareSpectralBranch (S : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel S]
    (hS : ∀ i j, JointScalarPivot i j → S i j) (j : JointSpectralLabel n) : Set (JointSupportedEntry S → ℂ) :=
  {u | u∈jointSquareChartNonzeroDomain S hS ∧
    JointLabeledCofactorsNonzero S j (jointSquareEigenpairChart S hS u) ∧
      (jointChartParametersOfEntry S hS u).2.2.1=jointLabeledEigenvalue S j (jointSquareEigenpairChart S hS u)}

theorem jointSquareEigenpairChart_inverse (S : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel S]
    (hS : ∀ i j, JointScalarPivot i j → S i j) (j : JointSpectralLabel n)
    (v : JointSupportedEntry S → ℂ) (hv : JointLabeledCofactorsNonzero S j v) :
    jointSquareEigenpairChart S hS (jointSquareBranchInverse S j v)=v := by
  let Y := jointLabeledShift S j v
  let z := jointLabeledEigenvalue S j v
  let i := Fin.last n
  let l := jointPinnedAdjugateLine Yᵀ i
  let r := jointPinnedAdjugateLine Y i
  have hY : Y.det=0 := det_jointLabeledShift S j v
  have hYt : Yᵀ.det=0 := by rw [Matrix.det_transpose,hY]
  have hvt (i : Fin (n+1)) : Yᵀ.adjugate i i≠0 := by
    simpa only [← Matrix.adjugate_transpose,Matrix.transpose_apply] using hv i
  have hL : jointChartLine (l ∘ Fin.castSucc)=l :=
    jointChartLine_restrict_eq l (jointPinnedAdjugateLine_at_pin _ _ (hvt i))
  have hR : jointChartLine (r ∘ Fin.castSucc)=r :=
    jointChartLine_restrict_eq r (jointPinnedAdjugateLine_at_pin _ _ (hv i))
  have he := jointSupportedEigenpairChart_recovers S (jointMatrixOfEntries S v)
    (fun a b hab ↦ by simp [jointMatrixOfEntries,hab]) (l ∘ Fin.castSucc) (r ∘ Fin.castSucc)
    (fun j ↦ jointPinnedAdjugateLine_ne_zero Yᵀ i hYt hvt _)
    (fun j ↦ jointPinnedAdjugateLine_ne_zero Y i hY hv _) z
    (by rw [hR]; exact mulVec_jointPinnedAdjugateLine Y i hY)
    (by rw [hL]; exact jointPinnedAdjugateLine_transpose_vecMul Y i hY)
  have hOff (q : JointOffPivotEntry S) : jointMatrixOfEntries S v q.val.1 q.val.2=v ⟨q.val,q.property.1⟩ := by
    simp [jointMatrixOfEntries,q.property.1]
  unfold jointSquareEigenpairChart jointSquareBranchInverse
  rw [jointChartParametersOfEntry_entries]
  change (fun p : JointSupportedEntry S ↦ jointSupportedEigenpairChart S
      (l ∘ Fin.castSucc,r ∘ Fin.castSucc,z,fun q ↦ v ⟨q.val,q.property.1⟩) p.val.1 p.val.2)=_
  simp_rw [← hOff,he]
  funext p
  simp [jointMatrixOfEntries,p.property]

theorem jointSquareBranchInverse_chart (S : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel S]
    (hS : ∀ i j, JointScalarPivot i j → S i j) (j : JointSpectralLabel n)
    {u : JointSupportedEntry S → ℂ} (hu : u∈jointSquareSpectralBranch S hS j) :
    jointSquareBranchInverse S j (jointSquareEigenpairChart S hS u)=u := by
  let P := jointChartParametersOfEntry S hS u
  let v := jointSquareEigenpairChart S hS u
  let A := jointMatrixOfEntries S v
  let i := Fin.last n
  let Y := jointLabeledShift S j v
  have hY : Y=jointSupportedEigenpairChart S P-P.2.2.1 • 1 := by
    unfold Y jointLabeledShift
    rw [← hu.2.2,jointMatrixOfEntries_chart S hS]
  have hE := jointSupportedEigenpairChart_eigenlines S hu.1
  have hR : jointChartLine P.2.1=jointPinnedAdjugateLine Y i :=
    eq_jointPinnedAdjugateLine_of_kernel Y i _ (hu.2.1 i) (by simp [jointChartLine,i]) (hY.symm ▸ hE.1)
  have hL : jointChartLine P.1=jointPinnedAdjugateLine Yᵀ i :=
    eq_jointPinnedAdjugateLine_transpose_of_kernel Y i _ (hu.2.1 i) (by simp [jointChartLine,i]) (hY.symm ▸ hE.2)
  have hp : (jointPinnedAdjugateLine Yᵀ i ∘ Fin.castSucc,jointPinnedAdjugateLine Y i ∘ Fin.castSucc,
      jointLabeledEigenvalue S j v,fun q : JointOffPivotEntry S ↦ v ⟨q.val,q.property.1⟩)=P := by
    rw [← hR,← hL,← hu.2.2]
    apply Prod.ext
    · funext e
      simp [jointChartLine]
    apply Prod.ext
    · funext e
      simp [jointChartLine]
    apply Prod.ext
    · rfl
    · funext q
      exact jointSupportedEigenpairChart_offPivot S P q
  change jointEntriesOfChartParameters S _=u
  rw [hp]
  exact jointEntriesOfChartParameters_parameters S hS u

theorem jointSquareEigenpairChart_injOn_branch (S : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel S]
    (hS : ∀ i j, JointScalarPivot i j → S i j) (a : JointSpectralLabel n) :
    InjOn (jointSquareEigenpairChart S hS) (jointSquareSpectralBranch S hS a) := by
  intro x hx y hy h
  rw [← jointSquareBranchInverse_chart S hS a hx,← jointSquareBranchInverse_chart S hS a hy,h]

end NHBandPoisson
