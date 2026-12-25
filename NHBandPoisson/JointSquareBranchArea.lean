module

public import NHBandPoisson.JointSquareSpectralBranch
public import Mathlib.MeasureTheory.Function.Jacobian

/-! Change variables on each regular joint-eigenpair branch of the
square constraint chart. -/

@[expose] public section

open Set MeasureTheory
open scoped ENNReal Matrix Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {n : ℕ}

theorem isOpen_jointSquareChartNonzeroDomain (S : Fin (n+1) → Fin (n+1) → Prop)
    (hS : ∀ i j, JointScalarPivot i j → S i j) :
    IsOpen (jointSquareChartNonzeroDomain S hS) :=
  (isOpen_jointSupportedNonzeroDomain S).preimage (jointChartEntryEquiv S hS).toContinuousLinearEquiv.continuous

theorem measurable_jointLabeledEigenvalue (S : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel S]
    (j : JointSpectralLabel n) :
    Measurable (jointLabeledEigenvalue S j) :=
  (measurable_orderedEigenvalues.eval (a:=j)).comp (continuous_jointMatrixOfEntries S).measurable

theorem measurable_jointLabeledShift (S : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel S]
    (j : JointSpectralLabel n) : Measurable (jointLabeledShift S j) := by
  let T (v : JointSupportedEntry S → ℂ) := (jointMatrixOfEntries S v,jointLabeledEigenvalue S j v)
  have hT : Measurable T := (continuous_jointMatrixOfEntries S).measurable.prodMk (measurable_jointLabeledEigenvalue S j)
  have hA : Continuous (fun p : Matrix (Fin (n+1)) (Fin (n+1)) ℂ × ℂ ↦ p.1-p.2 •
      (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)) := by fun_prop
  exact hA.measurable.comp hT

theorem measurableSet_jointLabeledCofactorsNonzero (S : Fin (n+1) → Fin (n+1) → Prop)
    [DecidableRel S] (j : JointSpectralLabel n) :
    MeasurableSet {v | JointLabeledCofactorsNonzero S j v} := by
  change MeasurableSet {v : JointSupportedEntry S → ℂ | ∀ i, (jointLabeledShift S j v).adjugate i i≠0}
  rw [show {v : JointSupportedEntry S → ℂ | ∀ i, (jointLabeledShift S j v).adjugate i i≠0} =
    ⋂ i : Fin (n+1), {v | (jointLabeledShift S j v).adjugate i i≠0} by ext v; simp]
  exact MeasurableSet.iInter fun i ↦ (measurableSet_eq_fun
    ((continuous_adjugate_apply i i).measurable.comp (measurable_jointLabeledShift S j)) measurable_const).compl

theorem measurableSet_jointSquareSpectralBranch (S : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel S]
    (hS : ∀ i j, JointScalarPivot i j → S i j) (j : JointSpectralLabel n) :
    MeasurableSet (jointSquareSpectralBranch S hS j) := by
  let U := jointSquareChartNonzeroDomain S hS
  let C := jointSquareEigenpairChart S hS
  let B := jointSquareSpectralBranch S hS j
  have hU : MeasurableSet U := (isOpen_jointSquareChartNonzeroDomain S hS).measurableSet
  have hC : ContinuousOn C U := fun u hu ↦
    (differentiableAt_jointSquareEigenpairChart S hS hu).continuousAt.continuousWithinAt
  have hm : Measurable (fun u : U ↦ C u.val) := (continuousOn_iff_continuous_restrict.mp hC).measurable
  have hZ : Measurable (fun u : U ↦ (jointChartParametersOfEntry S hS u.val).2.2.1) := by
    change Measurable ((fun v : JointSupportedEntry S → ℂ ↦ v (jointDiagonalEntry S hS (Fin.last n))) ∘
      (Subtype.val : U → JointSupportedEntry S → ℂ))
    exact (measurable_pi_apply _).comp measurable_subtype_coe
  have hGood : MeasurableSet {u : U | JointLabeledCofactorsNonzero S j (C u.val)} :=
    (measurableSet_jointLabeledCofactorsNonzero S j).preimage hm
  have hEq : MeasurableSet {u : U | (jointChartParametersOfEntry S hS u.val).2.2.1=
      jointLabeledEigenvalue S j (C u.val)} :=
    measurableSet_eq_fun hZ ((measurable_jointLabeledEigenvalue S j).comp hm)
  have he : B=Subtype.val '' ({u : U | JointLabeledCofactorsNonzero S j (C u.val)} ∩
      {u : U | (jointChartParametersOfEntry S hS u.val).2.2.1=jointLabeledEigenvalue S j (C u.val)}) := by
    ext u
    constructor
    · intro hu
      exact ⟨⟨u,hu.1⟩,⟨hu.2.1,hu.2.2⟩,rfl⟩
    · rintro ⟨v,hv,rfl⟩
      exact ⟨v.property,hv.1,hv.2⟩
  rw [show jointSquareSpectralBranch S hS j=B from rfl,he]
  exact (MeasurableEmbedding.subtype_coe hU).measurableSet_image.mpr (hGood.inter hEq)

set_option maxHeartbeats 1000000 in
theorem jointSquareBranchInverse_mem (S : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel S]
    (hS : ∀ i j, JointScalarPivot i j → S i j) (j : JointSpectralLabel n)
    {v : JointSupportedEntry S → ℂ} (hv : JointLabeledCofactorsNonzero S j v) :
    jointSquareBranchInverse S j v∈jointSquareSpectralBranch S hS j := by
  let Y := jointLabeledShift S j v
  let i := Fin.last n
  have hY : Y.det=0 := det_jointLabeledShift S j v
  have hYt : Yᵀ.det=0 := by rw [Matrix.det_transpose,hY]
  have hvt (i : Fin (n+1)) : Yᵀ.adjugate i i≠0 := by
    simpa only [← Matrix.adjugate_transpose,Matrix.transpose_apply] using hv i
  have hp : jointChartParametersOfEntry S hS (jointSquareBranchInverse S j v)=
      (jointPinnedAdjugateLine Yᵀ i ∘ Fin.castSucc,jointPinnedAdjugateLine Y i ∘ Fin.castSucc,
       jointLabeledEigenvalue S j v,fun q : JointOffPivotEntry S ↦ v ⟨q.val,q.property.1⟩) := by
    unfold jointSquareBranchInverse
    rw [jointChartParametersOfEntry_entries]
  have he := jointSquareEigenpairChart_inverse S hS j v hv
  refine ⟨?_,?_,?_⟩
  · change jointChartParametersOfEntry S hS (jointSquareBranchInverse S j v)∈jointSupportedNonzeroDomain S
    rw [hp]
    exact ⟨fun e ↦ jointPinnedAdjugateLine_ne_zero Yᵀ i hYt hvt e.castSucc,
      fun e ↦ jointPinnedAdjugateLine_ne_zero Y i hY hv e.castSucc⟩
  · change JointLabeledCofactorsNonzero S j (jointSquareEigenpairChart S hS (jointSquareBranchInverse S j v))
    rwa [he]
  · change (jointChartParametersOfEntry S hS (jointSquareBranchInverse S j v)).2.2.1=
      jointLabeledEigenvalue S j (jointSquareEigenpairChart S hS (jointSquareBranchInverse S j v))
    rw [hp,he]

theorem image_jointSquareSpectralBranch (S : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel S]
    (hS : ∀ i j, JointScalarPivot i j → S i j) (j : JointSpectralLabel n) :
    jointSquareEigenpairChart S hS '' jointSquareSpectralBranch S hS j =
      {v | JointLabeledCofactorsNonzero S j v} := by
  ext v
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact hu.2.1
  · intro hv
    exact ⟨jointSquareBranchInverse S j v,jointSquareBranchInverse_mem S hS j hv,
      jointSquareEigenpairChart_inverse S hS j v hv⟩

theorem lintegral_jointSquareSpectralBranch_area (S : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel S]
    (hS : ∀ i j, JointScalarPivot i j → S i j) (j : JointSpectralLabel n)
    (F : (JointSupportedEntry S → ℂ) × (JointSupportedEntry S → ℂ) → ℝ≥0∞) :
    (∫⁻ v in {v | JointLabeledCofactorsNonzero S j v},
      F (v,jointSquareBranchInverse S j v)) =
      ∫⁻ u in jointSquareSpectralBranch S hS j,
        ENNReal.ofReal |(fderiv ℝ (jointSquareEigenpairChart S hS) u).det| *
          F (jointSquareEigenpairChart S hS u,u) := by
  rw [← image_jointSquareSpectralBranch S hS j]
  let C := jointSquareEigenpairChart S hS
  let B := jointSquareSpectralBranch S hS j
  have hJ := lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume : Measure (JointSupportedEntry S → ℂ))
    (measurableSet_jointSquareSpectralBranch S hS j)
    (fun u (hu : u∈B) ↦ ((differentiableAt_jointSquareEigenpairChart S hS hu.1).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt)
    (jointSquareEigenpairChart_injOn_branch S hS j) (fun v ↦ F (v,jointSquareBranchInverse S j v))
  change (∫⁻ v in C '' B, F (v,jointSquareBranchInverse S j v))=_
  rw [hJ]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_jointSquareSpectralBranch S hS j)] with u hu
  rw [jointSquareBranchInverse_chart S hS j hu]

end NHBandPoisson
