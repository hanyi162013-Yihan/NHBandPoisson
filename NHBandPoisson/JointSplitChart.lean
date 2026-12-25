module

public import NHBandPoisson.JointSquareBranchArea
public import NHBandPoisson.LinearMapBlockTriangular

/-! Split the square coordinates into the constraint pivots and the
free entries, so that the derivative is block triangular. -/

@[expose] public section

open scoped Matrix Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {n : ℕ}

abbrev JointSplitChartCoordinates (S : Fin (n+1) → Fin (n+1) → Prop) :=
  JointPathPivotCoordinates ℂ n × (JointOffPivotEntry S → ℂ)

def jointSplitChartPack (S : Fin (n+1) → Fin (n+1) → Prop) :
    JointSupportedChartParameter S ≃ₗ[ℂ] JointSplitChartCoordinates S where
  toFun p := ((Fin.snoc (α := fun _ : Fin (n+1) ↦ ℂ) p.1 p.2.2.1,p.2.1),p.2.2.2)
  invFun p := (p.1.1 ∘ Fin.castSucc,p.1.2,p.1.1 (Fin.last n),p.2)
  left_inv p := by
    apply Prod.ext
    · funext i
      simp
    · simp
  right_inv p := by
    apply Prod.ext
    · apply Prod.ext
      · funext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
      · rfl
    · rfl
  map_add' p q := by
    apply Prod.ext
    · apply Prod.ext
      · funext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
      · rfl
    · rfl
  map_smul' c p := by
    apply Prod.ext
    · apply Prod.ext
      · funext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
      · rfl
    · rfl

def jointSplitChartEntryEquiv (S : Fin (n+1) → Fin (n+1) → Prop)
    (hS : ∀ i j, JointScalarPivot i j → S i j) :
    (JointSupportedEntry S → ℂ) ≃ₗ[ℂ] JointSplitChartCoordinates S :=
  (jointChartEntryEquiv S hS).trans (jointSplitChartPack S)

noncomputable def jointSplitEigenpairChart (S : Fin (n+1) → Fin (n+1) → Prop)
    [DecidableRel S] (hS : ∀ i j, JointScalarPivot i j → S i j)
    (x : JointSplitChartCoordinates S) : JointSplitChartCoordinates S :=
  (jointSplitChartEntryEquiv S hS) (jointSquareEigenpairChart S hS ((jointSplitChartEntryEquiv S hS).symm x))

def jointSplitChartNonzeroDomain (S : Fin (n+1) → Fin (n+1) → Prop) :
    Set (JointSplitChartCoordinates S) :=
  (jointSplitChartPack S).symm ⁻¹' jointSupportedNonzeroDomain S

theorem isOpen_jointSplitChartNonzeroDomain (S : Fin (n+1) → Fin (n+1) → Prop) :
    IsOpen (jointSplitChartNonzeroDomain S) :=
  (isOpen_jointSupportedNonzeroDomain S).preimage (jointSplitChartPack S).symm.toContinuousLinearEquiv.continuous

theorem jointSplitEigenpairChart_free (S : Fin (n+1) → Fin (n+1) → Prop)
    [DecidableRel S] (hS : ∀ i j, JointScalarPivot i j → S i j) (x : JointSplitChartCoordinates S) :
    (jointSplitEigenpairChart S hS x).2=x.2 := by
  let e := jointChartEntryEquiv S hS
  let f := jointSplitChartPack S
  have h : e ((jointSplitChartEntryEquiv S hS).symm x)=f.symm x := by
    change e (e.symm (f.symm x))=_
    rw [LinearEquiv.apply_symm_apply]
  funext p
  change jointSupportedEigenpairChart S (e ((jointSplitChartEntryEquiv S hS).symm x))
    p.val.1 p.val.2=x.2 p
  rw [h,jointSupportedEigenpairChart_offPivot]
  rfl

theorem differentiableAt_jointSplitEigenpairChart (S : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel S]
    (hS : ∀ i j, JointScalarPivot i j → S i j) {x : JointSplitChartCoordinates S}
    (hx : x∈jointSplitChartNonzeroDomain S) :
    DifferentiableAt ℂ (jointSplitEigenpairChart S hS) x := by
  let e := (jointSplitChartEntryEquiv S hS).toContinuousLinearEquiv
  have h : e.symm x ∈ jointSquareChartNonzeroDomain S hS := by
    change (jointChartEntryEquiv S hS) ((jointChartEntryEquiv S hS).symm ((jointSplitChartPack S).symm x))
      ∈ jointSupportedNonzeroDomain S
    rwa [LinearEquiv.apply_symm_apply]
  exact e.differentiableAt.comp x ((differentiableAt_jointSquareEigenpairChart S hS h).comp x e.symm.differentiableAt)

theorem fderiv_jointSplitEigenpairChart_free (S : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel S]
    (hS : ∀ i j, JointScalarPivot i j → S i j) {x : JointSplitChartCoordinates S}
    (hx : x∈jointSplitChartNonzeroDomain S) (u : JointSplitChartCoordinates S) :
    (fderiv ℂ (jointSplitEigenpairChart S hS) x u).2=u.2 := by
  let C := jointSplitEigenpairChart S hS
  let E := JointSplitChartCoordinates S
  let F := JointOffPivotEntry S → ℂ
  let p : E →L[ℂ] F := ContinuousLinearMap.snd ℂ _ _
  have he : (p : E → F) ∘ C=p := funext (jointSplitEigenpairChart_free S hS)
  have hD : HasFDerivAt p (p.comp (fderiv ℂ C x)) x :=
    he ▸ p.hasFDerivAt.comp x (differentiableAt_jointSplitEigenpairChart S hS hx).hasFDerivAt
  exact congrArg (fun L : E →L[ℂ] F ↦ L u) (hD.unique p.hasFDerivAt)

noncomputable def jointSplitPivotDerivative (S : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel S]
    (hS : ∀ i j, JointScalarPivot i j → S i j) (x : JointSplitChartCoordinates S) :
    JointPathPivotCoordinates ℂ n →ₗ[ℂ] JointPathPivotCoordinates ℂ n :=
  (LinearMap.fst ℂ _ _).comp ((fderiv ℂ (jointSplitEigenpairChart S hS) x).toLinearMap.comp (LinearMap.inl ℂ _ _))

theorem det_fderiv_jointSplitEigenpairChart (S : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel S]
    (hS : ∀ i j, JointScalarPivot i j → S i j) {x : JointSplitChartCoordinates S}
    (hx : x∈jointSplitChartNonzeroDomain S) :
    LinearMap.det (fderiv ℂ (jointSplitEigenpairChart S hS) x).toLinearMap=
      LinearMap.det (jointSplitPivotDerivative S hS x) :=
  det_of_snd_eq _ (fderiv_jointSplitEigenpairChart_free S hS hx)

end NHBandPoisson
