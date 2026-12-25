module

public import NHBandPoisson.TwoActionRowChart
public import NHBandPoisson.OpenKernelRowMoments
public import NHBandPoisson.ProjectiveChart

/-! A chart for the supported matrices with two pinned right eigenvectors. -/

@[expose] public section

open scoped BigOperators Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ}

abbrev OpenPairPivots (W ℓ : ℕ) := (r : Site W ℓ) → OpenKernelActive r

abbrev OpenPairFreeLabel (q : OpenPairPivots W ℓ) (r : Site W ℓ) :=
  {j : OpenKernelActive r // j≠openKernelDiagonalLabel r ∧ j≠q r}

abbrev OpenPairFreeRows (q : OpenPairPivots W ℓ) :=
  (r : Site W ℓ) → OpenPairFreeLabel q r → ℂ

def openPairRestrictedVector (v : BandVector W ℓ) (r : Site W ℓ) : OpenKernelActive r → ℂ :=
  fun j ↦ v j.val

noncomputable def openPairChartDet (q : OpenPairPivots W ℓ) (v w : BandVector W ℓ)
    (r : Site W ℓ) : ℂ :=
  twoRowPivotDet (openPairRestrictedVector v r) (openPairRestrictedVector w r)
    (openKernelDiagonalLabel r) (q r)

def openPairChartDomain (q : OpenPairPivots W ℓ) : Set (BandVector W ℓ × BandVector W ℓ) :=
  {p | ∀ r, openPairChartDet q p.1 p.2 r≠0}

def openPairZeroFill (q : OpenPairPivots W ℓ) (b : OpenPairFreeRows q) : OpenKernelRows W ℓ :=
  fun r j ↦ if h : j≠openKernelDiagonalLabel r ∧ j≠q r then b r ⟨j,h⟩ else 0

noncomputable def openPairChartRows (q : OpenPairPivots W ℓ) (v w : BandVector W ℓ)
    (s t : ℂ) (b : OpenPairFreeRows q) : OpenKernelRows W ℓ :=
  fun r ↦ rowAtTwoActions (openPairRestrictedVector v r) (openPairRestrictedVector w r)
    (openKernelDiagonalLabel r) (q r) (s*v r) (t*w r) (openPairZeroFill q b r)

noncomputable def openPairChartMatrix (q : OpenPairPivots W ℓ) (v w : BandVector W ℓ)
    (s t : ℂ) (b : OpenPairFreeRows q) : BandMatrix W ℓ :=
  assembleOpenKernelRowsFull (openPairChartRows q v w s t b)

def openPairChartFreeRows (q : OpenPairPivots W ℓ) (A : BandMatrix W ℓ) : OpenPairFreeRows q :=
  fun r j ↦ A r j.val.val

theorem continuous_openPairChartDet (q : OpenPairPivots W ℓ) (r : Site W ℓ) :
    Continuous (fun p : BandVector W ℓ × BandVector W ℓ ↦ openPairChartDet q p.1 p.2 r) := by
  unfold openPairChartDet twoRowPivotDet openPairRestrictedVector
  fun_prop

theorem isOpen_openPairChartDomain (q : OpenPairPivots W ℓ) : IsOpen (openPairChartDomain q) := by
  classical
  rw [show openPairChartDomain q = ⋂ r : Site W ℓ,
    {p | openPairChartDet q p.1 p.2 r≠0} by ext p; simp [openPairChartDomain]]
  exact isOpen_iInter_of_finite (fun r ↦ isOpen_ne_fun (continuous_openPairChartDet q r) continuous_const)

theorem openPairChartMatrix_supported (q : OpenPairPivots W ℓ) (v w : BandVector W ℓ)
    (s t : ℂ) (b : OpenPairFreeRows q) (i j : Site W ℓ) (h : ¬OpenAdjacent i.1 j.1) :
    openPairChartMatrix q v w s t b i j=0 := by
  simp only [openPairChartMatrix,assembleOpenKernelRowsFull,dite_eq_right h]

theorem mulVec_apply_eq_openRowAction (A : BandMatrix W ℓ) (v : BandVector W ℓ)
    (r : Site W ℓ) (hA : ∀ j, ¬OpenAdjacent r.1 j.1 → A r j=0) :
    (A *ᵥ v) r=gaussianRowAction (openPairRestrictedVector v r) (fun j ↦ A r j.val) := by
  classical
  let F (j : Site W ℓ) := A r j*v j
  let U := Finset.univ.filter (fun j : Site W ℓ ↦ OpenAdjacent r.1 j.1)
  change (∑ j, F j) = ∑ j : OpenKernelActive r, v j.val*A r j.val
  calc
    _ = ∑ j ∈ U, F j := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      have h : ¬OpenAdjacent r.1 j.1 := fun ha ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩)
      exact (congrArg (fun c ↦ c*v j) (hA j h)).trans (zero_mul _)
    _ = ∑ j : OpenKernelActive r, F j.val := by
      symm
      rw [← Finset.subtype_univ]
      exact Finset.sum_subtype_eq_sum_filter (s := Finset.univ) F
    _ = _ := Finset.sum_congr rfl (fun _ _ ↦ mul_comm _ _)

private theorem openPairChartMatrix_apply_active (q : OpenPairPivots W ℓ) (v w : BandVector W ℓ)
    (s t : ℂ) (b : OpenPairFreeRows q) (r : Site W ℓ) (j : OpenKernelActive r) :
    openPairChartMatrix q v w s t b r j.val=openPairChartRows q v w s t b r j := by
  simp only [openPairChartMatrix,assembleOpenKernelRowsFull,dite_eq_left j.property]

theorem openPairChartMatrix_eigenlines (q : OpenPairPivots W ℓ) (v w : BandVector W ℓ)
    (s t : ℂ) (b : OpenPairFreeRows q) (h : (v,w)∈openPairChartDomain q) :
    let A := openPairChartMatrix q v w s t b
    A *ᵥ v=s • v ∧ A *ᵥ w=t • w := by
  let A := openPairChartMatrix q v w s t b
  have hRow (r : Site W ℓ) := gaussianRowAction_rowAtTwoActions
    (openPairRestrictedVector v r) (openPairRestrictedVector w r) (openKernelDiagonalLabel r)
    (q r) (h r) (s*v r) (t*w r) (openPairZeroFill q b r)
  have hRead (r : Site W ℓ) : (fun j : OpenKernelActive r ↦ A r j.val)=
      openPairChartRows q v w s t b r :=
    funext (openPairChartMatrix_apply_active q v w s t b r)
  constructor
  · funext r
    change (A *ᵥ v) r=s*v r
    rw [mulVec_apply_eq_openRowAction A v r (openPairChartMatrix_supported q v w s t b r),hRead]
    exact (hRow r).1
  · funext r
    change (A *ᵥ w) r=t*w r
    rw [mulVec_apply_eq_openRowAction A w r (openPairChartMatrix_supported q v w s t b r),hRead]
    exact (hRow r).2

theorem openPairChartFreeRows_comp_chartMatrix (q : OpenPairPivots W ℓ) (v w : BandVector W ℓ)
    (s t : ℂ) (b : OpenPairFreeRows q) :
    openPairChartFreeRows q (openPairChartMatrix q v w s t b)=b := by
  funext r j
  unfold openPairChartFreeRows
  rw [openPairChartMatrix_apply_active]
  unfold openPairChartRows
  rw [rowAtTwoActions_eq_apply_of_ne _ _ _ _ _ j.property.1 j.property.2]
  simp only [openPairZeroFill,dite_eq_left j.property]

theorem openPairChartMatrix_recovers (q : OpenPairPivots W ℓ) {v w : BandVector W ℓ}
    (h : (v,w)∈openPairChartDomain q) {s t : ℂ} {A : BandMatrix W ℓ}
    (hsupp : ∀ i j, ¬OpenAdjacent i.1 j.1 → A i j=0)
    (hv : A *ᵥ v=s • v) (hw : A *ᵥ w=t • w) :
    openPairChartMatrix q v w s t (openPairChartFreeRows q A)=A := by
  apply Matrix.ext
  intro r j
  by_cases hj : OpenAdjacent r.1 j.1
  · let J := OpenKernelActive r
    let x := openPairZeroFill q (openPairChartFreeRows q A) r
    let y (k : J) := A r k.val
    have hFirst : gaussianRowAction (openPairRestrictedVector v r) y=s*v r := by
      rw [← mulVec_apply_eq_openRowAction A v r (hsupp r),hv]
      rfl
    have hSecond : gaussianRowAction (openPairRestrictedVector w r) y=t*w r := by
      rw [← mulVec_apply_eq_openRowAction A w r (hsupp r),hw]
      rfl
    have hOff (k : J) (hp : k≠openKernelDiagonalLabel r) (hq : k≠q r) : x k=y k := by
      simp [x,y,openPairZeroFill,openPairChartFreeRows,hp,hq]
    have he := rowAtTwoActions_eq_of_constraint (openPairRestrictedVector v r) (openPairRestrictedVector w r)
      (h r) (s*v r) (t*w r) (x := x) (y := y) hFirst hSecond hOff
    rw [show openPairChartMatrix q v w s t (openPairChartFreeRows q A) r j =
      openPairChartRows q v w s t (openPairChartFreeRows q A) r ⟨j,hj⟩ from
        openPairChartMatrix_apply_active q v w s t (openPairChartFreeRows q A) r ⟨j,hj⟩]
    exact congrFun he ⟨j,hj⟩
  · exact (openPairChartMatrix_supported q v w s t _ r j hj).trans (hsupp r j hj).symm

end NHBandPoisson
