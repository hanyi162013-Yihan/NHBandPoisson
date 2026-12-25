module

public import NHBandPoisson.TwoActionRowChart
public import NHBandPoisson.BandPairSupport
public import NHBandPoisson.ProjectiveChart

/-! A chart for the supported matrices with two pinned right eigenvectors. -/

@[expose] public section

open scoped BigOperators Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ} {S : BandPairSupport ℓ}

structure BandPairPivots (S : BandPairSupport ℓ) (W : ℕ) where
  column : (r : Site W ℓ) → BandPairActive S r

instance : CoeFun (BandPairPivots S W) (fun _ ↦ (r : Site W ℓ) → BandPairActive S r) :=
  ⟨BandPairPivots.column⟩

noncomputable instance : Fintype (BandPairPivots S W) :=
  Fintype.ofEquiv ((r : Site W ℓ) → BandPairActive S r)
    { toFun := BandPairPivots.mk
      invFun := BandPairPivots.column
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_⟩ ↦ rfl }

abbrev BandPairFreeLabel (q : BandPairPivots S W) (r : Site W ℓ) :=
  {j : BandPairActive S r // j≠bandPairDiagonalLabel S r ∧ j≠q r}

abbrev BandPairFreeRows (q : BandPairPivots S W) :=
  (r : Site W ℓ) → BandPairFreeLabel q r → ℂ

def bandPairRestrictedVector (S : BandPairSupport ℓ) (v : BandVector W ℓ) (r : Site W ℓ) : BandPairActive S r → ℂ :=
  fun j ↦ v j.val

noncomputable def bandPairChartDet (q : BandPairPivots S W) (v w : BandVector W ℓ)
    (r : Site W ℓ) : ℂ :=
  twoRowPivotDet (bandPairRestrictedVector S v r) (bandPairRestrictedVector S w r)
    (bandPairDiagonalLabel S r) (q r)

def bandPairChartDomain (q : BandPairPivots S W) : Set (BandVector W ℓ × BandVector W ℓ) :=
  {p | ∀ r, bandPairChartDet q p.1 p.2 r≠0}

def bandPairZeroFill (q : BandPairPivots S W) (b : BandPairFreeRows q) : BandPairRows S W :=
  fun r j ↦ if h : j≠bandPairDiagonalLabel S r ∧ j≠q r then b r ⟨j,h⟩ else 0

noncomputable def bandPairChartRows (q : BandPairPivots S W) (v w : BandVector W ℓ)
    (s t : ℂ) (b : BandPairFreeRows q) : BandPairRows S W :=
  fun r ↦ rowAtTwoActions (bandPairRestrictedVector S v r) (bandPairRestrictedVector S w r)
    (bandPairDiagonalLabel S r) (q r) (s*v r) (t*w r) (bandPairZeroFill q b r)

noncomputable def bandPairChartMatrix (q : BandPairPivots S W) (v w : BandVector W ℓ)
    (s t : ℂ) (b : BandPairFreeRows q) : BandMatrix W ℓ :=
  assembleBandPairRows S (bandPairChartRows q v w s t b)

def bandPairChartFreeRows (q : BandPairPivots S W) (A : BandMatrix W ℓ) : BandPairFreeRows q :=
  fun r j ↦ A r j.val.val

theorem continuous_bandPairChartDet (q : BandPairPivots S W) (r : Site W ℓ) :
    Continuous (fun p : BandVector W ℓ × BandVector W ℓ ↦ bandPairChartDet q p.1 p.2 r) := by
  unfold bandPairChartDet twoRowPivotDet bandPairRestrictedVector
  fun_prop

theorem isOpen_bandPairChartDomain (q : BandPairPivots S W) : IsOpen (bandPairChartDomain q) := by
  classical
  rw [show bandPairChartDomain q = ⋂ r : Site W ℓ,
    {p | bandPairChartDet q p.1 p.2 r≠0} by ext p; simp [bandPairChartDomain]]
  exact isOpen_iInter_of_finite (fun r ↦ isOpen_ne_fun (continuous_bandPairChartDet q r) continuous_const)

theorem bandPairChartMatrix_supported (q : BandPairPivots S W) (v w : BandVector W ℓ)
    (s t : ℂ) (b : BandPairFreeRows q) (i j : Site W ℓ) (h : ¬S.adjacent i.1 j.1) :
    bandPairChartMatrix q v w s t b i j=0 := by
  simp only [bandPairChartMatrix,assembleBandPairRows,dite_eq_right h]

theorem mulVec_apply_eq_bandPairRowAction (S : BandPairSupport ℓ) (A : BandMatrix W ℓ) (v : BandVector W ℓ)
    (r : Site W ℓ) (hA : ∀ j, ¬S.adjacent r.1 j.1 → A r j=0) :
    (A *ᵥ v) r=gaussianRowAction (bandPairRestrictedVector S v r) (fun j ↦ A r j.val) := by
  classical
  let F (j : Site W ℓ) := A r j*v j
  let U := Finset.univ.filter (fun j : Site W ℓ ↦ S.adjacent r.1 j.1)
  change (∑ j, F j) = ∑ j : BandPairActive S r, v j.val*A r j.val
  calc
    _ = ∑ j ∈ U, F j := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      have h : ¬S.adjacent r.1 j.1 := fun ha ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩)
      exact (congrArg (fun c ↦ c*v j) (hA j h)).trans (zero_mul _)
    _ = ∑ j : BandPairActive S r, F j.val := by
      symm
      rw [← Finset.subtype_univ]
      exact Finset.sum_subtype_eq_sum_filter (s := Finset.univ) F
    _ = _ := Finset.sum_congr rfl (fun _ _ ↦ mul_comm _ _)

private theorem bandPairChartMatrix_apply_active (q : BandPairPivots S W) (v w : BandVector W ℓ)
    (s t : ℂ) (b : BandPairFreeRows q) (r : Site W ℓ) (j : BandPairActive S r) :
    bandPairChartMatrix q v w s t b r j.val=bandPairChartRows q v w s t b r j := by
  simp only [bandPairChartMatrix,assembleBandPairRows,dite_eq_left j.property]

theorem bandPairChartMatrix_eigenlines (q : BandPairPivots S W) (v w : BandVector W ℓ)
    (s t : ℂ) (b : BandPairFreeRows q) (h : (v,w)∈bandPairChartDomain q) :
    let A := bandPairChartMatrix q v w s t b
    A *ᵥ v=s • v ∧ A *ᵥ w=t • w := by
  let A := bandPairChartMatrix q v w s t b
  have hRow (r : Site W ℓ) := gaussianRowAction_rowAtTwoActions
    (bandPairRestrictedVector S v r) (bandPairRestrictedVector S w r) (bandPairDiagonalLabel S r)
    (q r) (h r) (s*v r) (t*w r) (bandPairZeroFill q b r)
  have hRead (r : Site W ℓ) : (fun j : BandPairActive S r ↦ A r j.val)=
      bandPairChartRows q v w s t b r :=
    funext (bandPairChartMatrix_apply_active q v w s t b r)
  constructor
  · funext r
    change (A *ᵥ v) r=s*v r
    rw [mulVec_apply_eq_bandPairRowAction S A v r (bandPairChartMatrix_supported q v w s t b r),hRead]
    exact (hRow r).1
  · funext r
    change (A *ᵥ w) r=t*w r
    rw [mulVec_apply_eq_bandPairRowAction S A w r (bandPairChartMatrix_supported q v w s t b r),hRead]
    exact (hRow r).2

theorem bandPairChartFreeRows_comp_chartMatrix (q : BandPairPivots S W) (v w : BandVector W ℓ)
    (s t : ℂ) (b : BandPairFreeRows q) :
    bandPairChartFreeRows q (bandPairChartMatrix q v w s t b)=b := by
  funext r j
  unfold bandPairChartFreeRows
  rw [bandPairChartMatrix_apply_active]
  unfold bandPairChartRows
  rw [rowAtTwoActions_eq_apply_of_ne _ _ _ _ _ j.property.1 j.property.2]
  simp only [bandPairZeroFill,dite_eq_left j.property]

theorem bandPairChartMatrix_recovers (q : BandPairPivots S W) {v w : BandVector W ℓ}
    (h : (v,w)∈bandPairChartDomain q) {s t : ℂ} {A : BandMatrix W ℓ}
    (hsupp : ∀ i j, ¬S.adjacent i.1 j.1 → A i j=0)
    (hv : A *ᵥ v=s • v) (hw : A *ᵥ w=t • w) :
    bandPairChartMatrix q v w s t (bandPairChartFreeRows q A)=A := by
  apply Matrix.ext
  intro r j
  by_cases hj : S.adjacent r.1 j.1
  · let J := BandPairActive S r
    let x := bandPairZeroFill q (bandPairChartFreeRows q A) r
    let y (k : J) := A r k.val
    have hFirst : gaussianRowAction (bandPairRestrictedVector S v r) y=s*v r := by
      rw [← mulVec_apply_eq_bandPairRowAction S A v r (hsupp r),hv]
      rfl
    have hSecond : gaussianRowAction (bandPairRestrictedVector S w r) y=t*w r := by
      rw [← mulVec_apply_eq_bandPairRowAction S A w r (hsupp r),hw]
      rfl
    have hOff (k : J) (hp : k≠bandPairDiagonalLabel S r) (hq : k≠q r) : x k=y k := by
      simp [x,y,bandPairZeroFill,bandPairChartFreeRows,hp,hq]
    have he := rowAtTwoActions_eq_of_constraint (bandPairRestrictedVector S v r) (bandPairRestrictedVector S w r)
      (h r) (s*v r) (t*w r) (x := x) (y := y) hFirst hSecond hOff
    rw [show bandPairChartMatrix q v w s t (bandPairChartFreeRows q A) r j =
      bandPairChartRows q v w s t (bandPairChartFreeRows q A) r ⟨j,hj⟩ from
        bandPairChartMatrix_apply_active q v w s t (bandPairChartFreeRows q A) r ⟨j,hj⟩]
    exact congrFun he ⟨j,hj⟩
  · exact (bandPairChartMatrix_supported q v w s t _ r j hj).trans (hsupp r j hj).symm

end NHBandPoisson
