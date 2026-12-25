module

public import NHBandPoisson.PartitionDiskRate
public import NHBandPoisson.IndependentIntervalLaw

/-! The recursive count is the sum over its consecutive submatrices.
Their joint law is the product of the ordinary Gaussian box laws. -/

@[expose] public section

open MeasureTheory
open scoped Matrix BigOperators

namespace NHBandPoisson.OpenPathPartition

variable {W ℓ : ℕ}

def Leaf : {ℓ : ℕ} → OpenPathPartition ℓ → Type
  | _, .single _ => Unit
  | _, .split _ P => Unit ⊕ P.Leaf

noncomputable instance (P : OpenPathPartition ℓ) : Fintype P.Leaf := by
  induction P with
  | single =>
    change Fintype Unit
    infer_instance
  | split L P ih =>
    letI : Fintype P.Leaf := ih
    change Fintype (Unit ⊕ P.Leaf)
    infer_instance

def leafStart : {ℓ : ℕ} → (P : OpenPathPartition ℓ) → P.Leaf → ℕ
  | _, .single _ => fun _ ↦ 0
  | _, .split L P => fun
    | Sum.inl _ => 0
    | Sum.inr j => L+P.leafStart j

def leafLength : {ℓ : ℕ} → (P : OpenPathPartition ℓ) → P.Leaf → ℕ
  | _, .single ℓ => fun _ ↦ ℓ
  | _, .split L P => fun
    | Sum.inl _ => L
    | Sum.inr j => P.leafLength j

theorem leafStart_add_leafLength_le (P : OpenPathPartition ℓ) (i : P.Leaf) :
    P.leafStart i+P.leafLength i≤ℓ := by
  induction P with
  | single => exact Nat.zero_add _ |>.le
  | @split L M P ih =>
    change Unit ⊕ P.Leaf at i
    rcases i with _ | i
    · change 0+L≤L+M
      omega
    · change (L+P.leafStart i)+P.leafLength i≤L+M
      have := ih i
      omega

theorem leafLength_ge_of_minimumLength (P : OpenPathPartition ℓ) {n : ℕ}
    (hP : P.minimumLength n) (i : P.Leaf) : n≤P.leafLength i := by
  induction P with
  | single => exact hP
  | split L P ih =>
    change Unit ⊕ P.Leaf at i
    rcases i with _ | i
    · exact hP.1
    · exact ih hP.2 i

theorem disjoint_leafIntervals (P : OpenPathPartition ℓ) :
    Pairwise (fun i j ↦ P.leafStart i+P.leafLength i≤P.leafStart j ∨
      P.leafStart j+P.leafLength j≤P.leafStart i) := by
  induction P with
  | single L =>
    intro i j hij
    let : Subsingleton (OpenPathPartition.single L).Leaf := by
      change Subsingleton Unit
      infer_instance
    exact (hij (Subsingleton.elim _ _)).elim
  | split L P ih =>
    intro i j hij
    change Unit ⊕ P.Leaf at i j
    rcases i with i | i <;> rcases j with j | j
    · exact (hij (congrArg Sum.inl (Subsingleton.elim i j))).elim
    · left
      change 0+L≤L+P.leafStart j
      omega
    · right
      change 0+L≤L+P.leafStart i
      omega
    · have hNe : i≠j := fun h ↦ hij (congrArg Sum.inr h)
      rcases ih hNe with h | h
      · left
        change (L+P.leafStart i)+P.leafLength i≤L+P.leafStart j
        omega
      · right
        change (L+P.leafStart j)+P.leafLength j≤L+P.leafStart i
        omega

def leafSiteEmbedding (W : ℕ) (P : OpenPathPartition ℓ) (i : P.Leaf) :
    Site W (P.leafLength i) ↪ Site W ℓ :=
  boxIntervalSiteEmbedding W (P.leafStart i) (P.leafStart_add_leafLength_le i)

def leafMatrix (P : OpenPathPartition ℓ) (A : BandMatrix W ℓ) (i : P.Leaf) :
    BandMatrix W (P.leafLength i) :=
  A.submatrix (P.leafSiteEmbedding W i) (P.leafSiteEmbedding W i)

theorem measurePreserving_leafMatrix (W : ℕ) (P : OpenPathPartition ℓ) :
    MeasurePreserving (fun A : BandMatrix W ℓ ↦ P.leafMatrix A)
      (openMatrixLaw W ℓ) (Measure.pi (fun i ↦ openMatrixLaw W (P.leafLength i))) :=
  measurePreserving_openIntervalFamily W P.leafStart P.leafLength P.leafStart_add_leafLength_le P.disjoint_leafIntervals

theorem measurePreserving_ringLeafMatrix (W : ℕ) (P : OpenPathPartition ℓ) :
    MeasurePreserving (fun A : BandMatrix W ℓ ↦ P.leafMatrix (cutPeriodicWrap A))
      (matrixLaw W ℓ) (Measure.pi (fun i ↦ openMatrixLaw W (P.leafLength i))) :=
  measurePreserving_ringOpenIntervalFamily W P.leafStart P.leafLength P.leafStart_add_leafLength_le P.disjoint_leafIntervals

theorem eigenvalueCount_eq_sum (S : Set ℂ) (P : OpenPathPartition ℓ) (A : BandMatrix W ℓ) :
    P.eigenvalueCount S A=∑ i, eigenvalueCountIn (P.leafMatrix A i) S := by
  classical
  induction P with
  | single L =>
    have h : (OpenPathPartition.single L).leafMatrix A ()=A := by
      ext i j
      have he (x : Site W L) : ((OpenPathPartition.single L).leafSiteEmbedding W ()) x=x := by
        apply Prod.ext
        · apply Fin.ext
          exact zero_add _
        · rfl
      change A (((OpenPathPartition.single L).leafSiteEmbedding W ()) i)
        (((OpenPathPartition.single L).leafSiteEmbedding W ()) j)=A i j
      rw [he i,he j]
    let : Unique (OpenPathPartition.single L).Leaf := by
      change Unique Unit
      infer_instance
    rw [Fintype.sum_unique]
    change eigenvalueCountIn A S=eigenvalueCountIn ((OpenPathPartition.single L).leafMatrix A ()) S
    rw [h]
    rfl
  | @split L M P ih =>
    let eL := pathSplitLeftEmbedding W L M
    let eR := pathSplitRightEmbedding W L M
    have hL (i : Unit) : (OpenPathPartition.split L P).leafMatrix A (.inl i)=A.submatrix eL eL := rfl
    have hR (i : P.Leaf) : (OpenPathPartition.split L P).leafMatrix A (.inr i)=P.leafMatrix (A.submatrix eR eR) i := by
      have hE : (P.leafSiteEmbedding W i).trans eR=(OpenPathPartition.split L P).leafSiteEmbedding W (.inr i) := by
        exact boxIntervalSiteEmbedding_trans_eq (W := W) L (P.leafStart i) (le_refl _)
          (P.leafStart_add_leafLength_le i) (by have := P.leafStart_add_leafLength_le i; omega)
      have hFun := congrArg (fun E : Site W (P.leafLength i) ↪ Site W (L+M) ↦ (E : Site W (P.leafLength i) → Site W (L+M))) hE
      unfold leafMatrix
      rw [Matrix.submatrix_submatrix]
      exact (congrArg (fun f : Site W (P.leafLength i) → Site W (L+M) ↦ A.submatrix f f) hFun).symm
    change eigenvalueCountIn (A.submatrix eL eL) S+P.eigenvalueCount S (A.submatrix eR eR)=
      ∑ i : Unit ⊕ P.Leaf, eigenvalueCountIn ((OpenPathPartition.split L P).leafMatrix A i) S
    rw [Fintype.sum_sum_type,ih]
    simp only [hL,hR,Fintype.sum_unique]
    rfl

end NHBandPoisson.OpenPathPartition
