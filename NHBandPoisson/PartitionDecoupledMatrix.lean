module

public import NHBandPoisson.PartitionCollarPrincipalMatrix

/-! The decoupled box matrix uses the original scalar coordinates, with
the entries between distinct leaves of the partition set to zero. -/

@[expose] public section

open MeasureTheory
open scoped Matrix BigOperators

namespace NHBandPoisson.OpenPathPartition

variable {W ℓ : ℕ}

def leafSiteMap (P : OpenPathPartition ℓ) (W : ℕ) :
    (Σ i : P.Leaf,Site W (P.leafLength i)) → Site W ℓ :=
  fun p ↦ P.leafSiteEmbedding W p.1 p.2

private theorem leafSiteMap_injective (P : OpenPathPartition ℓ) (W : ℕ) :
    Function.Injective (leafSiteMap P W) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  by_cases he : i=j
  · subst j
    exact congrArg (Sigma.mk i) ((P.leafSiteEmbedding W i).injective h)
  · have hv := congrArg (fun p : Site W ℓ ↦ p.1.val) h
    change P.leafStart i+x.1.val=P.leafStart j+y.1.val at hv
    have hSep := P.disjoint_leafIntervals he
    have hi := x.1.isLt
    have hj := y.1.isLt
    omega

noncomputable def leafSiteEquiv (P : OpenPathPartition ℓ) (W : ℕ) :
    (Σ i : P.Leaf,Site W (P.leafLength i)) ≃ Site W ℓ :=
  Equiv.ofBijective (leafSiteMap P W) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨leafSiteMap_injective P W,?_⟩
    rw [Fintype.card_sigma,card_site]
    simp_rw [card_site,← Finset.mul_sum,P.sum_leafLength])

theorem leafSiteEquiv_apply (P : OpenPathPartition ℓ) (W : ℕ)
    (i : P.Leaf) (x : Site W (P.leafLength i)) :
    P.leafSiteEquiv W ⟨i,x⟩=P.leafSiteEmbedding W i x := rfl

noncomputable def leafIndex (P : OpenPathPartition ℓ) (x : Site W ℓ) : P.Leaf :=
  ((P.leafSiteEquiv W).symm x).1

theorem leafIndex_leafSiteEmbedding (P : OpenPathPartition ℓ) (i : P.Leaf)
    (x : Site W (P.leafLength i)) :
    P.leafIndex (P.leafSiteEmbedding W i x)=i := by
  rw [← leafSiteEquiv_apply]
  exact congrArg Sigma.fst ((P.leafSiteEquiv W).symm_apply_apply ⟨i,x⟩)

theorem leafIndex_eq_of_block_mem (P : OpenPathPartition ℓ) (i : P.Leaf)
    (x : Site W ℓ) (hx : P.leafStart i≤x.1.val) (hx' : x.1.val<P.leafStart i+P.leafLength i) :
    P.leafIndex x=i := by
  let y : Site W (P.leafLength i) := (⟨x.1.val-P.leafStart i,by omega⟩,x.2)
  have hy : P.leafSiteEmbedding W i y=x := by
    apply Prod.ext
    · apply Fin.ext
      change P.leafStart i+(x.1.val-P.leafStart i)=x.1.val
      omega
    · rfl
  rw [← hy,leafIndex_leafSiteEmbedding]

noncomputable def decoupledMatrix (P : OpenPathPartition ℓ) (A : BandMatrix W ℓ) : BandMatrix W ℓ := by
  classical
  exact Matrix.of fun x y ↦ if P.leafIndex x=P.leafIndex y then A x y else 0

theorem decoupledMatrix_apply_same_leaf (P : OpenPathPartition ℓ) (A : BandMatrix W ℓ)
    {x y : Site W ℓ} (h : P.leafIndex x=P.leafIndex y) :
    P.decoupledMatrix A x y=A x y := by
  classical
  simp only [decoupledMatrix,Matrix.of_apply,ite_eq_left h]

theorem decoupledMatrix_apply_distinct_leaf (P : OpenPathPartition ℓ) (A : BandMatrix W ℓ)
    {x y : Site W ℓ} (h : P.leafIndex x≠P.leafIndex y) :
    P.decoupledMatrix A x y=0 := by
  classical
  simp only [decoupledMatrix,Matrix.of_apply,ite_eq_right h]

theorem decoupledMatrix_zero_of_zero (P : OpenPathPartition ℓ) (A : BandMatrix W ℓ)
    {x y : Site W ℓ} (h : A x y=0) : P.decoupledMatrix A x y=0 := by
  classical
  simp [decoupledMatrix,h]

theorem eigenvalueCountIn_decoupledMatrix (P : OpenPathPartition ℓ) (A : BandMatrix W ℓ) (S : Set ℂ) :
    eigenvalueCountIn (P.decoupledMatrix A) S=P.eigenvalueCount S A := by
  classical
  let E := P.leafSiteEquiv W
  let B := (P.decoupledMatrix A).submatrix E E
  have hD (i : P.Leaf) (x y : Site W (P.leafLength i)) :
      B ⟨i,x⟩ ⟨i,y⟩=P.leafMatrix A i x y := by
    change P.decoupledMatrix A (P.leafSiteEmbedding W i x) (P.leafSiteEmbedding W i y)=_
    rw [decoupledMatrix_apply_same_leaf]
    · rfl
    · rw [leafIndex_leafSiteEmbedding,leafIndex_leafSiteEmbedding]
  have hO {i j : P.Leaf} (hij : i≠j) (x : Site W (P.leafLength i)) (y : Site W (P.leafLength j)) :
      B ⟨i,x⟩ ⟨j,y⟩=0 := by
    change P.decoupledMatrix A (P.leafSiteEmbedding W i x) (P.leafSiteEmbedding W j y)=0
    apply decoupledMatrix_apply_distinct_leaf
    simpa only [leafIndex_leafSiteEmbedding] using hij
  rw [← matrixEigenvalueCount_band,← matrixEigenvalueCount_submatrix_equiv _ E,
    matrixEigenvalueCount_eq_sum_of_sigmaBlocks B _ hD hO S,P.eigenvalueCount_eq_sum]
  simp only [matrixEigenvalueCount_band]

theorem leafMatrix_decoupledMatrix (P : OpenPathPartition ℓ) (A : BandMatrix W ℓ) (i : P.Leaf) :
    P.leafMatrix (P.decoupledMatrix A) i=P.leafMatrix A i := by
  ext x y
  change P.decoupledMatrix A (P.leafSiteEmbedding W i x) (P.leafSiteEmbedding W i y)=_
  rw [P.decoupledMatrix_apply_same_leaf]
  · rfl
  · simp only [P.leafIndex_leafSiteEmbedding]

theorem measurePreserving_decoupledRing_leafMatrix (W : ℕ) (P : OpenPathPartition ℓ) :
    MeasurePreserving (fun A : BandMatrix W ℓ ↦ P.leafMatrix (P.decoupledMatrix (cutPeriodicWrap A)))
      (matrixLaw W ℓ) (Measure.pi (fun i ↦ openMatrixLaw W (P.leafLength i))) := by
  have h (A : BandMatrix W ℓ) :
      P.leafMatrix (P.decoupledMatrix (cutPeriodicWrap A))=P.leafMatrix (cutPeriodicWrap A) := by
    funext i
    exact P.leafMatrix_decoupledMatrix _ i
  simpa only [h] using P.measurePreserving_ringLeafMatrix W

end NHBandPoisson.OpenPathPartition
