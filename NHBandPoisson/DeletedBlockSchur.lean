module

public import NHBandPoisson.OpenEndpointGapBound

/-! Resolve a block row using the inverse of the complement of its
diagonal block. This formula applies both on a path and on a ring. -/

@[expose] public section

open MeasureTheory
open scoped Matrix BigOperators

namespace NHBandPoisson

variable {W ℓ : ℕ}

abbrev DeletedBlock {ℓ : ℕ} (a : Fin ℓ) := {b : Fin ℓ // b≠a}

abbrev DeletedBlockSite (W : ℕ) {ℓ : ℕ} (a : Fin ℓ) := DeletedBlock a × Fin W

def blockSiteEmbedding (W : ℕ) (a : Fin ℓ) : Fin W ↪ Site W ℓ :=
  ⟨fun i ↦ (a,i),fun _ _ h ↦ congrArg Prod.snd h⟩

def deletedBlockSiteEmbedding (W : ℕ) (a : Fin ℓ) : DeletedBlockSite W a ↪ Site W ℓ :=
  ⟨fun i ↦ (i.1.val,i.2),fun _ _ h ↦ Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (fun t : Site W ℓ ↦ t.2) h)⟩

def deletedBlockSplit (W : ℕ) (a : Fin ℓ) : Fin W ⊕ DeletedBlockSite W a ≃ Site W ℓ where
  toFun := Sum.elim (blockSiteEmbedding W a) (deletedBlockSiteEmbedding W a)
  invFun i := if h : i.1=a then .inl i.2 else .inr (⟨i.1,h⟩,i.2)
  left_inv i := by
    rcases i with i | ⟨b,j⟩
    · change (if h : a=a then (Sum.inl i : Fin W ⊕ DeletedBlockSite W a) else Sum.inr (⟨a,h⟩,i))=Sum.inl i
      rw [dite_eq_left rfl]
    · change (if h : b.val=a then (Sum.inl j : Fin W ⊕ DeletedBlockSite W a) else Sum.inr (⟨b.val,h⟩,j))=Sum.inr (b,j)
      rw [dite_eq_right b.property]
  right_inv i := by
    change Sum.elim (blockSiteEmbedding W a) (deletedBlockSiteEmbedding W a)
      (if h : i.1=a then Sum.inl i.2 else Sum.inr (⟨i.1,h⟩,i.2))=i
    by_cases h : i.1=a
    · rw [dite_eq_left h]
      exact Prod.ext h.symm rfl
    · rw [dite_eq_right h]
      rfl

def deletedBlockMatrix (A : BandMatrix W ℓ) (a : Fin ℓ) :
    Matrix (DeletedBlockSite W a) (DeletedBlockSite W a) ℂ :=
  A.submatrix (deletedBlockSiteEmbedding W a) (deletedBlockSiteEmbedding W a)

def deletedBlockRow (A : BandMatrix W ℓ) (a : Fin ℓ) : Matrix (Fin W) (DeletedBlockSite W a) ℂ :=
  A.submatrix (blockSiteEmbedding W a) (deletedBlockSiteEmbedding W a)

def deletedBlockCol (A : BandMatrix W ℓ) (a : Fin ℓ) : Matrix (DeletedBlockSite W a) (Fin W) ℂ :=
  A.submatrix (deletedBlockSiteEmbedding W a) (blockSiteEmbedding W a)

def deletedBlockExtract {a : Fin ℓ} (A : Matrix (DeletedBlockSite W a) (DeletedBlockSite W a) ℂ)
    (b c : DeletedBlock a) : Matrix (Fin W) (Fin W) ℂ :=
  A.submatrix (fun i ↦ (b,i)) (fun j ↦ (c,j))

noncomputable def deletedBlockSchurShift (A : BandMatrix W ℓ) (a : Fin ℓ) : Matrix (Fin W) (Fin W) ℂ :=
  -(deletedBlockRow A a*(deletedBlockMatrix A a)⁻¹*deletedBlockCol A a)

theorem measurable_deletedBlockSchurShift (W : ℕ) (a : Fin ℓ) :
    Measurable (fun A : BandMatrix W ℓ ↦ deletedBlockSchurShift A a) := by
  have hB : Measurable (fun A : BandMatrix W ℓ ↦ deletedBlockRow A a) :=
    (continuous_id.matrix_submatrix _ _).measurable
  have hC : Measurable (fun A : BandMatrix W ℓ ↦ deletedBlockCol A a) :=
    (continuous_id.matrix_submatrix _ _).measurable
  have hD : Measurable (fun A : BandMatrix W ℓ ↦ (deletedBlockMatrix A a)⁻¹) :=
    measurable_complexMatrixInverse.comp (continuous_id.matrix_submatrix _ _).measurable
  exact (measurable_matrixMul_complex (measurable_matrixMul_complex hB hD) hC).neg

theorem extractBlock_inv_diag_eq_deletedBlockSchur (A : BandMatrix W ℓ) (a : Fin ℓ)
    (hA : A.det≠0) (hD : (deletedBlockMatrix A a).det≠0) :
    extractBlock A⁻¹ a a=(deletedBlockSchurShift A a+extractBlock A a a)⁻¹ := by
  have h := submatrix_inv_eq_schur A (deletedBlockSplit W a) hA hD
  change extractBlock A⁻¹ a a=(_-_)⁻¹ at h
  rw [h]
  congr 1
  change extractBlock A a a-deletedBlockRow A a*(deletedBlockMatrix A a)⁻¹*deletedBlockCol A a=
    -(deletedBlockRow A a*(deletedBlockMatrix A a)⁻¹*deletedBlockCol A a)+extractBlock A a a
  abel

theorem extractBlock_inv_row_eq_deletedBlockSum (A : BandMatrix W ℓ) (a : Fin ℓ)
    (b : DeletedBlock a) (hA : A.det≠0) (hD : (deletedBlockMatrix A a).det≠0) :
    extractBlock A⁻¹ a b.val =
      -(extractBlock A⁻¹ a a * ∑ c : DeletedBlock a,
        extractBlock A a c.val * deletedBlockExtract (deletedBlockMatrix A a)⁻¹ c b) := by
  let G := extractBlock A⁻¹ a a
  let B := deletedBlockRow A a
  let D := (deletedBlockMatrix A a)⁻¹
  have h := submatrix_inv_cross_eq A (deletedBlockSplit W a) hA hD
  have hEq : (B*D).submatrix id (fun j : Fin W ↦ (b,j)) =
      ∑ c : DeletedBlock a, extractBlock A a c.val*deletedBlockExtract D c b := by
    ext i j
    simp only [Matrix.submatrix_apply,id_eq,Matrix.sum_apply]
    rw [Matrix.mul_apply,Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun c _ ↦ by simp only [Matrix.mul_apply]; rfl
  ext i j
  have hVal := congrArg (fun T : Matrix (Fin W) (DeletedBlockSite W a) ℂ ↦ T i (b,j)) h
  change A⁻¹ (a,i) (b.val,j) = (-(G*B*D)) i (b,j) at hVal
  change A⁻¹ (a,i) (b.val,j) = (-(G*(∑ c : DeletedBlock a,
    extractBlock A a c.val*deletedBlockExtract D c b))) i j
  rw [hVal,Matrix.mul_assoc,← hEq]
  rfl

/-- Exterior equality keeps every relevant block of the Schur shift
fixed when the entries of a single diagonal block are resampled. -/
def bondExteriorEq (a b : Fin ℓ) (A B : BandMatrix W ℓ) : Prop :=
  ∀ i j, i.1≠a ∨ j.1≠b → A i j=B i j

abbrev blockExteriorEq (a : Fin ℓ) (A B : BandMatrix W ℓ) : Prop :=
  bondExteriorEq a a A B

theorem blockExteriorEq_shifted {a : Fin ℓ} {A B : BandMatrix W ℓ}
    (h : blockExteriorEq a A B) (z : ℂ) :
    blockExteriorEq a (shiftedBandMatrix A z) (shiftedBandMatrix B z) := by
  intro i j hij
  simp only [shiftedBandMatrix,Matrix.sub_apply,h i j hij]

theorem deletedBlockMatrix_eq_of_exterior {a : Fin ℓ} {A B : BandMatrix W ℓ} (h : blockExteriorEq a A B) :
    deletedBlockMatrix A a=deletedBlockMatrix B a := by
  ext i j
  exact h _ _ (Or.inl i.1.property)

theorem deletedBlockSchurShift_eq_of_exterior {a : Fin ℓ} {A B : BandMatrix W ℓ}
    (h : blockExteriorEq a A B) : deletedBlockSchurShift A a=deletedBlockSchurShift B a := by
  have hR : deletedBlockRow A a=deletedBlockRow B a := by
    ext i j
    exact h _ _ (Or.inr j.1.property)
  have hC : deletedBlockCol A a=deletedBlockCol B a := by
    ext i j
    exact h _ _ (Or.inl i.1.property)
  rw [deletedBlockSchurShift,deletedBlockSchurShift,hR,hC,deletedBlockMatrix_eq_of_exterior h]

end NHBandPoisson
