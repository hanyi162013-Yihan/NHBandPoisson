module

public import NHBandPoisson.OpenBlockStepMoment
public import NHBandPoisson.RingBlockRotation

/-! Removing the first block of a ring opens a path. The two surviving
terms in the Green row enter this path from its opposite endpoints. -/

@[expose] public section

open MeasureTheory
open scoped Matrix BigOperators

namespace NHBandPoisson

variable {W m ℓ : ℕ}

def ringPathSupportedMatrix (A : BandMatrix W ℓ) : Prop :=
  ∀ i j : Site W ℓ, ¬Adjacent i.1 j.1 → A i j=0

theorem ae_ringMatrixLaw_supported (W ℓ : ℕ) : ∀ᵐ A ∂matrixLaw W ℓ, ringPathSupportedMatrix A := by
  rw [matrixLaw,(measurableEmbedding_assemble W ℓ).ae_map_iff]
  exact Filter.Eventually.of_forall fun x i j h ↦ assemble_zero_off_band x h

theorem ringPathSupportedMatrix_shift (A : BandMatrix W ℓ) (hA : ringPathSupportedMatrix A) (z : ℂ) :
    ringPathSupportedMatrix (shiftedBandMatrix A z) := by
  intro i j h
  have hij : i≠j := fun he ↦ h (Or.inl (congrArg Prod.fst he))
  simp [shiftedBandMatrix,hij,hA i j h]

theorem ringAdjacent_zero_succ_iff (j : Fin (m+2)) :
    Adjacent (0 : Fin (m+3)) j.succ ↔ j=0 ∨ j=Fin.last (m+1) := by
  constructor
  · rintro (h | h | h)
    · exact (Fin.succ_ne_zero _ h.symm).elim
    · left
      apply Fin.ext
      change (0+1)%(m+3)=j.val+1 at h
      change j.val=0
      rw [Nat.mod_eq_of_lt (by omega)] at h
      omega
    · right
      apply Fin.ext
      change (j.val+1+1)%(m+3)=0 at h
      change j.val=m+1
      by_cases hlt : j.val+1+1<m+3
      · rw [Nat.mod_eq_of_lt hlt] at h
        omega
      · have he : j.val+1+1=m+3 := by have := j.isLt; omega
        omega
  · rintro (h | h)
    · subst j
      exact Or.inr (Or.inl (by change (0+1)%(m+3)=0+1; rw [Nat.mod_eq_of_lt (by omega)]))
    · subst j
      apply Or.inr
      apply Or.inr
      change ((m+1)+1+1)%(m+3)=0
      have h : m+1+1+1=m+3 := by omega
      rw [h,Nat.mod_self]

theorem ringResolvent_firstBlock_step (A : BandMatrix W (m+3)) (hA : ringPathSupportedMatrix A)
    (hM : A.det≠0) (hD : (openTailMatrix A).det≠0) (j : Fin (m+2)) :
    extractBlock A⁻¹ 0 j.succ = -(extractBlock A⁻¹ 0 0 *
      (extractBlock A 0 (Fin.succ 0)*extractBlock (openTailMatrix A)⁻¹ 0 j +
        extractBlock A 0 (Fin.succ (Fin.last (m+1)))*
          extractBlock (openTailMatrix A)⁻¹ (Fin.last (m+1)) j)) := by
  let e := firstBlockSplit W (m+2)
  let G := extractBlock A⁻¹ 0 0
  let B := A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr)
  let D := (openTailMatrix A)⁻¹
  let f (b : Fin (m+2)) := extractBlock A 0 b.succ*extractBlock D b j
  have h := submatrix_inv_cross_eq A e hM hD
  have hP : (B*D).submatrix id (fun t : Fin W ↦ (j,t))=∑ b, f b := by
    ext i k
    simp only [Matrix.submatrix_apply,id_eq,Matrix.sum_apply]
    rw [Matrix.mul_apply,Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun b _ ↦ by simp only [f,Matrix.mul_apply]; rfl
  have hS : (∑ b : Fin (m+2), f b) = f 0+f (Fin.last (m+1)) := by
    have hn : (0 : Fin (m+2))≠Fin.last (m+1) := by
      intro he
      have hv := congrArg Fin.val he
      simp at hv
    rw [← Finset.sum_pair hn]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro b _ hb
    have hZero : extractBlock A 0 b.succ=0 := by
      ext i k
      apply hA
      intro hr
      have he := ringAdjacent_zero_succ_iff b |>.mp hr
      exact hb (by simpa only [Finset.mem_insert,Finset.mem_singleton] using he)
    simp only [f,hZero,zero_mul]
  ext i k
  have hv := congrArg (fun M : Matrix (Fin W) (Site W (m+2)) ℂ ↦ M i (j,k)) h
  change A⁻¹ (0,i) (j.succ,k)=(-(G*B*D)) i (j,k) at hv
  change A⁻¹ (0,i) (j.succ,k)=(-(G*(f 0+f (Fin.last (m+1))))) i k
  rw [hv,Matrix.mul_assoc,← hS,← hP]
  rfl

def ringTailSiteEmbedding (W m : ℕ) : Site W (m+2) ↪ Site W (m+3) :=
  boxIntervalSiteEmbedding W 1 (by omega)

theorem openTailMatrix_eq_ringTailSubmatrix (A : BandMatrix W (m+3)) :
    openTailMatrix A=A.submatrix (ringTailSiteEmbedding W m) (ringTailSiteEmbedding W m) := by
  have h (i : Site W (m+2)) : openTailSite i=ringTailSiteEmbedding W m i := by
    apply Prod.ext
    · apply Fin.ext
      change i.1.val+1=1+i.1.val
      omega
    · rfl
  ext i j
  exact congrArg₂ A (h i) (h j)

theorem matrixLaw_map_ringTail (W m : ℕ) :
    (matrixLaw W (m+3)).map openTailMatrix=openMatrixLaw W (m+2) := by
  have h : (openTailMatrix : BandMatrix W (m+3) → BandMatrix W (m+2)) =
      fun A ↦ A.submatrix (ringTailSiteEmbedding W m) (ringTailSiteEmbedding W m) :=
    funext openTailMatrix_eq_ringTailSubmatrix
  rw [h]
  exact matrixLaw_map_boxInterval W 1 (by omega) (by omega)

theorem ae_ringTail_shifted_det_ne_zero (hW : 0<W) (z : ℂ) :
    ∀ᵐ A ∂matrixLaw W (m+3), (openTailMatrix (shiftedBandMatrix A z)).det≠0 := by
  filter_upwards [ae_ring_det_shift_submatrix_ne_zero hW (ringTailSiteEmbedding W m) z] with A hA
  rwa [openTailMatrix_eq_ringTailSubmatrix,submatrix_shiftedBandMatrix]

end NHBandPoisson
