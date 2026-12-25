module

public import NHBandPoisson.OpenKernelProjectiveWeight
public import NHBandPoisson.OpenKernelRegressionEquivariance
public import NHBandPoisson.KernelProjectionCofactors
public import NHBandPoisson.PinDiagonalDeterminant

/-! The projected tangent Gram determinant expressed without choosing an
orthonormal frame on the retained output hyperplane. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators Matrix ComplexConjugate

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem adjugate_unitary_conjugation {I : Type*} [Fintype I] [DecidableEq I]
    (U G : Matrix I I ℂ) (hU : U * Uᴴ = 1) :
    (U * G * Uᴴ).adjugate = U * G.adjugate * Uᴴ := by
  have hs : (Uᴴ).adjugate = (Uᴴ).det • U := by
    simpa only [Matrix.conjTranspose_conjTranspose] using
      unitary_adjugate_eq_det_smul_conjTranspose Uᴴ
        (by simpa only [Matrix.conjTranspose_conjTranspose] using mul_eq_one_comm.mp hU)
  have hD : (Uᴴ).det * U.det = 1 := by
    rw [← Matrix.det_mul, mul_eq_one_comm.mp hU, Matrix.det_one]
  have hD' : U.det * (Uᴴ).det = 1 := by rw [mul_comm,hD]
  rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, hs,
    unitary_adjugate_eq_det_smul_conjTranspose U hU]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hD', one_smul, Matrix.mul_assoc]

theorem directionInner_unitary_mulVec {I : Type*} [Fintype I] [DecidableEq I]
    (U : Matrix I I ℂ) (hU : Uᴴ * U = 1) (x y : I → ℂ) :
    directionInner (U *ᵥ x) (U *ᵥ y) = directionInner x y := by
  have hconj : (fun j ↦ conj ((U *ᵥ x) j)) = (fun j ↦ conj (x j)) ᵥ* Uᴴ := by
    funext j
    simp only [Matrix.mulVec, Matrix.vecMul, dotProduct, map_sum, map_mul, Matrix.conjTranspose_apply]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  unfold directionInner
  change (fun j ↦ conj ((U *ᵥ x) j)) ⬝ᵥ (U *ᵥ y) = _
  rw [hconj, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU, Matrix.vecMul_one]
  rfl

def kernelEmbeddedDirection (b : Fin ℓ) (o : Fin W → ℂ) : BandVector W ℓ :=
  fun j ↦ if j.1 = b then o j.2 else 0

theorem kernelEmbeddedDirection_mulVec (U : Fin ℓ → Matrix (Fin W) (Fin W) ℂ)
    (b : Fin ℓ) (o : Fin W → ℂ) :
    kernelEmbeddedDirection b (U b *ᵥ o) = diagonalBlockMatrix U *ᵥ kernelEmbeddedDirection b o := by
  funext j
  obtain ⟨c,r⟩ := j
  rw [diagonalBlockMatrix_mulVec_block]
  by_cases h : c=b
  · subst c
    simp [kernelEmbeddedDirection]
  · have hz : (fun j : Fin W ↦ kernelEmbeddedDirection b o (c,j)) = 0 := by
      funext j
      simp [kernelEmbeddedDirection,h]
    rw [hz, Matrix.mulVec_zero]
    simp [kernelEmbeddedDirection,h]

theorem kernelEmbeddedDirection_basis (i : Site W ℓ) :
    kernelEmbeddedDirection i.1 (Pi.single i.2 (1 : ℂ)) = Pi.single i 1 := by
  funext j
  by_cases h : j.1 = i.1
  · by_cases h' : j.2 = i.2
    · have he : j = i := Prod.ext h h'
      subst j
      simp [kernelEmbeddedDirection]
    · have he : j ≠ i := fun e ↦ h' (congrArg Prod.snd e)
      simp [kernelEmbeddedDirection,h,h',Pi.single_eq_of_ne he]
  · have he : j ≠ i := fun e ↦ h (congrArg Prod.fst e)
    simp [kernelEmbeddedDirection,h,Pi.single_eq_of_ne he]

/-- The Gram cofactor in the omitted output direction, expressed as a
quadratic form in the adjugate of the full Gram matrix. -/
noncomputable def kernelProjectedGram (R : BandMatrix W ℓ) (b : Fin ℓ) (o : Fin W → ℂ) : ℝ :=
  let w := kernelEmbeddedDirection b o
  (directionInner w ((R * Rᴴ).adjugate *ᵥ w)).re

theorem kernelProjectedGram_basis (R : BandMatrix W ℓ) (i : Site W ℓ) :
    let C := R.submatrix (Subtype.val : DeletedSite i → Site W ℓ) id
    kernelProjectedGram R i.1 (Pi.single i.2 (1 : ℂ)) = (C * Cᴴ).det.re := by
  dsimp only [kernelProjectedGram]
  rw [kernelEmbeddedDirection_basis]
  have hD (S : BandMatrix W ℓ) : directionInner (Pi.single i 1 : BandVector W ℓ)
      (S *ᵥ Pi.single i 1) = S i i := by
    rw [Matrix.mulVec_single]
    unfold directionInner
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  rw [hD,adjugate_diag_eq_principalMinor_det]
  congr 2

theorem kernelProjectedGram_conjugation (R : BandMatrix W ℓ)
    (U : Fin ℓ → Matrix (Fin W) (Fin W) ℂ) (hU : ∀ b, U b * (U b)ᴴ = 1)
    (b : Fin ℓ) (o : Fin W → ℂ) :
    let D := diagonalBlockMatrix U
    kernelProjectedGram (D * R * Dᴴ) b (U b *ᵥ o) = kernelProjectedGram R b o := by
  let D := diagonalBlockMatrix U
  let w := kernelEmbeddedDirection b o
  have hD : D * Dᴴ = 1 := diagonalBlockMatrix_mul_conjTranspose U hU
  have hD' : Dᴴ * D = 1 := mul_eq_one_comm.mp hD
  have hR : (D * R * Dᴴ) * (D * R * Dᴴ)ᴴ = D * (R * Rᴴ) * Dᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Dᴴ D (Rᴴ * Dᴴ),hD',Matrix.one_mul]
  change kernelProjectedGram (D * R * Dᴴ) b (U b *ᵥ o) = _
  unfold kernelProjectedGram
  dsimp only
  rw [kernelEmbeddedDirection_mulVec, hR,adjugate_unitary_conjugation _ _ hD]
  have hM : (D * (R * Rᴴ).adjugate * Dᴴ) *ᵥ (D *ᵥ w) = D *ᵥ ((R * Rᴴ).adjugate *ᵥ w) := by
    rw [Matrix.mulVec_mulVec,Matrix.mul_assoc (D * (R * Rᴴ).adjugate),hD',Matrix.mul_one,
      ← Matrix.mulVec_mulVec]
  change (directionInner (D *ᵥ w) ((D * (R * Rᴴ).adjugate * Dᴴ) *ᵥ (D *ᵥ w))).re = _
  rw [hM,directionInner_unitary_mulVec D hD']

end NHBandPoisson
