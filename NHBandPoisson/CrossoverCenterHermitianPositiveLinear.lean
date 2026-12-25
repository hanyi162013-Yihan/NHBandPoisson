module

public import NHBandPoisson.CrossoverCenterPositiveHeightHessian
public import NHBandPoisson.CrossoverCenterScalarPositiveTrace
public import NHBandPoisson.CrossoverCompactCubicTensorMoment

/-! The Hermitian positive linear edge jet separates into scalar
positive edge jets along a Frobenius coordinate basis. -/

@[expose] public noncomputable section

open Matrix
open scoped Fin.CommRing Kronecker

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "P" => Matrix (F×F) (F×F) ℂ
local notation "J" => Fin (l+1)
local notation "G" => Matrix ((J⊕J)×(F×F)) ((J⊕J)×(F×F)) ℂ
local notation "prev" => Equiv.symm (finRotate (l+1))
local notation "next" => finRotate (l+1)

set_option maxHeartbeats 5000000 in
theorem crossoverCenterPositiveCovarianceLinear_hermitian_mass (p x : M)
    (hp : p.IsHermitian) (hx : x.IsHermitian) :
    crossoverCenterPositiveCovarianceLinear (-((1/2:ℂ) • p)) ((1/2:ℂ) • x) =
      Matrix.fromBlocks ((2/27:ℂ) • p+(1/27:ℂ) • x)
        ((-(1/54):ℂ) • p+(2/27:ℂ) • x)
        ((-(1/54):ℂ) • p+(2/27:ℂ) • x)
        ((-(1/27):ℂ) • p+(4/27:ℂ) • x) := by
  have h : star (1/2:ℂ)=1/2 := by
    rw [show (1/2:ℂ)=((1/2:ℝ):ℂ) by norm_num,Complex.star_def,Complex.conj_ofReal]
  unfold crossoverCenterPositiveCovarianceLinear
  dsimp only
  congr 1 <;> simp only [Matrix.conjTranspose_neg,Matrix.conjTranspose_smul,h,hp.eq,hx.eq,
    smul_add,smul_smul,smul_neg,neg_smul,sub_eq_add_neg]
  all_goals module

private theorem shifted_positive_sum {L : Type*} [Fintype L]
    (d : J) (f : L→J→ℂ) (H : L→M) :
    ginibreShiftedBlockPerturbation false false d
      (fun i ↦ (∑ p, f p i • H p) ⊗ₖ (1:M)) =
      ∑ p, crossoverCenterScalarEdgeOffset d (f p) ⊗ₖ (H p ⊗ₖ (1:M)) := by
  have h (a b : Bool) (i j : J) (u v : F×F) :
      ginibreShiftedBlockPerturbation false false d
        (fun i ↦ (∑ p, f p i • H p) ⊗ₖ (1:M))
        (ginibreSiteEdgeLabel a i,u) (ginibreSiteEdgeLabel b j,v) =
      (∑ p, crossoverCenterScalarEdgeOffset d (f p) ⊗ₖ (H p ⊗ₖ (1:M)) : G)
        (ginibreSiteEdgeLabel a i,u) (ginibreSiteEdgeLabel b j,v) := by
    rw [ginibreShiftedBlockPerturbation_apply_labels]
    cases a <;> cases b <;>
      simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, ginibreSiteEdgeLabel,
        crossoverCenterScalarEdgeOffset_apply]
    by_cases he : j=i+d <;>
      simp [he,Finset.sum_mul,mul_assoc]
  ext ⟨i,u⟩ ⟨j,v⟩
  cases i <;> cases j
  · exact h true true _ _ _ _
  · exact h true false _ _ _ _
  · exact h false true _ _ _ _
  · exact h false false _ _ _ _

set_option maxHeartbeats 18000000 in
theorem crossoverCenterPositiveMatrixLinear_hermitian_sum {L : Type*} [Fintype L]
    (b : L→J→ℝ) (H : L→M) (hH : ∀ p,(H p).IsHermitian) :
    let X (i : J) : M := ∑ p, (b p i:ℂ) • H p
    crossoverCenterPositiveMatrixLinear (fun i ↦ (1/2:ℂ) • X i) =
      ∑ p, crossoverCenterScalarPositiveLinear (b p) ⊗ₖ (H p ⊗ₖ (1:M)) := by
  intro X
  have hX (i : J) : (X i).IsHermitian := by
    change (X i)ᴴ=X i
    simp only [X,Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,
      Complex.star_def,Complex.conj_ofReal,(hH _).eq]
  let L₀ (i : J) := crossoverCenterPositiveCovarianceLinear
    (-((1/2:ℂ) • X (prev i))) ((1/2:ℂ) • X i)
  have hL₀ (i : J) : L₀ i =
      Matrix.fromBlocks ((2/27:ℂ) • X (prev i)+(1/27:ℂ) • X i)
        ((-(1/54):ℂ) • X (prev i)+(2/27:ℂ) • X i)
        ((-(1/54):ℂ) • X (prev i)+(2/27:ℂ) • X i)
        ((-(1/27):ℂ) • X (prev i)+(4/27:ℂ) • X i) :=
    crossoverCenterPositiveCovarianceLinear_hermitian_mass (X (prev i)) (X i) (hX _) (hX _)
  have hL : crossoverCenterPositiveMatrixLinear (fun i ↦ (1/2:ℂ) • X i) =
      crossoverCenterSpatialCovariancePerturbation L₀ := by
    simp only [L₀,crossoverCenterPositiveMatrixLinear,crossoverCenterSpatialCovariancePerturbation,
      crossoverCenterPositiveCovarianceLinear,Matrix.toBlocks_fromBlocks₁₁,Matrix.toBlocks_fromBlocks₁₂,
      Matrix.toBlocks_fromBlocks₂₁,Matrix.toBlocks_fromBlocks₂₂,neg_smul]
  let f₀ (p : L) (i : J) : ℂ := ((2*b p i+(b p (next i)-b p (prev i))/3)/9:ℝ)
  let f₁ (p : L) (i : J) : ℂ := ((2*b p (next i)/3-b p i/6)/9:ℝ)
  let f₂ (p : L) (i : J) : ℂ := ((2*b p i/3-b p (prev i)/6)/9:ℝ)
  have h₀ (i : J) : (L₀ (next i)).toBlocks₁₁+(L₀ i).toBlocks₂₂=
      ∑ p, f₀ p i • H p := by
    rw [hL₀,hL₀]
    simp only [Matrix.toBlocks_fromBlocks₁₁,Matrix.toBlocks_fromBlocks₂₂,Equiv.symm_apply_apply,
      X,Finset.smul_sum,← Finset.sum_add_distrib,smul_smul]
    apply Finset.sum_congr rfl
    intro p _
    rw [← add_smul,← add_smul,← add_smul]
    congr 1
    unfold f₀
    push_cast
    ring
  have h₁ (i : J) : (L₀ (next i)).toBlocks₁₂=∑ p, f₁ p i • H p := by
    rw [hL₀]
    simp only [Matrix.toBlocks_fromBlocks₁₂,Equiv.symm_apply_apply,
      X,Finset.smul_sum,← Finset.sum_add_distrib,smul_smul]
    apply Finset.sum_congr rfl
    intro p _
    rw [← add_smul]
    congr 1
    unfold f₁
    push_cast
    ring
  have h₂ (i : J) : (L₀ i).toBlocks₂₁=∑ p, f₂ p i • H p := by
    rw [hL₀]
    simp only [Matrix.toBlocks_fromBlocks₂₁,X,Finset.smul_sum,← Finset.sum_add_distrib,smul_smul]
    apply Finset.sum_congr rfl
    intro p _
    rw [← add_smul]
    congr 1
    unfold f₂
    push_cast
    ring
  rw [hL]
  simp only [crossoverCenterSpatialCovariancePerturbation,crossoverCenterSpatialEdgePerturbation,
    h₀,h₁,h₂,shifted_positive_sum,crossoverCenterScalarPositiveLinear,Matrix.add_kronecker,
    Finset.sum_add_distrib,f₀,f₁,f₂]

theorem crossoverCenterPositiveMatrixLinear_hermitian_frobenius (b : F×F→J→ℝ) :
    let X (i : J) := crossoverCompactFrobeniusCoordinates (k+1) (fun p ↦ b p i)
    crossoverCenterPositiveMatrixLinear (fun i ↦ (1/2:ℂ) • X i) =
      ∑ p, crossoverCenterScalarPositiveLinear (b p) ⊗ₖ
        (crossoverCompactHermitianBasis (k+1) p ⊗ₖ (1:M)) := by
  intro X
  have h (i : J) : X i=∑ p,(b p i:ℂ) • crossoverCompactHermitianBasis (k+1) p := by
    rw [show X i=crossoverCompactFrobeniusCoordinates (k+1) (fun p ↦ b p i) from rfl,
      crossoverCompactFrobeniusCoordinates_sum_basis]
    apply Finset.sum_congr rfl
    intro p _
    ext u v
    simp only [Matrix.smul_apply,Complex.real_smul,smul_eq_mul]
  simp only [h]
  exact crossoverCenterPositiveMatrixLinear_hermitian_sum b _ (fun _ ↦
    isHermitian_crossoverCompactFrobeniusCoordinates _)

end NHBandPoisson
