module

public import NHBandPoisson.CrossoverRankOneChartFrames
public import NHBandPoisson.CrossoverRankOneMixedRadials

/-! The signed physical rank-one determinant in the scalar
increment chart, with its two fixed transported normals. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "X" => (Fin 1 × Fin 1)
local notation "A" => ((X × Fin l) ⊕ X)
local notation "I" => (J × X)
local notation "S" => (I ⊕ I)

def crossoverRankOnePhysicalJacobian (b : J → ℝ) : ℝ :=
  (∑ i, (crossoverRankOnePhysicalMass b i)⁻¹)/((l+1:ℕ):ℝ)

theorem crossoverRankOnePhysicalJacobian_nonneg (b : J → ℝ) :
    0 ≤ crossoverRankOnePhysicalJacobian b := by
  unfold crossoverRankOnePhysicalJacobian
  exact div_nonneg (Finset.sum_nonneg fun i _ ↦ inv_nonneg.mpr (crossoverRankOnePhysicalMass_pos b i).le)
    (Nat.cast_nonneg _)

set_option synthInstance.maxSize 256 in
theorem exists_crossoverRankOnePhysicalChartBorder (b y : J → ℝ) (m : ℤ)
    (hy : (∑ i, y i)=2*Real.pi*(m:ℝ)) :
    let e := ginibreCycleModeToRingIndex l X
    let g := fun i ↦ crossoverRankOneScalarMatrix (Real.exp (-b ((finRotate (l+1)).symm i)/2):ℂ)
    let h := fun i ↦ crossoverRankOneScalarMatrix (Real.exp (b i/2):ℂ)
    let Y := crossoverRankOneAngularFrame y
    let Θ := (ginibreRingThetaMatrix g h).submatrix e e
    let K := (ginibreRingFlavorBlocks (ginibreRingEdgeBlocks g h Y)).submatrix e e
    let U := ginibreCycleFrameAdjoint l (crossoverRankOnePhysicalFrame b)
    let D := U*ginibreFlavoredCycleDifference l*U⁻¹
    ∃ Q₀ : Matrix A (X × Fin l) ℂ, ∃ P : Matrix S (Fin 2) ℂ, ∃ Q : Matrix (Fin 2) S ℂ,
      Matrix.fromCols Q₀ (U*ginibreCycleNormalColumns l) ∈ Matrix.unitaryGroup A ℂ ∧
      Pᴴ*P=1 ∧ Q*Qᴴ=1 ∧
      ∀ (R : J → ℂ) (a : ℂ),
      let B := (ginibreRingFlavorDiagonal (fun i ↦ crossoverRankOneScalarMatrix (R i)*(Y i).val)).submatrix e e
      (ginibreSpecialSiteCompressed B Θ K D a Q₀).det =
        ((l+1:ℕ):ℂ)^2*(crossoverRankOnePhysicalJacobian b:ℂ) *
        crossoverNormalBorderSign ((X × Fin l) ⊕ (X × Fin l)) (X ⊕ X) *
        (crossoverRankOneLocalBorder b y R a P Q).det := by
  intro e g h Y Θ K U D
  obtain ⟨Q₀,P₀,Q₁,hQ₀,hP₀,hQ₁,H⟩ := exists_crossoverRingPhysicalBorder g h Y
    (crossoverRankOnePhysicalFrame b) (crossoverRankOnePhysicalFrame_unit b)
    (sum_crossoverRankOnePhysicalFrame_gram b)
  let E : Fin 2 ≃ X ⊕ X := Fintype.equivOfCardEq (by simp)
  let P := P₀.submatrix (Equiv.refl S) E
  let Q := Q₁.submatrix E (Equiv.refl S)
  have hP : Pᴴ*P=1 := by
    simp only [P,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,hP₀,Matrix.submatrix_one_equiv]
  have hQ : Q*Qᴴ=1 := by
    simp only [Q,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,hQ₁,Matrix.submatrix_one_equiv]
  refine ⟨Q₀,P,Q,hQ₀,hP,hQ,?_⟩
  intro R a B
  have h := H (fun i ↦ crossoverRankOneScalarMatrix (R i)) a
  dsimp only at h
  rw [det_ginibreCycleInverseMassMean_crossoverRankOnePhysicalFrame,
    ← crossoverRankOneLocalGauged_eq_ring b y m hy] at h
  let T := crossoverRankOneLocalGauged b y R a
  let A₀ := Matrix.fromBlocks T P₀ Q₁ (0 : Matrix (X ⊕ X) (X ⊕ X) ℂ)
  have he : crossoverRankOneLocalBorder b y R a P Q =
      A₀.submatrix ((Equiv.refl S).sumCongr E) ((Equiv.refl S).sumCongr E) := by
    ext (i|i) (j|j) <;> rfl
  rw [he,Matrix.det_submatrix_equiv_self]
  simpa only [Fintype.card_prod,Fintype.card_fin,mul_one,crossoverRankOnePhysicalJacobian,A₀,T] using h

end NHBandPoisson
