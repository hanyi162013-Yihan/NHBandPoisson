module

public import NHBandPoisson.GinibreCycleNormalFrames
public import NHBandPoisson.GinibreSpecialPairedJacobi

/-! The cycle specialization of the scalar special determinant identity. -/

@[expose] public noncomputable section

open Matrix
open scoped Kronecker

namespace NHBandPoisson

variable {J : Type*} [Fintype J] [DecidableEq J]
local notation "A" l => ((J × Fin l) ⊕ J)
local notation "M" l => Matrix (A l) (A l) ℂ

theorem exists_ginibreCycleSpecialJacobi
    (l : ℕ) (H : Fin (l+1) → Matrix J J ℂ) (hH : ∀ s, IsUnit (H s).det)
    (hF : (∑ s, H s*(H s)ᴴ)=((l+1:ℕ):ℝ) • (1:Matrix J J ℂ))
    (B Θ K : M l) (a : ℂ) (hT : IsUnit (ginibreScalarAugmentedOperator B Θ K a).det) :
    let T := ginibreScalarAugmentedOperator B Θ K a
    let S := ginibreCycleFrameAdjoint l H
    let v : Matrix (A l) J ℂ := ginibreCycleNormalColumns l
    let D := S*ginibreFlavoredCycleDifference l*S⁻¹
    ∃ Q Y : Matrix (A l) (J × Fin l) ℂ, ∃ R : Matrix J J ℂ,
      Matrix.fromCols Q (S*v)∈Matrix.unitaryGroup (A l) ℂ ∧
      Matrix.fromCols Y (S⁻¹ᴴ*v*R)∈Matrix.unitaryGroup (A l) ℂ ∧
      let C := Matrix.fromBlocks (S*v) 0 0 (S⁻¹ᴴ*v*R)
      (ginibreSpecialSiteCompressed B Θ K D a Q).det =
        (((l+1:ℕ):ℂ)^(2*Fintype.card J) *
          ((((l+1:ℕ):ℝ)⁻¹:ℝ) • ∑ s, (H s*(H s)ᴴ)⁻¹).det) *
            (T.det*(Cᴴ*T⁻¹*C).det) := by
  let S := ginibreCycleFrameAdjoint l H
  let G : M l := ginibreFlavoredCycleDifference l
  let v : Matrix (A l) J ℂ := ginibreCycleNormalColumns l
  let D := S*G*S⁻¹
  let q : Matrix (A l) (J × Fin l) ℂ := ginibreCycleNonconstantColumns l
  let g := (1:Matrix J J ℂ) ⊗ₖ ginibreCycleDifferenceNonconstant l
  have hU : Matrix.fromCols q v∈Matrix.unitaryGroup (A l) ℂ := by
    rw [show Matrix.fromCols q v=ginibreFlavoredCycleFourier l from
      (ginibreCycleFourier_eq_fromCols (J:=J) l).symm]
    exact ginibreFlavoredCycleFourier_mem_unitary l
  have hG : (Matrix.fromCols q v)ᴴ*G*Matrix.fromCols q v=Matrix.fromBlocks g 0 0 0 := by
    rw [show Matrix.fromCols q v=ginibreFlavoredCycleFourier l from
      (ginibreCycleFourier_eq_fromCols (J:=J) l).symm]
    exact ginibreFlavoredCycleFourier_diagonalizes l
  have hv := (ginibreKernel_of_split_conjugate G g q v hU hG).2
  obtain ⟨Q,Y,R,hQ,hY⟩ := exists_ginibreCyclePairedNormalFrames l H hH hF
  let W := S⁻¹ᴴ*v*R
  have hWD : Wᴴ*D=0 := by
    simp only [W,D,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
    calc
      _ = Rᴴ*(vᴴ*(S⁻¹*S)*G)*S⁻¹ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [Matrix.nonsing_inv_mul _ (isUnit_det_ginibreCycleFrameAdjoint l H hH),
        Matrix.mul_one,hv,Matrix.mul_zero,Matrix.zero_mul]
  have hProj : Y*Yᴴ+W*Wᴴ=1 := by
    have h : Matrix.fromCols Y W*(Matrix.fromCols Y W)ᴴ=1 := Unitary.mul_star_self_of_mem hY
    rwa [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,
      Matrix.fromCols_mul_fromRows] at h
  have hRan : D*Q=Y*(Yᴴ*D*Q) := by
    calc
      _ = (Y*Yᴴ+W*Wᴴ)*D*Q := by rw [hProj,Matrix.one_mul]
      _ = _ := by rw [Matrix.add_mul,Matrix.mul_assoc W Wᴴ D,hWD,Matrix.mul_zero,add_zero]
                  simp only [Matrix.mul_assoc]
  refine ⟨Q,Y,R,hQ,hY,?_⟩
  dsimp only
  rw [det_ginibreSpecialSiteJacobi B Θ K D a Q Y (S*v) W hQ hY hRan hT,
    Complex.real_smul,Complex.ofReal_pow,ginibreCycleEdgeCompressionJacobian l H hH Q Y R hQ hY]

end NHBandPoisson
