module

public import NHBandPoisson.GinibreRingSpecialJacobi
public import NHBandPoisson.GinibreFlatScalarCalibration
public import NHBandPoisson.GinibreCycleJacobianStability

/-! The normalized scalar special determinant is exactly the product
of the normalized Jacobian, extensive determinant, and Jacobi border. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

private theorem ginibre_rightColumns_gram_of_unitary {I X : Type*} [Fintype I] [Fintype X]
    [DecidableEq I] [DecidableEq X]
    (A : Matrix (I⊕X) I ℂ) (B : Matrix (I⊕X) X ℂ)
    (h : Matrix.fromCols A B ∈ Matrix.unitaryGroup (I⊕X) ℂ) : Bᴴ*B=1 := by
  have hG : (Matrix.fromCols A B)ᴴ*Matrix.fromCols A B=1 := Unitary.star_mul_self_of_mem h
  rw [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,Matrix.fromRows_mul_fromCols] at hG
  have h₁ := congrArg Matrix.toBlocks₂₂ hG
  simpa only [Matrix.toBlocks_fromBlocks₂₂,← Matrix.fromBlocks_one,Matrix.toBlocks_fromBlocks₂₂] using h₁

variable {k l : ℕ}
local notation "F" => Fin k
local notation "P" => F×F
local notation "J" => Fin (l+1)
local notation "A" => (P×Fin l)⊕P
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F

set_option maxHeartbeats 5500000 in
theorem exists_ginibreRingScalarSpecial_normalized_factorization_with_complement
    (g h R : J → M) (Y : J → U) (a : ℂ) {δ : ℝ} (hδ : 0<δ) (ha : δ≤1-‖a‖^2)
    (H : J → Matrix P P ℂ) (hH : ∀ i, IsUnit (H i).det)
    (hF : (∑ i, H i*(H i)ᴴ)=((l+1:ℕ):ℝ) • (1:Matrix P P ℂ))
    (hT : IsUnit (ginibreRingGaugedAugmented g h R Y a).det) :
    let e := ginibreCycleModeToRingIndex l P
    let ee := Equiv.sumCongr e e
    let T := (ginibreRingUngaugedAugmented g h R Y a).submatrix ee ee
    let B := (ginibreRingFlavorDiagonal (fun i ↦ R i*(Y i).val)).submatrix e e
    let Θ := (ginibreRingThetaMatrix g h).submatrix e e
    let K := (ginibreRingFlavorBlocks (ginibreRingEdgeBlocks g h Y)).submatrix e e
    let S := ginibreCycleFrameAdjoint l H
    let D := S*ginibreFlavoredCycleDifference l*S⁻¹
    let V := ginibreCycleRawPairedNormals l H
    let d := Fintype.card P
    let b₀ := ((3/2:ℂ)*(((1-‖a‖^2:ℝ):ℂ)⁻¹))^d
    let A₀ := ginibreRingGaugedAugmentedFlat l k a
    ∃ Q : Matrix A (P×Fin l) ℂ, ∃ W : Matrix (P⊕P) (P⊕P) ℂ,
      Matrix.fromCols Q (S*ginibreCycleNormalColumns l)∈Matrix.unitaryGroup A ℂ ∧
      (V*W)ᴴ*(V*W)=1 ∧
      (ginibreSpecialSiteCompressed B Θ K D a Q).det/(ginibreTangentFourierDeterminant l (‖a‖^2):ℂ)^d=
        (ginibreCycleInverseMassMean l H).det*
          ((ginibreRingGaugedAugmented g h R Y a).det/A₀.det)*
          (((V*W)ᴴ*T⁻¹*(V*W)).det/b₀) := by
  intro e ee T B Θ K S D V d b₀ A₀
  have hTu : IsUnit (ginibreRingUngaugedAugmented g h R Y a).det := by
    rwa [← det_ginibreRingGaugedAugmented_eq_ungauged]
  obtain ⟨Q,Z,N,hQ,hZ,hEq⟩ := exists_ginibreRingScalarSpecialJacobi g h R Y a H hH hF hTu
  let v : Matrix A P ℂ := ginibreCycleNormalColumns l
  let W := Matrix.fromBlocks (1:Matrix P P ℂ) 0 0 N
  let C := Matrix.fromBlocks (S*v) 0 0 (S⁻¹ᴴ*v*N)
  have hC : V*W=C := by
    simp only [V,W,C,ginibreCycleRawPairedNormals,S,v,Matrix.fromBlocks_multiply,Matrix.mul_one,
      Matrix.mul_zero,Matrix.zero_mul,zero_add,add_zero]
  have hSite : (S*v)ᴴ*(S*v)=1 := ginibre_rightColumns_gram_of_unitary Q _ hQ
  have hEdge : (S⁻¹ᴴ*v*N)ᴴ*(S⁻¹ᴴ*v*N)=1 := ginibre_rightColumns_gram_of_unitary Z _ hZ
  have hG : Cᴴ*C=1 := by
    simp only [C,Matrix.fromBlocks_conjTranspose,Matrix.conjTranspose_zero,Matrix.fromBlocks_multiply,
      Matrix.mul_zero,Matrix.zero_mul,zero_add,add_zero,hSite,hEdge,Matrix.fromBlocks_one]
  refine ⟨Q,W,hQ,by rw [hC,hG],?_⟩
  rw [hC]
  have hA₀ : A₀.det≠0 :=
    ((isUnit_det_and_l2_norm_ginibreRingGaugedAugmentedFlat (l:=l) (k:=k) a hδ ha).1).ne_zero
  have hb₀ : b₀≠0 := by
    unfold b₀
    have hΔ : ((1-‖a‖^2:ℝ):ℂ)≠0 := Complex.ofReal_ne_zero.mpr (hδ.trans_le ha).ne'
    exact pow_ne_zero _ (mul_ne_zero (by norm_num) (inv_ne_zero hΔ))
  have hL : ((l+1:ℕ):ℂ)≠0 := by exact_mod_cast Nat.succ_ne_zero l
  have hCal := ginibreFlatScalarJacobi_calibration l k a (sub_pos.mp (hδ.trans_le ha))
  change ((l+1:ℕ):ℂ)^(2*d)*A₀.det*b₀=(ginibreTangentFourierDeterminant l (‖a‖^2):ℂ)^d at hCal
  rw [← hCal]
  change (ginibreSpecialSiteCompressed B Θ K D a Q).det/(((l+1:ℕ):ℂ)^(2*d)*A₀.det*b₀)=_
  rw [show (ginibreSpecialSiteCompressed B Θ K D a Q).det=
      (((l+1:ℕ):ℂ)^(2*d)*(ginibreCycleInverseMassMean l H).det)*
        ((ginibreRingGaugedAugmented g h R Y a).det*(Cᴴ*T⁻¹*C).det) from hEq]
  field_simp

theorem exists_ginibreRingScalarSpecial_normalized_factorization
    (g h R : J → M) (Y : J → U) (a : ℂ) {δ : ℝ} (hδ : 0<δ) (ha : δ≤1-‖a‖^2)
    (H : J → Matrix P P ℂ) (hH : ∀ i, IsUnit (H i).det)
    (hF : (∑ i, H i*(H i)ᴴ)=((l+1:ℕ):ℝ) • (1:Matrix P P ℂ))
    (hT : IsUnit (ginibreRingGaugedAugmented g h R Y a).det) :
    let e := ginibreCycleModeToRingIndex l P
    let ee := Equiv.sumCongr e e
    let T := (ginibreRingUngaugedAugmented g h R Y a).submatrix ee ee
    let B := (ginibreRingFlavorDiagonal (fun i ↦ R i*(Y i).val)).submatrix e e
    let Θ := (ginibreRingThetaMatrix g h).submatrix e e
    let K := (ginibreRingFlavorBlocks (ginibreRingEdgeBlocks g h Y)).submatrix e e
    let S := ginibreCycleFrameAdjoint l H
    let D := S*ginibreFlavoredCycleDifference l*S⁻¹
    let V := ginibreCycleRawPairedNormals l H
    let d := Fintype.card P
    let b₀ := ((3/2:ℂ)*(((1-‖a‖^2:ℝ):ℂ)⁻¹))^d
    let A₀ := ginibreRingGaugedAugmentedFlat l k a
    ∃ Q : Matrix A (P×Fin l) ℂ, ∃ W : Matrix (P⊕P) (P⊕P) ℂ,
      (V*W)ᴴ*(V*W)=1 ∧
      (ginibreSpecialSiteCompressed B Θ K D a Q).det/(ginibreTangentFourierDeterminant l (‖a‖^2):ℂ)^d=
        (ginibreCycleInverseMassMean l H).det*
          ((ginibreRingGaugedAugmented g h R Y a).det/A₀.det)*
          (((V*W)ᴴ*T⁻¹*(V*W)).det/b₀) := by
  intro e ee T B Θ K S D V d b₀ A₀
  obtain ⟨Q,W,_,hW,hEq⟩ := exists_ginibreRingScalarSpecial_normalized_factorization_with_complement
    g h R Y a hδ ha H hH hF hT
  exact ⟨Q,W,hW,hEq⟩

end NHBandPoisson
