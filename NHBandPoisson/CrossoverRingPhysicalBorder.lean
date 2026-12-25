module

public import NHBandPoisson.CrossoverPhysicalNormalBorder
public import NHBandPoisson.GinibreCycleEdgeCompressionRange
public import NHBandPoisson.GinibreRingSpecialJacobi
public import NHBandPoisson.GinibreCycleJacobianStability

/-! The physical site compression equals a gauged bordered
determinant times the exact cycle Jacobian, with frames fixed
before the radial variables are integrated. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l+1)
local notation "X" => (Fin k × Fin k)
local notation "I" => (J × X)
local notation "A" => ((X × Fin l) ⊕ X)
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "U" => ComplexUnitary (Fin k)

def crossoverRingUngaugedPhysicalNormals (H : J → Matrix X X ℂ) (N : Matrix X X ℂ) :
    Matrix (I ⊕ I) (X ⊕ X) ℂ :=
  let S := ginibreCycleFrameAdjoint l H
  let v : Matrix A X ℂ := ginibreCycleNormalColumns l
  let e := ginibreCycleModeToRingIndex l X
  (Matrix.fromBlocks (S*v) 0 0 (S⁻¹ᴴ*v*N)).submatrix (e.sumCongr e).symm id

set_option synthInstance.maxSize 256 in
set_option maxHeartbeats 1600000 in
theorem crossoverRingPhysicalBorder_of_frames (g h : J → M) (Y : J → U)
    (H : J → Matrix X X ℂ) (hH : ∀ i, IsUnit (H i).det)
    (Q₀ Z : Matrix A (X × Fin l) ℂ) (N : Matrix X X ℂ)
    (hQ₀ : Matrix.fromCols Q₀ (ginibreCycleFrameAdjoint l H*ginibreCycleNormalColumns l) ∈
      Matrix.unitaryGroup A ℂ)
    (hZ : Matrix.fromCols Z ((ginibreCycleFrameAdjoint l H)⁻¹ᴴ*ginibreCycleNormalColumns l*N) ∈
      Matrix.unitaryGroup A ℂ) :
    let e := ginibreCycleModeToRingIndex l X
    let Θ := (ginibreRingThetaMatrix g h).submatrix e e
    let K := (ginibreRingFlavorBlocks (ginibreRingEdgeBlocks g h Y)).submatrix e e
    let S := ginibreCycleFrameAdjoint l H
    let D := S*ginibreFlavoredCycleDifference l*S⁻¹
    let V := ginibreRingSiteFlavorUnitary Y
    let G := crossoverRingUngaugedPhysicalNormals H N
    let P := Matrix.fromBlocks (1 : Matrix I I ℂ) 0 0 V.val * G
    let Q := Gᴴ * Matrix.fromBlocks V.valᴴ 0 0 (1 : Matrix I I ℂ)
    Pᴴ*P=1 ∧ Q*Qᴴ=1 ∧
      ∀ (R : J → M) (a : ℂ),
      let B := (ginibreRingFlavorDiagonal (fun i ↦ R i*(Y i).val)).submatrix e e
      (ginibreSpecialSiteCompressed B Θ K D a Q₀).det =
        ((l+1:ℕ):ℂ)^(2*Fintype.card X)*(ginibreCycleInverseMassMean l H).det *
        crossoverNormalBorderSign ((X × Fin l) ⊕ (X × Fin l)) (X ⊕ X) *
        (Matrix.fromBlocks (ginibreRingGaugedAugmented g h R Y a) P Q
          (0 : Matrix (X ⊕ X) (X ⊕ X) ℂ)).det := by
  intro e Θ K S D V G₁ P₁ Q₁
  let ee := e.sumCongr e
  let V := ginibreRingSiteFlavorUnitary Y
  let L : Matrix (I ⊕ I) (I ⊕ I) ℂ := Matrix.fromBlocks (1 : Matrix I I ℂ) 0 0 V.val
  let U₁ : Matrix (I ⊕ I) (I ⊕ I) ℂ := Matrix.fromBlocks V.valᴴ 0 0 (1 : Matrix I I ℂ)
  let v : Matrix A X ℂ := ginibreCycleNormalColumns l
  let G : Matrix (A ⊕ A) (X ⊕ X) ℂ := Matrix.fromBlocks (S*v) 0 0 (S⁻¹ᴴ*v*N)
  let G' : Matrix (I ⊕ I) (X ⊕ X) ℂ := G.submatrix ee.symm id
  let P := L*G'
  let Q := G'ᴴ*U₁
  have hRan : D*Q₀=Z*(Zᴴ*D*Q₀) := ginibreCycleFrameDifference_range_compression l H hH Q₀ Z N hZ
  have hG := (det_crossoverPairedNormalBorder_compression (0 : Matrix (A ⊕ A) (A ⊕ A) ℂ)
    Q₀ Z (S*v) (S⁻¹ᴴ*v*N) hQ₀ hZ).1
  change Gᴴ*G=1 at hG
  have hG' : G'ᴴ*G'=1 := by
    simp only [G',Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,hG,Matrix.submatrix_id_id]
  have hV : V.valᴴ*V.val=1 := Unitary.star_mul_self_of_mem V.property
  have hL : Lᴴ*L=1 := by
    simp only [L,Matrix.fromBlocks_conjTranspose,Matrix.conjTranspose_one,Matrix.conjTranspose_zero,
      Matrix.fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,Matrix.one_mul,add_zero,zero_add,
      hV,Matrix.fromBlocks_one]
  have hU : U₁*U₁ᴴ=1 := by
    simp only [U₁,Matrix.fromBlocks_conjTranspose,Matrix.conjTranspose_one,Matrix.conjTranspose_zero,
      Matrix.conjTranspose_conjTranspose,Matrix.fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,
      Matrix.mul_one,add_zero,zero_add,hV,Matrix.fromBlocks_one]
  have hP : Pᴴ*P=1 := by
    unfold P
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Lᴴ L,hL,Matrix.one_mul,hG']
  have hQ : Q*Qᴴ=1 := by
    unfold Q
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,
      ← Matrix.mul_assoc U₁ U₁ᴴ,hU,Matrix.one_mul,hG']
  have hDet : L.det*U₁.det=1 := by
    simp only [L,U₁,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,mul_one,one_mul]
    rw [mul_comm,← Matrix.det_mul,hV,Matrix.det_one]
  have hJ := ginibreCycleEdgeCompressionJacobian l H hH Q₀ Z N hQ₀ hZ
  change (‖(Zᴴ*D*Q₀).det‖^2:ℂ)=((l+1:ℕ):ℂ)^(2*Fintype.card X)*(ginibreCycleInverseMassMean l H).det at hJ
  change Pᴴ*P=1 ∧ Q*Qᴴ=1 ∧ _
  refine ⟨hP,hQ,?_⟩
  intro R a B
  let T := ginibreRingUngaugedAugmented g h R Y a
  let T' := T.submatrix ee ee
  let T₁ := ginibreRingGaugedAugmented g h R Y a
  have ht : T'=ginibreScalarAugmentedOperator B Θ K a := by
    unfold T' T B Θ K ginibreRingUngaugedAugmented
    exact ginibreScalarAugmentedOperator_submatrix _ _ _ a e
  have ht₁ : T₁=L*T*U₁ := by
    unfold T₁ T L U₁
    rw [ginibreRingGaugedAugmented_eq,ginibreGaugedAugmentedOperator_eq]
    rfl
  have hTransform := det_crossoverBorder_transform L T U₁ G' G'ᴴ
  rw [← ht₁,hDet,one_mul] at hTransform
  let B₁ := Matrix.fromBlocks T G' G'ᴴ (0 : Matrix (X ⊕ X) (X ⊕ X) ℂ)
  have hReindex : Matrix.fromBlocks T' G Gᴴ (0 : Matrix (X ⊕ X) (X ⊕ X) ℂ) =
      B₁.submatrix (ee.sumCongr (Equiv.refl _)) (ee.sumCongr (Equiv.refl _)) := by
    ext (i|i) (j|j)
    · rfl
    · simp [B₁,G']
    · simp [B₁,G',Matrix.conjTranspose_apply]
    · rfl
  have hComp := (det_crossoverPairedNormalBorder_compression T' Q₀ Z (S*v) (S⁻¹ᴴ*v*N)
    hQ₀ hZ).2
  let F := Matrix.fromBlocks Q₀ 0 0 Z
  change (Fᴴ*T'*F).det = _ * (Matrix.fromBlocks T' G Gᴴ 0).det at hComp
  rw [hReindex,Matrix.det_submatrix_equiv_self (ee.sumCongr (Equiv.refl (X ⊕ X))) B₁,← hTransform] at hComp
  have hComp' : ginibreSpecialSiteEdgeCompressed B Θ K a Q₀ Z=Fᴴ*T'*F := by
    rw [ht]
    simp only [ginibreSpecialSiteEdgeCompressed,F,ginibreScalarAugmentedOperator,
      Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply,Matrix.conjTranspose_zero,
      Matrix.zero_mul,Matrix.mul_zero,Matrix.mul_smul,Matrix.smul_mul,smul_zero,zero_add,add_zero]
  rw [det_ginibreSpecialSiteCompressed B Θ K D a Q₀ Z hRan,hComp',hComp,
    Complex.real_smul,Complex.ofReal_pow,hJ]
  exact (mul_assoc _ _ _).symm

set_option synthInstance.maxSize 256 in
set_option maxHeartbeats 1600000 in
theorem exists_crossoverRingPhysicalBorder (g h : J → M) (Y : J → U)
    (H : J → Matrix X X ℂ) (hH : ∀ i, IsUnit (H i).det)
    (hF : (∑ i, H i*(H i)ᴴ)=((l+1:ℕ):ℝ) • (1:Matrix X X ℂ)) :
    let e := ginibreCycleModeToRingIndex l X
    let Θ := (ginibreRingThetaMatrix g h).submatrix e e
    let K := (ginibreRingFlavorBlocks (ginibreRingEdgeBlocks g h Y)).submatrix e e
    let S := ginibreCycleFrameAdjoint l H
    let D := S*ginibreFlavoredCycleDifference l*S⁻¹
    ∃ Q₀ : Matrix A (X × Fin l) ℂ, ∃ P : Matrix (I ⊕ I) (X ⊕ X) ℂ,
      ∃ Q : Matrix (X ⊕ X) (I ⊕ I) ℂ,
      Matrix.fromCols Q₀ (S*ginibreCycleNormalColumns l) ∈ Matrix.unitaryGroup A ℂ ∧
      Pᴴ*P=1 ∧ Q*Qᴴ=1 ∧
      ∀ (R : J → M) (a : ℂ),
      let B := (ginibreRingFlavorDiagonal (fun i ↦ R i*(Y i).val)).submatrix e e
      (ginibreSpecialSiteCompressed B Θ K D a Q₀).det =
        ((l+1:ℕ):ℂ)^(2*Fintype.card X)*(ginibreCycleInverseMassMean l H).det *
        crossoverNormalBorderSign ((X × Fin l) ⊕ (X × Fin l)) (X ⊕ X) *
        (Matrix.fromBlocks (ginibreRingGaugedAugmented g h R Y a) P Q
          (0 : Matrix (X ⊕ X) (X ⊕ X) ℂ)).det := by
  intro e Θ K S D
  obtain ⟨Q₀,Z,N,hQ₀,hZ⟩ := exists_ginibreCyclePairedNormalFrames l H hH hF
  have h := crossoverRingPhysicalBorder_of_frames g h Y H hH Q₀ Z N hQ₀ hZ
  exact ⟨Q₀,_,_,hQ₀,h⟩

end NHBandPoisson
