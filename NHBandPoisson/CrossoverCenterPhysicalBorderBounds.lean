module

public import NHBandPoisson.CrossoverCenterPhysicalResponseFields
public import NHBandPoisson.CrossoverPhysicalIdealBounds
public import NHBandPoisson.GinibreCycleNormalStability

/-! Dimension-free bounds on the balanced change of basis and the
finite bordered kernels on a bounded physical tube. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Kronecker Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "P" => F×F
local notation "I" => J×P
local notation "N" => P⊕P
local notation "M" => Matrix F F ℂ
local notation "H" => Matrix P P ℂ
local notation "A" => Matrix (I⊕I) (I⊕I) ℂ
local notation "U" => ComplexUnitary F
local notation "X" => GinibreHermitianComponent (k+1)→RingIncrements (l+1)
local notation "HS" => ginibreComplexFrobeniusSq
local notation "RS" => crossoverRectangularFrobeniusSq

private theorem l2_norm_crossoverFrameDiagonal_le (f : J→H) {K : ℝ}
    (hK : 0≤K) (hf : ∀ i,‖f i‖≤K) :
    ‖crossoverFrameDiagonal f‖≤(Fintype.card P:ℝ)*K := by
  rw [crossoverFrameDiagonal,ginibreL2OperatorNorm_submatrix_equiv]
  exact l2_norm_ginibreCycleBlockDiagonal_le l f hK hf

private theorem l2_norm_crossoverFrameTwoBlocks_le (f g : J→H) {B C : ℝ}
    (hB : 0≤B) (hC : 0≤C) (hf : ∀ i,‖f i‖≤B) (hg : ∀ i,‖g i‖≤C) :
    ‖(Matrix.fromBlocks (crossoverFrameDiagonal f) 0 0 (crossoverFrameDiagonal g) : A)‖≤
      (Fintype.card P:ℝ)*(B+C) := by
  have h := l2_norm_ginibreFromBlocks_le (crossoverFrameDiagonal f) 0 0 (crossoverFrameDiagonal g)
  simp only [norm_zero,add_zero] at h
  exact h.trans ((add_le_add (l2_norm_crossoverFrameDiagonal_le f hB hf)
    (l2_norm_crossoverFrameDiagonal_le g hC hg)).trans_eq (by ring))

set_option maxHeartbeats 2600000 in
theorem l2_norm_crossoverPhysicalBalancedFrame_and_inverse_le
    (x : X) (y : J→U) {s : ℂ} (hs : s≠0) {K : ℝ} (hK : 0≤K)
    (hH : ∀ i,‖ginibreFramePhysicalPrefix x i‖≤K ∧ ‖(ginibreFramePhysicalPrefix x i)⁻¹‖≤K) :
    let T := crossoverPhysicalBalancedFrame (ginibreFramePhysicalPrefix x) y s
    ‖T‖≤(Fintype.card P:ℝ)*(K+‖s‖*K) ∧
      ‖T⁻¹‖≤(Fintype.card P:ℝ)*(K+‖s⁻¹‖*K) := by
  intro T
  let h := ginibreFramePhysicalPrefix x
  let A₀ i := crossoverPhysicalCausalTopFrame (h i)
  let B₀ i := crossoverPhysicalCausalBottomFrame (h i) (y i)
  have hA (i : J) : ‖A₀ i‖≤K :=
    (crossoverPhysicalFrameResponse_bounds h y 0 hK hH i i).1
  have hB (i : J) : ‖B₀ i‖≤K :=
    (crossoverPhysicalFrameResponse_bounds h y 0 hK hH i i).2.1
  have hAi (i : J) : ‖(A₀ i)⁻¹‖≤K := by
    unfold A₀ crossoverPhysicalCausalTopFrame
    rw [Matrix.inv_kronecker,inv_one,← Matrix.conjTranspose_nonsing_inv]
    exact (l2_norm_ginibreKronecker_one_le (h i)⁻¹ᴴ).trans
      (by rw [Matrix.l2_opNorm_conjTranspose]; exact (hH i).2)
  have hBi (i : J) : ‖(s • B₀ i)⁻¹‖≤‖s⁻¹‖*K := by
    have hDet : IsUnit (B₀ i).det := (Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.IsUnit.kronecker ((Matrix.isUnit_iff_isUnit_det _).mpr
        (Matrix.isUnit_nonsing_inv_det_iff.mpr (ginibreFramePhysicalPrefix_isUnit_det x i)))
        ((Matrix.isUnit_iff_isUnit_det _).mpr
          (Matrix.isUnit_det_of_right_inverse (complexUnitary_mul_conjTranspose (y i)))))
    let _ : Invertible s := invertibleOfNonzero hs
    rw [Matrix.inv_smul _ _ hDet,invOf_eq_inv,norm_smul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    unfold B₀ crossoverPhysicalCausalBottomFrame
    rw [Matrix.inv_kronecker,Matrix.nonsing_inv_nonsing_inv _ (ginibreFramePhysicalPrefix_isUnit_det x i),
      show (y i).val⁻¹=(y i).valᴴ from Matrix.inv_eq_right_inv (complexUnitary_mul_conjTranspose (y i))]
    exact (norm_crossoverPhysicalKronecker _ _).trans
      (by rw [Matrix.l2_opNorm_conjTranspose,CStarRing.norm_coe_unitary,mul_one]; exact (hH i).1)
  constructor
  · change ‖(Matrix.fromBlocks (crossoverFrameDiagonal A₀) 0 0
      (crossoverFrameDiagonal (fun i ↦ s • B₀ i)) : A)‖≤_
    exact l2_norm_crossoverFrameTwoBlocks_le _ _ hK (by positivity) hA fun i ↦ by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hB i) (norm_nonneg _)
  · rw [show T⁻¹= _ from crossoverPhysicalBalancedFrame_inverse h
      (ginibreFramePhysicalPrefix_isUnit_det x) y hs]
    exact l2_norm_crossoverFrameTwoBlocks_le _ _ hK (by positivity) hAi hBi

theorem crossoverRectangularFrobeniusSq_crossoverPhysicalGaugedNormals_le
    (x : X) (y : J→U) {K : ℝ} (hK : 0≤K)
    (hH : ∀ i,‖ginibreFramePhysicalPrefix x i‖≤K ∧ ‖(ginibreFramePhysicalPrefix x i)⁻¹‖≤K) :
    RS ((ginibreAugmentedLeftUnitary (ginibreRingSiteFlavorUnitary y)).val*crossoverPhysicalRawNormals x)≤
      (Fintype.card N:ℝ)^2*K^2 := by
  let c := ginibreRingFrameNormalScale l
  let h := ginibreFramePhysicalPrefix x
  let A₀ := crossoverBlockCausalOuterLeft (fun i ↦ crossoverPhysicalCausalTopFrame (h i))
  let B₀ := crossoverBlockCausalOuterLeft (fun i ↦ crossoverPhysicalCausalBottomFrame (h i) (y i))
  rw [crossoverPhysicalBalancedNormal_leftGauge]
  change RS (c • (Matrix.fromBlocks A₀ 0 0 B₀ : Matrix (I⊕I) N ℂ))≤_
  have hEnt (i : I⊕I) (j : N) :
      ‖(c • (Matrix.fromBlocks A₀ 0 0 B₀ : Matrix (I⊕I) N ℂ)) i j‖≤‖c‖*K := by
    rcases i with ⟨i,p⟩|⟨i,p⟩ <;> rcases j with j|j
    · simp only [Matrix.smul_apply,smul_eq_mul,norm_mul,Matrix.fromBlocks_apply₁₁,A₀,
        crossoverBlockCausalOuterLeft]
      exact mul_le_mul_of_nonneg_left ((norm_entry_le_ginibreL2OperatorNorm _ p j).trans
        (crossoverPhysicalFrameResponse_bounds h y 0 hK hH i i).1) (norm_nonneg _)
    · simp only [Matrix.smul_apply,Matrix.fromBlocks_apply₁₂,Matrix.zero_apply,smul_zero,norm_zero]
      positivity
    · simp only [Matrix.smul_apply,Matrix.fromBlocks_apply₂₁,Matrix.zero_apply,smul_zero,norm_zero]
      positivity
    · simp only [Matrix.smul_apply,smul_eq_mul,norm_mul,Matrix.fromBlocks_apply₂₂,B₀,
        crossoverBlockCausalOuterLeft]
      exact mul_le_mul_of_nonneg_left ((norm_entry_le_ginibreL2OperatorNorm _ p j).trans
        (crossoverPhysicalFrameResponse_bounds h y 0 hK hH i i).2.1) (norm_nonneg _)
  apply (crossoverRectangularFrobeniusSq_le_card_mul _ hEnt).trans_eq
  have hDim : (Fintype.card (I⊕I):ℝ)=(l+1:ℝ)*(Fintype.card N:ℝ) := by
    simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
    ring
  have hc : ‖c‖^2=(l+1:ℝ)⁻¹ := by
    rw [← norm_pow,ginibreRingFrameNormalScale_sq,Complex.norm_real,Real.norm_of_nonneg (by positivity),one_div]
  rw [hDim,mul_pow,hc]
  field_simp

theorem norm_crossoverPhysicalWeights_le (x : X) (y : J→U) {K : ℝ}
    (hH : ∀ i,‖ginibreFramePhysicalPrefix x i‖≤K ∧ ‖(ginibreFramePhysicalPrefix x i)⁻¹‖≤K)
    (i : J) :
    ‖crossoverPhysicalNormalWeight x y i‖≤K^2 ∧ ‖crossoverPhysicalInverseWeight x y i‖≤K^2 := by
  let h := ginibreFramePhysicalPrefix x i
  have hK : 0≤K := (norm_nonneg h).trans (hH i).1
  constructor
  · unfold crossoverPhysicalNormalWeight crossoverPositiveTensor
    change ‖(h*hᴴ) ⊗ₖ (y i).valᴴ‖≤_
    refine (norm_crossoverPhysicalKronecker _ _).trans ?_
    rw [Matrix.l2_opNorm_conjTranspose,CStarRing.norm_coe_unitary,mul_one]
    refine (norm_mul_le h hᴴ).trans ?_
    rw [Matrix.l2_opNorm_conjTranspose,pow_two]
    exact mul_le_mul (hH i).1 (hH i).1 (norm_nonneg _) hK
  · unfold crossoverPhysicalInverseWeight crossoverInverseTensor
    change ‖(h*hᴴ)⁻¹ ⊗ₖ (y i).val‖≤_
    refine (norm_crossoverPhysicalKronecker _ _).trans ?_
    rw [CStarRing.norm_coe_unitary,mul_one,Matrix.mul_inv_rev,← Matrix.conjTranspose_nonsing_inv]
    refine (norm_mul_le _ _).trans ?_
    rw [Matrix.l2_opNorm_conjTranspose,pow_two]
    exact mul_le_mul (hH i).2 (hH i).2 (norm_nonneg _) hK

set_option maxHeartbeats 4800000 in
theorem ginibreComplexFrobeniusSq_crossoverBalancedKernels_le
    (Z : H) (V T : J→H) (c : ℂ) {B C : ℝ} (hB : 0≤B) (hC : 0≤C)
    (hScale : (l+1:ℝ)*‖c‖≤C)
    (hV : ∀ i p q,‖(Zᴴ*V i) p q‖≤B) (hT : ∀ i p q,‖(Z*T i) p q‖≤B) :
    HS (crossoverBalancedCausalKernel Z V T c)≤(Fintype.card N:ℝ)^2*(C*B)^2 ∧
    HS (crossoverBalancedCutKernel Z V T c)≤(Fintype.card N:ℝ)^2*(C*B)^2 := by
  have hEnt₁ (i j : I) :
      ‖crossoverBlockCausalOuter (fun _ : J ↦ (1:H)) (fun t ↦ c • (Z*T t)) i j‖≤‖c‖*B := by
    simp only [crossoverBlockCausalOuter,Matrix.one_mul]
    split_ifs
    · rw [Matrix.smul_apply,smul_eq_mul,norm_mul]
      exact mul_le_mul_of_nonneg_left (hT j.1 i.2 j.2) (norm_nonneg _)
    · simp only [norm_zero]; positivity
  have hEnt₂ (i j : I) :
      ‖crossoverBlockCausalOuter (fun _ : J ↦ (1:H)) (fun t ↦ c • (Zᴴ*V t)) i j‖≤‖c‖*B := by
    simp only [crossoverBlockCausalOuter,Matrix.one_mul]
    split_ifs
    · rw [Matrix.smul_apply,smul_eq_mul,norm_mul]
      exact mul_le_mul_of_nonneg_left (hV j.1 i.2 j.2) (norm_nonneg _)
    · simp only [norm_zero]; positivity
  have hEnt₃ (i j : I) :
      ‖crossoverBlockAntiCausalOuter (fun _ : J ↦ (1:H)) (fun t ↦ c • (Zᴴ*V t)) i j‖≤‖c‖*B := by
    simp only [crossoverBlockAntiCausalOuter,Matrix.one_mul]
    split_ifs
    · rw [Matrix.smul_apply,smul_eq_mul,norm_mul]
      exact mul_le_mul_of_nonneg_left (hV j.1 i.2 j.2) (norm_nonneg _)
    · simp only [norm_zero]; positivity
  have hHS (K : A) (hK : ∀ i j,‖K i j‖≤‖c‖*B) :
      HS K≤(Fintype.card N:ℝ)^2*(C*B)^2 := by
    have h := crossoverRectangularFrobeniusSq_le_card_mul K hK
    have hDim : (Fintype.card (I⊕I):ℝ)=(l+1:ℝ)*(Fintype.card N:ℝ) := by
      simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
      ring
    refine h.trans ?_
    rw [hDim]
    calc
      _ = (Fintype.card N:ℝ)^2*((l+1:ℝ)*‖c‖*B)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hScale hB) 2) (sq_nonneg _)
  constructor
  · apply hHS
    intro i j
    rcases i with i|i <;> rcases j with j|j <;>
      simp only [crossoverBalancedCausalKernel,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,Matrix.zero_apply,norm_zero]
    · positivity
    · exact hEnt₁ i j
    · exact hEnt₂ i j
    · positivity
  · apply hHS
    intro i j
    rcases i with i|i <;> rcases j with j|j <;>
      simp only [crossoverBalancedCutKernel,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,Matrix.zero_apply,norm_zero,Matrix.neg_apply,norm_neg]
    · positivity
    · exact hEnt₁ i j
    · exact hEnt₃ i j
    · positivity

end NHBandPoisson
