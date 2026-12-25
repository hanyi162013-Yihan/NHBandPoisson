module

public import NHBandPoisson.CrossoverCenterPhysicalAmbientResponse
public import NHBandPoisson.CrossoverCenterPhysicalNormalResponse
public import NHBandPoisson.CrossoverCenterAngularConjugationError

/-! Bounded physical frames with vanishing nearest-neighbor steps
supply the fixed-lag estimates for both flat responses. -/

@[expose] public noncomputable section

open Filter Matrix
open scoped Kronecker Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin (k+1)
local notation "P" => F×F
local notation "M" => Matrix F F ℂ
local notation "H" => Matrix P P ℂ
local notation "U" => ComplexUnitary F
local notation "J[" l "]" => Fin (l+1)

theorem norm_crossoverPhysicalKronecker (A B : M) : ‖A ⊗ₖ B‖≤‖A‖*‖B‖ := by
  have hLeft : ‖(1:M) ⊗ₖ B‖≤‖B‖ := by
    rw [← ginibreL2OperatorNorm_submatrix_equiv _ (Equiv.prodComm F F)]
    have hSwap : ((1:M) ⊗ₖ B).submatrix (Equiv.prodComm F F) (Equiv.prodComm F F) =
        B ⊗ₖ (1:M) := by
      ext i j
      change (1:M) i.2 j.2 * B i.1 j.1 = _
      rw [Matrix.kronecker_apply,mul_comm]
    rw [hSwap]
    exact l2_norm_ginibreKronecker_one_le B
  calc
    ‖A ⊗ₖ B‖=‖(A ⊗ₖ (1:M))*((1:M) ⊗ₖ B)‖ := by
      rw [← Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]
    _ ≤ ‖A ⊗ₖ (1:M)‖*‖(1:M) ⊗ₖ B‖ := norm_mul_le _ _
    _ ≤ _ := mul_le_mul (l2_norm_ginibreKronecker_one_le A) hLeft (norm_nonneg _) (norm_nonneg _)

private theorem norm_crossoverPhysicalKronecker_sub (A B C D : M) :
    ‖A ⊗ₖ B-C ⊗ₖ D‖≤‖A-C‖*‖B‖+‖C‖*‖B-D‖ := by
  have h : A ⊗ₖ B-C ⊗ₖ D=(A-C) ⊗ₖ B+C ⊗ₖ (B-D) := by
    ext i j
    simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.kroneckerMap_apply]
    ring
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add
    (norm_crossoverPhysicalKronecker _ _) (norm_crossoverPhysicalKronecker _ _))

private theorem norm_crossoverPhysical_mul_sub (A B C D : H) :
    ‖A*B-C*D‖≤‖A-C‖*‖B‖+‖C‖*‖B-D‖ := by
  rw [show A*B-C*D=(A-C)*B+C*(B-D) by noncomm_ring]
  exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))

private theorem norm_crossoverPhysicalInverse_sub {A B : M}
    (hA : IsUnit A.det) (hB : IsUnit B.det) {K : ℝ}
    (hAi : ‖A⁻¹‖≤K) (hBi : ‖B⁻¹‖≤K) :
    ‖A⁻¹-B⁻¹‖≤K^2*‖A-B‖ := by
  rw [Matrix.inv_sub_inv (iff_of_true ((Matrix.isUnit_iff_isUnit_det _).mpr hA)
    ((Matrix.isUnit_iff_isUnit_det _).mpr hB))]
  calc
    _ ≤ ‖A⁻¹‖*‖B-A‖*‖B⁻¹‖ := (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ K*‖B-A‖*K := by
      gcongr
      exact mul_nonneg ((norm_nonneg _).trans hAi) (norm_nonneg _)
    _ = _ := by rw [norm_sub_rev]; ring

set_option maxHeartbeats 4000000 in
theorem crossoverPhysicalFrameResponse_bounds (h : J[l]→M) (y : J[l]→U) (T : H)
    {K : ℝ} (hK : 0≤K) (hH : ∀ i,‖h i‖≤K ∧ ‖(h i)⁻¹‖≤K)
    (i j : J[l]) :
    ‖crossoverPhysicalCausalTopFrame (h i)‖≤K ∧
    ‖crossoverPhysicalCausalBottomFrame (h i) (y i)‖≤K ∧
    ‖crossoverPhysicalOrderedCausalUpper h T i j‖≤K^2*‖T‖ ∧
    ‖crossoverPhysicalOrderedCausalLower h y T i j‖≤K^2*‖T‖ := by
  let A (i : J[l]) := crossoverPhysicalCausalTopFrame (h i)
  have hA (i : J[l]) : ‖A i‖≤K := by
    exact (l2_norm_ginibreKronecker_one_le (h i)ᴴ).trans
      (by rw [Matrix.l2_opNorm_conjTranspose]; exact (hH i).1)
  have hAi (i : J[l]) : ‖(A i)⁻¹‖≤K := by
    unfold A crossoverPhysicalCausalTopFrame
    rw [Matrix.inv_kronecker,inv_one,← Matrix.conjTranspose_nonsing_inv]
    exact (l2_norm_ginibreKronecker_one_le (h i)⁻¹ᴴ).trans
      (by rw [Matrix.l2_opNorm_conjTranspose]; exact (hH i).2)
  have hY (i : J[l]) : ‖((1:M) ⊗ₖ (y i).val)‖≤1 := by
    exact (norm_crossoverPhysicalKronecker _ _).trans_eq
      (by rw [norm_one,CStarRing.norm_coe_unitary,one_mul])
  have hUp (i j : J[l]) : ‖crossoverPhysicalOrderedCausalUpper h T i j‖≤K^2*‖T‖ := calc
    ‖A i*T*(A j)⁻¹‖ ≤ ‖A i‖*‖T‖*‖(A j)⁻¹‖ := (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ K*‖T‖*K := mul_le_mul
      (mul_le_mul_of_nonneg_right (hA i) (norm_nonneg T)) (hAi j)
      (norm_nonneg _) (mul_nonneg hK (norm_nonneg _))
    _ = _ := by ring
  refine ⟨hA i,?_,hUp i j,?_⟩
  · change ‖(h i)⁻¹ ⊗ₖ (y i).val‖≤K
    exact (norm_crossoverPhysicalKronecker (h i)⁻¹ (y i).val).trans
      (by rw [CStarRing.norm_coe_unitary,mul_one]; exact (hH i).2)
  · let V (i : J[l]) := (1:M) ⊗ₖ (y i).val
    let R := -(crossoverPhysicalOrderedCausalUpper h T j i)ᴴ
    have hEq : (1:M) ⊗ₖ (y j).valᴴ=(V j)ᴴ := by
      dsimp only [V]
      rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one]
    unfold crossoverPhysicalOrderedCausalLower
    rw [hEq]
    change ‖V i*R*(V j)ᴴ‖≤_
    calc
      _ ≤ ‖V i‖*‖R‖*‖(V j)ᴴ‖ := (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1*(K^2*‖T‖)*1 := by
        rw [Matrix.l2_opNorm_conjTranspose,show ‖R‖=‖crossoverPhysicalOrderedCausalUpper h T j i‖ by
          dsimp only [R]
          rw [norm_neg,Matrix.l2_opNorm_conjTranspose]]
        exact mul_le_mul (mul_le_mul (hY i) (hUp j i) (norm_nonneg _) zero_le_one)
          (hY j) (norm_nonneg _) (by positivity)
      _ = _ := by ring

set_option maxHeartbeats 3700000 in
theorem crossoverPhysicalFrameResponse_row_difference (h : J[l]→M) (y : J[l]→U) (T : H)
    {K e : ℝ} (hK : 0≤K) (he : 0≤e)
    (hH : ∀ i,‖h i‖≤K ∧ ‖(h i)⁻¹‖≤K) (hu : ∀ i,IsUnit (h i).det)
    (s i j : J[l]) (hStep : ‖h s-h i‖≤e) (hYStep : ‖(y s).val-(y i).val‖≤e) :
    ‖crossoverPhysicalCausalTopFrame (h s)-crossoverPhysicalCausalTopFrame (h i)‖≤e ∧
    ‖crossoverPhysicalCausalBottomFrame (h s) (y s)-crossoverPhysicalCausalBottomFrame (h i) (y i)‖≤
      (K^2+K)*e ∧
    ‖crossoverPhysicalOrderedCausalUpper h T s j-crossoverPhysicalOrderedCausalUpper h T i j‖≤
      (K*‖T‖)*e ∧
    ‖crossoverPhysicalOrderedCausalLower h y T s j-crossoverPhysicalOrderedCausalLower h y T i j‖≤
      ((K^2+K^3)*‖T‖)*e := by
  let A (i : J[l]) := crossoverPhysicalCausalTopFrame (h i)
  let Y (i : J[l]) := (1:M) ⊗ₖ (y i).val
  let C := crossoverPhysicalOrderedCausalUpper h T
  have hA (i : J[l]) : ‖A i‖≤K := (crossoverPhysicalFrameResponse_bounds h y T hK hH i j).1
  have hAi (i : J[l]) : ‖(A i)⁻¹‖≤K := by
    unfold A crossoverPhysicalCausalTopFrame
    rw [Matrix.inv_kronecker,inv_one,← Matrix.conjTranspose_nonsing_inv]
    exact (l2_norm_ginibreKronecker_one_le (h i)⁻¹ᴴ).trans
      (by rw [Matrix.l2_opNorm_conjTranspose]; exact (hH i).2)
  have hY (i : J[l]) : ‖Y i‖≤1 := by
    exact (norm_crossoverPhysicalKronecker _ _).trans_eq
      (by rw [norm_one,CStarRing.norm_coe_unitary,one_mul])
  have hdY : ‖Y s-Y i‖≤e := by
    refine (norm_crossoverPhysicalKronecker_sub _ _ _ _).trans ?_
    simpa only [sub_self,norm_zero,zero_mul,zero_add,norm_one,one_mul] using hYStep
  have hdA : ‖A s-A i‖≤e := by
    refine (norm_crossoverPhysicalKronecker_sub _ _ _ _).trans ?_
    rw [← Matrix.conjTranspose_sub,Matrix.l2_opNorm_conjTranspose]
    simpa only [sub_self,norm_zero,mul_zero,add_zero,norm_one,mul_one] using hStep
  have hdHinv : ‖(h s)⁻¹-(h i)⁻¹‖≤K^2*e :=
    (norm_crossoverPhysicalInverse_sub (hu s) (hu i) (hH s).2 (hH i).2).trans
      (mul_le_mul_of_nonneg_left hStep (sq_nonneg _))
  have hdAinv : ‖(A s)⁻¹-(A i)⁻¹‖≤K^2*e := by
    unfold A crossoverPhysicalCausalTopFrame
    simp only [Matrix.inv_kronecker,inv_one,← Matrix.conjTranspose_nonsing_inv]
    refine (norm_crossoverPhysicalKronecker_sub _ _ _ _).trans ?_
    rw [← Matrix.conjTranspose_sub,Matrix.l2_opNorm_conjTranspose]
    simpa only [sub_self,norm_zero,mul_zero,add_zero,norm_one,mul_one] using hdHinv
  have hdC : ‖C j s-C j i‖≤(K^3*‖T‖)*e := by
    change ‖A j*T*(A s)⁻¹-A j*T*(A i)⁻¹‖≤_
    rw [← Matrix.mul_sub]
    calc
      _ ≤ ‖A j‖*‖T‖*‖(A s)⁻¹-(A i)⁻¹‖ := (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ K*‖T‖*(K^2*e) := by gcongr; exact hA j
      _ = _ := by ring
  refine ⟨hdA,?_,?_,?_⟩
  · refine (norm_crossoverPhysicalKronecker_sub _ _ _ _).trans ?_
    rw [CStarRing.norm_coe_unitary,mul_one]
    calc
      _ ≤ K^2*e+K*e := add_le_add hdHinv
        (mul_le_mul (hH i).2 hYStep (norm_nonneg _) hK)
      _ = _ := by ring
  · change ‖A s*T*(A j)⁻¹-A i*T*(A j)⁻¹‖≤_
    rw [← Matrix.sub_mul,← Matrix.sub_mul]
    calc
      _ ≤ ‖A s-A i‖*‖T‖*‖(A j)⁻¹‖ := (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ e*‖T‖*K := by gcongr; exact hAi _
      _ = _ := by ring
  · have hEq : (1:M) ⊗ₖ (y j).valᴴ=(Y j)ᴴ := by
      dsimp only [Y]
      rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one]
    unfold crossoverPhysicalOrderedCausalLower
    rw [hEq]
    change ‖Y s*(-(C j s)ᴴ)*(Y j)ᴴ-Y i*(-(C j i)ᴴ)*(Y j)ᴴ‖≤_
    rw [← Matrix.sub_mul]
    calc
      _ ≤ ‖Y s*(-(C j s)ᴴ)-Y i*(-(C j i)ᴴ)‖*‖(Y j)ᴴ‖ := norm_mul_le _ _
      _ ≤ (‖Y s-Y i‖*‖C j s‖+‖Y i‖*‖C j s-C j i‖)*‖Y j‖ := by
        rw [Matrix.l2_opNorm_conjTranspose]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        refine (norm_crossoverPhysical_mul_sub _ _ _ _).trans_eq ?_
        rw [norm_neg,Matrix.l2_opNorm_conjTranspose,neg_sub_neg,
          ← Matrix.conjTranspose_sub,Matrix.l2_opNorm_conjTranspose,norm_sub_rev (C j i) (C j s)]
      _ ≤ (e*(K^2*‖T‖)+1*((K^3*‖T‖)*e))*1 := by
        have hC : ‖C j s‖≤K^2*‖T‖ :=
          (crossoverPhysicalFrameResponse_bounds h y T hK hH j s).2.2.1
        exact mul_le_mul (add_le_add
          (mul_le_mul hdY hC (norm_nonneg _) he) (mul_le_mul (hY i) hdC (norm_nonneg _) zero_le_one))
          (hY j) (by positivity) (by positivity)
      _ = _ := by ring

end NHBandPoisson
