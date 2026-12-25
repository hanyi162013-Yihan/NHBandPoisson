module

public import NHBandPoisson.CrossoverCompressionStateSpace

/-! Scaling the state rows and columns charges exceptional transitions
polynomially in their size while leaving the physical trace unchanged. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem norm_det_one_add_state_feedback_le_scaled
    (X : Matrix I I ℂ) (B : Matrix I J ℂ) (C : Matrix J I ℂ)
    (M : Matrix J J ℂ) (S : Matrix J I ℂ) (hM : M.det=1) (hMS : M*S=C)
    (U V : Matrix J J ℂ) (hV : IsUnit V.det) :
    let N := U*M*V
    ‖U.det‖*‖V.det‖ * ‖((1:Matrix I I ℂ)+X+B*S).det‖ ≤
      Real.exp (X.trace.re+(N-1).trace.re+
        (ginibreComplexFrobeniusSq X+ginibreRectangularEnergy (B*V)+
          ginibreRectangularEnergy (U*C)+ginibreComplexFrobeniusSq (N-1))/2) := by
  intro N
  let T := V⁻¹*S
  have hNT : N*T=U*C := by
    unfold N T
    rw [Matrix.mul_assoc (U*M) V,← Matrix.mul_assoc V V⁻¹ S,V.mul_nonsing_inv hV,Matrix.one_mul,Matrix.mul_assoc,hMS]
  have hBT : (B*V)*T=B*S := by
    unfold T
    rw [Matrix.mul_assoc B V,← Matrix.mul_assoc V V⁻¹ S,V.mul_nonsing_inv hV,Matrix.one_mul]
  have hN : ‖N.det‖=‖U.det‖*‖V.det‖ := by
    simp only [N,Matrix.det_mul,hM,mul_one,norm_mul]
  simpa only [hN,hBT] using norm_det_mul_one_add_state_feedback_le X (B*V) (U*C) N T hNT

theorem norm_det_ginibreCompression_le_scaled_state_feedback
    {F K T : Type*} [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]
    [Fintype T] [DecidableEq T]
    (A E₀ E₁ : Matrix I I ℂ) (Y : ComplexUnitary I) (e : F⊕K≃I) (ω : ℂ)
    (B : Matrix I T ℂ) (C S : Matrix T I ℂ) (M : Matrix T T ℂ)
    (hA : IsUnit A.det) (hM : M.det=1) (hMS : M*S=C)
    (hE : ω • E₁=B*S)
    (U V : Matrix T T ℂ) (hV : IsUnit V.det) :
    let N := U*M*V
    ‖U.det‖*‖V.det‖ * ‖((Y.valᴴ*(A+ω • (E₀+E₁))*Y.val).submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)).det‖ ≤
      ‖A.det‖*Real.exp (‖ω‖*‖(A⁻¹*E₀).trace‖+(N-1).trace.re+
        ((2+‖A⁻¹‖^2)*(Fintype.card F:ℝ)+
          ‖ω‖^2*‖A⁻¹‖^2*ginibreComplexFrobeniusSq E₀+
          ‖A⁻¹‖^2*ginibreRectangularEnergy (B*V)+ginibreRectangularEnergy (U*C)+
          ginibreComplexFrobeniusSq (N-1))/2) := by
  intro N
  let S₀ := V⁻¹*S
  have hVS : V*S₀=S := by
    rw [show S₀=V⁻¹*S from rfl,← Matrix.mul_assoc,V.mul_nonsing_inv hV,Matrix.one_mul]
  have hNS : N*S₀=U*C := by
    rw [show N=U*M*V from rfl,Matrix.mul_assoc (U*M) V,hVS,Matrix.mul_assoc U M,hMS]
  have hE₀ : ω • E₁=(B*V)*S₀ := by rw [Matrix.mul_assoc B V,hVS,hE]
  have hN : ‖N.det‖=‖U.det‖*‖V.det‖ := by
    simp only [N,Matrix.det_mul,hM,mul_one,norm_mul]
  simpa only [hN] using
    norm_det_ginibreCompression_mul_state_det_le A E₀ E₁ Y e ω (B*V) (U*C) S₀ N hA hNS hE₀

set_option maxHeartbeats 2500000 in
theorem trace_and_frobenius_ginibreStateScaling
    (Q : Matrix J J ℂ) (hQ : ∀ i, Q i i=0) (u v : J → ℝ)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1) :
    let U := Matrix.diagonal (fun i => (u i:ℂ))
    let V := Matrix.diagonal (fun i => (v i:ℂ))
    let N := U*(1-Q)*V-1
    N.trace.re ≤ 0 ∧
      ginibreComplexFrobeniusSq N ≤
        ((Finset.univ.filter (fun i => u i*v i ≠ 1)).card:ℝ) +
          ginibreComplexFrobeniusSq (U*Q*V) := by
  intro U V N
  have hMul (i : J) : u i*v i ≤ 1 :=
    (mul_le_mul_of_nonneg_right (hu i).2 (hv i).1).trans (by simpa only [one_mul] using (hv i).2)
  have hNdiag (i : J) : N i i = ((u i*v i-1:ℝ):ℂ) := by
    simp [N,U,V,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.sub_apply,hQ i]
  have hTdiag (i : J) : (U*Q*V) i i = 0 := by
    simp [U,V,Matrix.mul_diagonal,Matrix.diagonal_mul,hQ i]
  have hNoff {i j : J} (h : i ≠ j) : N i j = -(U*Q*V) i j := by
    simp [N,U,V,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.sub_apply,Matrix.one_apply_ne h]
  constructor
  · rw [Matrix.trace,Complex.re_sum]
    exact Finset.sum_nonpos (fun i _ => by
      rw [Matrix.diag_apply,hNdiag,Complex.ofReal_re]
      exact sub_nonpos.mpr (hMul i))
  · change ginibreRectangularEnergy N ≤ _ + ginibreRectangularEnergy (U*Q*V)
    unfold ginibreRectangularEnergy
    have hEntry (i j : J) : ‖N i j‖^2 ≤
        (if i=j ∧ u i*v i ≠ 1 then 1 else 0) + ‖(U*Q*V) i j‖^2 := by
      by_cases hij : i=j
      · subst j
        rw [hNdiag,hTdiag,norm_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0),add_zero]
        by_cases ht : u i*v i=1
        · simp [ht]
        · rw [ite_eq_left ⟨rfl,ht⟩,Complex.norm_real,Real.norm_eq_abs,sq_abs]
          have hp : 0 ≤ u i*v i := mul_nonneg (hu i).1 (hv i).1
          nlinarith only [hp, hMul i, mul_nonneg hp (sub_nonneg.mpr (hMul i))]
      · rw [ite_eq_right (fun h => hij h.1),zero_add,hNoff hij,norm_neg]
    refine (Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun i _ => hEntry i j))).trans_eq ?_
    simp only [Finset.sum_add_distrib]
    congr 1
    classical
    have hSum (j : J) : (∑ i : J, (if i=j ∧ u i*v i ≠ 1 then 1 else 0 : ℝ)) =
        if u j*v j ≠ 1 then 1 else 0 := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hi
        simp [hi]
      · simp
    simp only [hSum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

end NHBandPoisson
