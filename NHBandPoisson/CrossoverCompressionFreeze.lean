module

public import NHBandPoisson.CrossoverNormalCompressionExact
public import NHBandPoisson.CrossoverStateFeedbackPerturbation

/-! The normalized complex compression is stable under changing the
inverse background when the Hilbert--Schmidt and trace changes are small. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {F J : Type*} [Fintype F] [DecidableEq F] [Fintype J] [DecidableEq J]
local notation "I" => F⊕J
local notation "M" => Matrix I I ℂ
local notation "N" => Matrix (F⊕I) (F⊕I) ℂ
local notation "D" => Matrix I F ℂ
local notation "HS" => ginibreComplexFrobeniusSq

private theorem ginibreRectangularEnergy_l2_mul_le (A : M) (B : D) :
    ginibreRectangularEnergy (A*B)≤‖A‖^2*ginibreRectangularEnergy B := by
  unfold ginibreRectangularEnergy
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  let x : EuclideanSpace ℂ I := (EuclideanSpace.equiv I ℂ).symm (B.col j)
  have h := pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mulVec A x) 2
  rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq] at h
  exact h

private theorem ginibreRectangularEnergy_normalFrame (U : ComplexUnitary I) :
    ginibreRectangularEnergy (ginibreNormalFrame U)=(Fintype.card F:ℝ) := by
  let W := ginibreNormalFrame U
  have h : (Wᴴ*W).trace.re=ginibreRectangularEnergy W := by
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Complex.re_sum,Complex.star_def,Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re,
      ginibreRectangularEnergy]
  rw [← h,ginibreNormalFrame_adjoint_mul_self U]
  simp

set_option maxHeartbeats 2400000 in
theorem ginibreComplexFrobeniusSq_normalizedBorder_sub_le (A B E : M) (U : ComplexUnitary I) (ω : ℂ) :
    let X := ginibreNormalizedBorderMain A E (ginibreNormalFrame U) ω
    let Y := ginibreNormalizedBorderMain B E (ginibreNormalFrame U) ω
    HS (Y-X) ≤ ‖B⁻¹-A⁻¹‖^2*((Fintype.card F:ℝ)+‖ω‖^2*HS E) := by
  intro X Y
  let W := ginibreNormalFrame U
  let Δ := B⁻¹-A⁻¹
  have hDelta : Y-X=Matrix.fromBlocks (0:Matrix F F ℂ) (0:Matrix F I ℂ) (Δ*W) (ω • (Δ*E)) := by
    ext (i|i) (j|j) <;>
      simp only [Y,X,Δ,ginibreNormalizedBorderMain,Matrix.sub_apply,Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,sub_self,
        Matrix.sub_mul,smul_sub,Matrix.zero_apply,W]
  have hW := ginibreRectangularEnergy_l2_mul_le Δ W
  rw [ginibreRectangularEnergy_normalFrame] at hW
  have hE := ginibreComplexFrobeniusSq_mul_le Δ E
  rw [hDelta]
  change ginibreRectangularEnergy (Matrix.fromBlocks (0:Matrix F F ℂ) (0:Matrix F I ℂ) (Δ*W) (ω • (Δ*E)))≤_
  rw [ginibreRectangularEnergy_fromBlocks,ginibreRectangularEnergy_smul]
  simp only [ginibreRectangularEnergy,Matrix.zero_apply,norm_zero,zero_pow (by decide : (2:ℕ)≠0),
    Finset.sum_const_zero,zero_add]
  change ginibreRectangularEnergy (Δ*W)+‖ω‖^2*HS (Δ*E)≤_
  nlinarith only [hW,mul_le_mul_of_nonneg_left hE (sq_nonneg ‖ω‖)]

set_option maxHeartbeats 2700000 in
theorem norm_ginibreNormalizedCompression_sub_le (A B E : M)
    (U : ComplexUnitary I) (ω : ℂ) (hA : IsUnit A.det) (hB : IsUnit B.det)
    {K H : ℝ}
    (hTraceA : (ginibreNormalizedBorderMain A E (ginibreNormalFrame U) ω).trace.re≤K)
    (hTraceB : (ginibreNormalizedBorderMain B E (ginibreNormalFrame U) ω).trace.re≤K)
    (hEnergyA : HS (ginibreNormalizedBorderMain A E (ginibreNormalFrame U) ω)≤H)
    (hEnergyB : HS (ginibreNormalizedBorderMain B E (ginibreNormalFrame U) ω)≤H)
    (hTraceDiff : ‖ω*((B⁻¹-A⁻¹)*E).trace‖≤1) :
    let d (C : M) := ((U.valᴴ*(C+ω • E)*U.val).submatrix Sum.inr Sum.inr).det/C.det
    ‖d B-d A‖≤Real.exp (K+4*H+1)*
      (‖B⁻¹-A⁻¹‖*Real.sqrt ((Fintype.card F:ℝ)+‖ω‖^2*HS E))+
      (2*Real.exp (K+H/2))*‖ω*((B⁻¹-A⁻¹)*E).trace‖ := by
  intro d
  let X := ginibreNormalizedBorderMain A E (ginibreNormalFrame U) ω
  let Y := ginibreNormalizedBorderMain B E (ginibreNormalFrame U) ω
  let Δ := Y-X
  let eval (T : N) := ((1:N)+T).det
  have hTrace : Δ.trace=ω*((B⁻¹-A⁻¹)*E).trace := by
    simp only [Δ,Matrix.trace_sub,X,Y,trace_ginibreNormalizedBorderMain,Matrix.sub_mul,mul_sub]
    ring
  have hY : X+Δ=Y := by unfold Δ; abel
  have hChange : ‖eval Y-Complex.exp Δ.trace*eval X‖≤
      Real.exp (K+4*H+1)*(‖B⁻¹-A⁻¹‖*Real.sqrt ((Fintype.card F:ℝ)+‖ω‖^2*HS E)) := by
    have h := norm_det_one_add_sub_exp_trace_mul_le X Δ
    rw [add_assoc (1:N),hY] at h
    refine h.trans (mul_le_mul (Real.exp_le_exp.mpr ?_) ?_ (Real.sqrt_nonneg _) (Real.exp_nonneg _))
    · linarith only [hTraceB,hEnergyA,hEnergyB]
    · have hSq := ginibreComplexFrobeniusSq_normalizedBorder_sub_le A B E U ω
      calc
        _ ≤ Real.sqrt (‖B⁻¹-A⁻¹‖^2*((Fintype.card F:ℝ)+‖ω‖^2*HS E)) := Real.sqrt_le_sqrt hSq
        _ = _ := by rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)]
  have hSize : ‖eval X‖≤Real.exp (K+H/2) :=
    (norm_det_one_add_le_exp_ginibreTraceFrobenius X).trans
      (Real.exp_le_exp.mpr (by linarith only [hTraceA,hEnergyA]))
  have hSmall : ‖Δ.trace‖≤1 := hTrace ▸ hTraceDiff
  have hDifference : ‖(Complex.exp Δ.trace-1)*eval X‖≤
      (2*Real.exp (K+H/2))*‖Δ.trace‖ := by
    rw [norm_mul]
    exact (mul_le_mul (Complex.norm_exp_sub_one_le hSmall) hSize (norm_nonneg _) (by positivity)).trans_eq
      (by ring)
  unfold d
  rw [det_ginibreNormalCompression_div_eq_normalized_border _ _ _ _ hB,
    det_ginibreNormalCompression_div_eq_normalized_border _ _ _ _ hA,
    ← mul_sub,norm_mul,norm_ginibreNormalBorderSign,one_mul]
  change ‖eval Y-eval X‖≤_
  rw [show eval Y-eval X=(eval Y-Complex.exp Δ.trace*eval X)+(Complex.exp Δ.trace-1)*eval X by ring]
  exact (norm_add_le _ _).trans (add_le_add hChange (hTrace ▸ hDifference))

end NHBandPoisson
