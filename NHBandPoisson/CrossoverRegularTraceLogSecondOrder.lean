module

public import NHBandPoisson.GinibreExtensiveDeterminantBound
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The regular determinant admits a second-order trace expansion
with a cubic error controlled by the operator and Frobenius norms. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator Interval

namespace NHBandPoisson

variable {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
local notation "M" => Matrix J J ℂ
local notation "HS" => ginibreComplexFrobeniusSq

theorem norm_ginibreAffineDetLog_quadratic_error_le (E : M) (hE : ‖E‖≤1/2) :
    ‖ginibreAffineDetLog E-(E.trace-(E*E).trace/2)‖ ≤ 2*‖E‖*HS E := by
  let A (t : ℝ) := (1:M)+(t:ℂ) • E
  let g (t : ℝ) := ((A t)⁻¹*E).trace
  let p (t : ℝ) := E.trace-(t:ℂ)*(E*E).trace
  have hInv (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : IsUnit (A t).det ∧ ‖(A t)⁻¹‖≤2 := by
    have hN : ‖(t:ℂ) • E‖≤1/2 := by
      rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hE
    have hOne : (1:M)⁻¹=1 := Matrix.inv_eq_right_inv (one_mul _)
    have hSmall : ‖(1:M)⁻¹‖*‖A t-1‖≤1/2 := by
      simpa only [A,hOne,norm_one,one_mul,add_sub_cancel_left] using hN
    simpa only [hOne,norm_one,mul_one,show (1-(1/2:ℝ))⁻¹=2 by norm_num] using
      isUnit_det_ginibrePerturbed_and_inverse_le (1:M) (A t) (by simp) (by norm_num) hSmall
  have hA : Continuous A := by unfold A; fun_prop
  have hg (t : ℝ) : g t=((A t).det)⁻¹*((A t).adjugate*E).trace := by
    unfold g
    rw [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul]
  have hAdj : Continuous (fun t ↦ ((A t).adjugate*E).trace) :=
    (hA.matrix_adjugate.mul continuous_const).matrix_trace
  have hgc : ContinuousOn g (uIcc (0:ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    intro t ht
    rw [funext hg]
    exact ((hA.matrix_det.continuousAt.inv₀ (hInv t ht).1.ne_zero).mul hAdj.continuousAt).continuousWithinAt
  have hp : Continuous p := by unfold p; fun_prop
  have hP : (∫ t in (0:ℝ)..1, p t) = E.trace-(E*E).trace/2 := by
    have ht : Continuous (fun t : ℝ ↦ (t:ℂ)*(E*E).trace) := by fun_prop
    have hi : (∫ t in (0:ℝ)..1, (t:ℂ))=(1/2:ℂ) := by
      rw [intervalIntegral.integral_ofReal]
      norm_num [integral_id]
    unfold p
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 1) (ht.intervalIntegrable 0 1),
      intervalIntegral.integral_const,intervalIntegral.integral_mul_const,hi]
    norm_num
    ring
  have hBound (t : ℝ) (ht : t∈Ι (0:ℝ) 1) : ‖g t-p t‖≤2*‖E‖*HS E := by
    rw [uIoc_of_le zero_le_one] at ht
    have htt : t∈Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2⟩
    let T := (A t)⁻¹*E
    have hOne : T+(t:ℂ) • (T*E)=E := by
      have h := congrArg (fun U : M ↦ U*E) (Matrix.nonsing_inv_mul (A t) (hInv t htt).1)
      simpa only [A,T,Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,Matrix.add_mul,
        Matrix.smul_mul,Matrix.one_mul] using h
    have hSub : T-E=-(t:ℂ) • (T*E) := by
      calc
        T-E = T-(T+(t:ℂ) • (T*E)) := by rw [hOne]
        _ = _ := by rw [neg_smul]; abel
    have hSecond : T-(E-(t:ℂ) • (E*E)) = (t:ℂ)^2 • (T*E*E) := by
      calc
        _ = (T-E)+(t:ℂ) • (E*E) := by abel
        _ = (t:ℂ) • ((E-T)*E) := by rw [hSub,neg_smul,Matrix.sub_mul,smul_sub]; abel
        _ = _ := by rw [← neg_sub,hSub,neg_smul,neg_neg,Matrix.smul_mul,smul_smul,pow_two]
    have hNorm : ‖T‖≤2*‖E‖ :=
      (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (hInv t htt).2 (norm_nonneg _))
    change ‖T.trace-(E.trace-(t:ℂ)*(E*E).trace)‖≤_
    rw [← smul_eq_mul,← Matrix.trace_smul,← Matrix.trace_sub,← Matrix.trace_sub,hSecond,
      Matrix.trace_smul,smul_eq_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg htt.1]
    refine (mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ htt.1 htt.2)).trans ?_
    exact (norm_trace_ginibreComplexFrobeniusSq_bound T E).trans
      (mul_le_mul_of_nonneg_right hNorm (ginibreComplexFrobeniusSq_nonneg E))
  have hErr := intervalIntegral.norm_integral_le_of_norm_le_const hBound
  change ‖(∫ t in (0:ℝ)..1, g t)-(E.trace-(E*E).trace/2)‖≤_
  rw [← hP,← intervalIntegral.integral_sub hgc.intervalIntegrable (hp.intervalIntegrable 0 1)]
  simpa only [sub_zero,abs_one,mul_one] using hErr

theorem exists_crossoverRegularDeterminant_quadratic_expansion (A B : M) (hA : IsUnit A.det)
    (hSmall : ‖A⁻¹*B‖≤1/2) :
    let E := A⁻¹*B
    ∃ z : ℂ, (A+B).det=A.det*Complex.exp z ∧
      ‖z-(E.trace-(E*E).trace/2)‖≤2*‖E‖*HS E := by
  intro E
  refine ⟨ginibreAffineDetLog E,?_,norm_ginibreAffineDetLog_quadratic_error_le E hSmall⟩
  have hFactor : A*((1:M)+E)=A+B := by
    unfold E
    rw [Matrix.mul_add,Matrix.mul_one,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hA,Matrix.one_mul]
  rw [← hFactor,Matrix.det_mul,(exp_and_norm_ginibreAffineDetLog E hSmall).1]

theorem norm_trace_crossoverRegularProduct_le (A B : M) :
    ‖(A*B).trace‖≤Real.sqrt (HS A)*Real.sqrt (HS B) := by
  have h := sq_norm_trace_mul_le_ginibreComplexFrobeniusSq A B
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  simpa only [mul_pow,Real.sq_sqrt (ginibreComplexFrobeniusSq_nonneg _)] using h

theorem exists_crossoverRegularDeterminant_split_quadratic_expansion
    (A B C R : M) (hA : IsUnit A.det) (hSmall : ‖A⁻¹*(B+C+R)‖≤1/2) :
    let E := A⁻¹*(B+C+R)
    let X := A⁻¹*B
    let Y := A⁻¹*(C+R)
    ∃ z : ℂ, (A+B+C+R).det=A.det*Complex.exp z ∧
      ‖z-((A⁻¹*(B+C)).trace-(X*X).trace/2)‖ ≤
        2*‖E‖*HS E + ‖A⁻¹‖*(∑ j, ∑ i, ‖R i j‖) +
          (Real.sqrt (HS Y)*(Real.sqrt (HS E)+Real.sqrt (HS X)))/2 := by
  intro E X Y
  obtain ⟨z,hDet,hz⟩ := exists_crossoverRegularDeterminant_quadratic_expansion A (B+C+R) hA hSmall
  refine ⟨z,by simpa only [add_assoc] using hDet,?_⟩
  have hE : E=X+Y := by unfold E X Y; simp only [Matrix.mul_add]; abel
  have hTrace : E.trace-(A⁻¹*(B+C)).trace=(A⁻¹*R).trace := by
    unfold E
    rw [Matrix.mul_add,Matrix.trace_add,add_sub_cancel_left]
  have hSq : E*E-X*X=Y*E+X*Y := by
    rw [hE]
    simp only [Matrix.add_mul,Matrix.mul_add]
    abel
  have hT : ‖(E*E).trace-(X*X).trace‖ ≤
      Real.sqrt (HS Y)*(Real.sqrt (HS E)+Real.sqrt (HS X)) := by
    rw [← Matrix.trace_sub,hSq,Matrix.trace_add]
    exact ((norm_add_le _ _).trans (add_le_add (norm_trace_crossoverRegularProduct_le Y E)
      (norm_trace_crossoverRegularProduct_le X Y))).trans_eq (by ring)
  have hSplit : z-((A⁻¹*(B+C)).trace-(X*X).trace/2) =
      (z-(E.trace-(E*E).trace/2))+(A⁻¹*R).trace-((E*E).trace-(X*X).trace)/2 := by
    rw [← hTrace]
    ring
  rw [hSplit]
  calc
    _ ≤ ‖z-(E.trace-(E*E).trace/2)‖+‖(A⁻¹*R).trace‖+‖((E*E).trace-(X*X).trace)/2‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := by
      rw [norm_div,Complex.norm_ofNat]
      exact add_le_add (add_le_add hz (norm_trace_mul_le_ginibreEntrySum A⁻¹ R))
        (div_le_div_of_nonneg_right hT (by norm_num))

end NHBandPoisson
