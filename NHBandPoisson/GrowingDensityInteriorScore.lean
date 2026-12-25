module

public import NHBandPoisson.ScoreLinearization
public import NHBandPoisson.GrowingDensityHessianGreen

/-! The first two directional derivatives of the homogeneous interior
score at the flat path. -/

@[expose] public noncomputable section

namespace NHBandPoisson

theorem hasDerivAt_growingDensityInteriorScore_flat (q : ℝ) (x : ℤ→ℝ) (j : ℤ) :
    HasDerivAt (fun t ↦ localScore q (t*x (j-1)) (t*x j) (t*x (j+1)))
      (growingDensityHessian q x j) 0 := by
  convert hasDerivAt_localScoreAlong_zero q (x (j-1)) (x j) (x (j+1)) using 1
  unfold growingDensityHessian
  ring

private theorem hasDerivAt_deriv_bondResponse_flat (q a b : ℝ) :
    HasDerivAt (deriv (fun t ↦ bondResponse q (Real.exp (t*a)) (Real.exp (t*b))))
      ((1-q)*a^2/3+(4*q-2)*a*(a+b)/9+(2-6*q)*(a+b)^2/27+
        (2*q-1)*(a^2+b^2)/9) 0 := by
  let E (t : ℝ) := Real.exp (t*a)
  let F (t : ℝ) := Real.exp (t*b)
  let D (t : ℝ) := 1+E t+F t
  let D₁ (t : ℝ) := a*E t+b*F t
  let D₂ (t : ℝ) := a^2*E t+b^2*F t
  let P (t : ℝ) := (D t)⁻¹
  let P₁ (t : ℝ) := -(D₁ t)*(P t)^2
  let P₂ (t : ℝ) := -(D₂ t)*(P t)^2-D₁ t*(2*P t*P₁ t)
  let C (t : ℝ) := P t-3*q*(P t)^2
  let C₁ (t : ℝ) := P₁ t-3*q*(2*P t*P₁ t)
  let C₂ (t : ℝ) := P₂ t-3*q*(2*P₁ t*P₁ t+2*P t*P₂ t)
  let G (t : ℝ) := E t*C t
  let G₁ (t : ℝ) := (a*E t)*C t+E t*C₁ t
  let G₂ (t : ℝ) := (a^2*E t)*C t+(a*E t)*C₁ t+(a*E t)*C₁ t+E t*C₂ t
  have hE (t : ℝ) : HasDerivAt E (a*E t) t := by
    simpa only [E,id_eq,one_mul,mul_one,mul_comm] using ((hasDerivAt_id t).mul_const a).exp
  have hF (t : ℝ) : HasDerivAt F (b*F t) t := by
    simpa only [F,id_eq,one_mul,mul_one,mul_comm] using ((hasDerivAt_id t).mul_const b).exp
  have hD (t : ℝ) : HasDerivAt D (D₁ t) t := ((hE t).const_add 1).add (hF t)
  have hD₁ (t : ℝ) : HasDerivAt D₁ (D₂ t) t := by
    convert ((hE t).const_mul a).add ((hF t).const_mul b) using 1
    simp only [D₂]
    ring
  have hp (t : ℝ) : 0<D t := by unfold D E F; positivity
  have hP (t : ℝ) : HasDerivAt P (P₁ t) t := by
    convert (hD t).inv (hp t).ne' using 1
    simp only [P₁,P,inv_pow,div_eq_mul_inv]
  have hP₁ (t : ℝ) : HasDerivAt P₁ (P₂ t) t := by
    convert (hD₁ t).neg.fun_mul ((hP t).fun_pow 2) using 1
    simp only [P₂,Pi.neg_apply,Nat.cast_ofNat,show (2:ℕ)-1=1 by decide,pow_one]
    ring
  have hC (t : ℝ) : HasDerivAt C (C₁ t) t := by
    convert (hP t).sub (((hP t).fun_pow 2).const_mul (3*q)) using 1
    simp only [C₁,Nat.cast_ofNat,show (2:ℕ)-1=1 by decide,pow_one]
  have hC₁ (t : ℝ) : HasDerivAt C₁ (C₂ t) t := by
    exact (hP₁ t).sub ((((hP t).const_mul 2).fun_mul (hP₁ t)).const_mul (3*q))
  have hG (t : ℝ) : HasDerivAt G (G₁ t) t := (hE t).fun_mul (hC t)
  have hG₁ (t : ℝ) : HasDerivAt G₁ (G₂ t) t := by
    convert (((hE t).const_mul a).fun_mul (hC t)).add ((hE t).fun_mul (hC₁ t)) using 1
    simp only [G₂]
    ring
  have hEq : (fun t ↦ bondResponse q (Real.exp (t*a)) (Real.exp (t*b)))=G := by
    funext t
    change E t/D t*(1-3*q/D t)=E t*(P t-3*q*(P t)^2)
    unfold P
    field_simp [(hp t).ne']
  have hDeriv : deriv G=G₁ := funext fun t ↦ (hG t).deriv
  rw [hEq,hDeriv]
  convert hG₁ 0 using 1
  simp only [G₂,C,C₁,C₂,P,P₁,P₂,D,D₁,D₂,E,F,zero_mul,Real.exp_zero,mul_one]
  norm_num
  ring

/-- The quadratic term of the score is independent of the spectral
parameter. It changes sign on exchanging the two neighboring increments. -/
theorem hasDerivAt_deriv_growingDensityInteriorScore_flat (q u v w : ℝ) :
    HasDerivAt (deriv (fun t ↦ localScore q (t*u) (t*v) (t*w)))
      ((w-u)*(u+w-2*v)/27) 0 := by
  let A (t : ℝ) := bondResponse q (Real.exp (t*v)) (Real.exp (t*(-u)))
  let B (t : ℝ) := bondResponse q (Real.exp (t*(-v))) (Real.exp (t*w))
  have hEq : (fun t ↦ localScore q (t*u) (t*v) (t*w))=A-B := by
    funext t
    simp only [A,B,localScore,mul_neg,Pi.sub_apply]
  have hA (t : ℝ) : DifferentiableAt ℝ A t := by
    unfold A bondResponse
    fun_prop (disch := positivity)
  have hB (t : ℝ) : DifferentiableAt ℝ B t := by
    unfold B bondResponse
    fun_prop (disch := positivity)
  have hD : deriv (A-B)=deriv A-deriv B := funext fun t ↦ deriv_sub (hA t) (hB t)
  rw [hEq,hD]
  convert (hasDerivAt_deriv_bondResponse_flat q v (-u)).sub
    (hasDerivAt_deriv_bondResponse_flat q (-v) w) using 1
  ring

/-- The Step 5 homogeneous third-derivative contraction vanishes for a
reflection-symmetric covariance on the three-point stencil. -/
theorem growingDensityInteriorScore_quadratic_contraction
    (leftVariance rightVariance centerLeft centerRight : ℝ)
    (hVar : leftVariance=rightVariance) (hCov : centerLeft=centerRight) :
    (rightVariance-leftVariance-2*centerRight+2*centerLeft)/27=0 := by
  rw [hVar,hCov]
  ring

theorem growingDensityInteriorScore_green_contraction (q : ℝ) :
    (growingDensityHessianGreen q 0-growingDensityHessianGreen q 0-
      2*growingDensityHessianGreen q 1+2*growingDensityHessianGreen q (-1))/27=0 := by
  apply growingDensityInteriorScore_quadratic_contraction _ _ _ _ rfl
  simp [growingDensityHessianGreen]

end NHBandPoisson
