module

public import NHBandPoisson.CrossoverCompactStandardizedQuartic
public import NHBandPoisson.CrossoverCompactQuarticTraceWords

/-! The compact angular quartic depends on four cyclic trace expressions. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ

theorem crossoverCompactAngularLogQuartic_trace_expansion {k : ℕ} (q : ℝ) (X Y : M[k]) :
    let S := (X^4).trace+(Y^4).trace
    let D := (X^3*Y).trace+(X*Y^3).trace
    let C := (X^2*Y^2).trace
    let A := ((X*Y)^2).trace
    crossoverCompactAngularLogQuartic q X Y =
      (1-(q:ℂ))*S/72+((q:ℂ)-1/2)*((S+2*C)/36+(S-D)/27)+
        (1/3-(q:ℂ))*(S+2*C-2*D)/18+((q:ℂ)-1/4)*(S-4*D+4*C+2*A)/81 := by
  intro S D C A
  have hXY : (Y^2*X^2).trace=(X^2*Y^2).trace := Matrix.trace_mul_comm _ _
  have h31 : (X*Y*X^2).trace=(X^3*Y).trace := by
    rw [Matrix.trace_mul_comm (X*Y)]
    simp only [pow_succ,Matrix.mul_assoc]
  have h32 : (Y*X*X^2).trace=(X^3*Y).trace := by
    rw [Matrix.mul_assoc,← pow_succ' X 2,Matrix.trace_mul_comm Y]
  have h13 : (X*Y*Y^2).trace=(X*Y^3).trace := by
    rw [Matrix.mul_assoc,← pow_succ' Y 2]
  have h14 : (Y*X*Y^2).trace=(X*Y^3).trace := by
    rw [Matrix.trace_mul_comm (Y*X),← Matrix.mul_assoc,← pow_succ Y 2,Matrix.trace_mul_comm (Y^(2+1))]
  have hf (Z : M[k]) : Z^2*Z^2=Z^4 := by rw [← pow_add]
  have hB : ((X^2+Y^2)^2).trace=S+2*C := by
    simp only [S,C,pow_two (X^2+Y^2),Matrix.mul_add,Matrix.add_mul,Matrix.trace_add,hXY,hf]
    ring
  have hAC : ((X-Y)*(X^3-Y^3)).trace=S-D := by
    simp only [S,D,Matrix.mul_sub,Matrix.sub_mul,Matrix.trace_sub,Matrix.trace_mul_comm Y (X^3),
      ← pow_succ' X 3,← pow_succ' Y 3]
    ring
  have hAB : ((X-Y)^2*(X^2+Y^2)).trace=S+2*C-2*D := by
    have hSq : (X-Y)^2=X^2-X*Y-Y*X+Y^2 := by noncomm_ring
    rw [hSq]
    simp only [S,C,D,Matrix.mul_add,Matrix.add_mul,Matrix.sub_mul,Matrix.trace_add,Matrix.trace_sub,
      hXY,h31,h32,h13,h14,hf]
    ring
  have hA4 : ((X-Y)^4).trace=S-4*D+4*C+2*A :=
    crossover_trace_sub_fourth X Y
  have hABC {U V : M[k]} : (U^2*V+(U*V)*U+V*U^2).trace=3*(U^2*V).trace := by
    have h := Matrix.trace_mul_comm (U*V) U
    rw [← Matrix.mul_assoc,← pow_two] at h
    simp only [Matrix.trace_add,h,Matrix.trace_mul_comm V (U^2)]
    ring
  have hI : Complex.I^2 = -1 := Complex.I_sq
  have hI4 : Complex.I^4 = 1 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,hI]; norm_num
  simp only [crossoverCompactAngularLogQuartic]
  rw [hABC]
  simp only [ginibreAngularDevLinear,ginibreAngularDevQuadratic,ginibreAngularDevCubic,
    crossoverCompactAngularDevQuartic,smul_pow,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    Matrix.trace_add,Matrix.trace_smul,smul_eq_mul,hB,hAC,hAB,hA4,S,D,C,A,
    ← Matrix.trace_mul_comm (X-Y) (X^3-Y^3)]
  simp only [div_pow,hI,hI4]
  ring_nf
  rw [hI]
  ring

theorem crossoverCompactAngularLogQuartic_re_polarized {k : ℕ} (q : ℝ) (X Y : M[k])
    (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    (crossoverCompactAngularLogQuartic q X Y).re =
      ((3*q-1)/648)*((X^4).trace.re+(Y^4).trace.re+((X+Y)^4).trace.re)-
        (q/648)*((X-Y)^4).trace.re+((1-6*q)/648)*ginibreHilbertSchmidtSq (X*Y-Y*X) := by
  let S := (X^4).trace.re+(Y^4).trace.re
  let D := (X^3*Y).trace.re+(X*Y^3).trace.re
  let C := (X^2*Y^2).trace.re
  let A := ((X*Y)^2).trace.re
  let P := ((X+Y)^4).trace.re
  let M := ((X-Y)^4).trace.re
  let G := ginibreHilbertSchmidtSq (X*Y-Y*X)
  have hEven : P+M=2*(S+4*C+2*A) := by
    have h := congrArg Complex.re (crossover_trace_even_fourth_sum X Y)
    norm_num [Complex.add_re,Complex.mul_re] at h
    exact h
  have hMinus : M=S-4*D+4*C+2*A := by
    have h := congrArg Complex.re (crossover_trace_sub_fourth X Y)
    norm_num [Complex.add_re,Complex.sub_re,Complex.mul_re] at h
    exact h
  have hAlt : A=C-(1/2:ℝ)*G := crossover_trace_re_alternating_fourth X Y hX hY
  have hD : D=(P-M)/8 := by linarith
  have hC : C=(P+M-2*S+2*G)/12 := by linarith
  have hA : A=(P+M-2*S-4*G)/12 := by linarith
  have hExp : (crossoverCompactAngularLogQuartic q X Y).re =
      (1-q)*S/72+(q-1/2)*((S+2*C)/36+(S-D)/27)+
        (1/3-q)*(S+2*C-2*D)/18+(q-1/4)*(S-4*D+4*C+2*A)/81 := by
    have h := congrArg Complex.re (crossoverCompactAngularLogQuartic_trace_expansion q X Y)
    norm_num [Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.div_re,
      Complex.add_im,Complex.sub_im,Complex.mul_im,Complex.div_im] at h
    exact h
  change _=((3*q-1)/648)*(S+P)-(q/648)*M+((1-6*q)/648)*G
  rw [hExp,hD,hC,hA]
  ring

end NHBandPoisson
