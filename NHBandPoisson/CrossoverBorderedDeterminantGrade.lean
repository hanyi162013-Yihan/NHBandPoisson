module

public import NHBandPoisson.CrossoverBorderCoefficient
public import NHBandPoisson.CrossoverMixedDeterminantGrade
public import Mathlib.Algebra.Polynomial.Bivariate

/-! The coefficient of the normal border can be taken after the
coefficient of the mixed source. -/

@[expose] public noncomputable section

open Matrix Metric Polynomial

namespace NHBandPoisson

section Bivariate

private theorem coeff_coeff_bivariate_swap (q : ℂ[X][X]) (p r : ℕ) :
    ((Bivariate.swap q).coeff r).coeff p=(q.coeff p).coeff r := by
  induction q using Polynomial.induction_on' with
  | add q₁ q₂ h₁ h₂ => simp only [map_add,Polynomial.coeff_add,h₁,h₂]
  | monomial n f =>
    induction f using Polynomial.induction_on' with
    | add f₁ f₂ h₁ h₂ => simp only [map_add,Polynomial.coeff_add,h₁,h₂]
    | monomial m a =>
      rw [Bivariate.swap_monomial_monomial]
      by_cases hp : p=n <;> by_cases hr : r=m <;>
        simp [Polynomial.coeff_monomial,hp,hr,eq_comm]

variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

private def crossoverBivariateDeterminant (D B E : Matrix I I ℂ) : ℂ[X][X] :=
  let f : ℂ →+* ℂ[X][X] := Polynomial.C.comp Polynomial.C
  (D.map f+(X:ℂ[X][X]) • B.map f+Polynomial.C (X:ℂ[X]) • E.map f).det

private theorem swap_crossoverBivariateDeterminant (D B E : Matrix I I ℂ) :
    Bivariate.swap (crossoverBivariateDeterminant D B E)=crossoverBivariateDeterminant D E B := by
  unfold crossoverBivariateDeterminant
  dsimp only
  change Bivariate.swap.toRingHom _=_
  rw [RingHom.map_det]
  congr 1
  apply Matrix.ext
  intro i j
  change Bivariate.swap (C (C (D i j))+(X:ℂ[X][X])*C (C (B i j))+C (X:ℂ[X])*C (C (E i j)))=
    C (C (D i j))+(X:ℂ[X][X])*C (C (E i j))+C (X:ℂ[X])*C (C (B i j))
  rw [map_add,map_add,map_mul,map_mul,Bivariate.swap_C_C,Bivariate.swap_C_C,Bivariate.swap_C_C,
    Bivariate.swap_Y,Bivariate.swap_X]
  ac_rfl

private theorem eval_coeff_crossoverBivariateDeterminant (D B E : Matrix I I ℂ)
    (p : ℕ) (z : ℂ) :
    ((crossoverBivariateDeterminant D B E).coeff p).eval z=
      ((D+z • E).map Polynomial.C+(X:ℂ[X]) • B.map Polynomial.C).det.coeff p := by
  let f : ℂ[X] →+* ℂ := Polynomial.evalRingHom z
  change f _=_
  rw [← Polynomial.coeff_map]
  apply congrArg (fun q : ℂ[X] ↦ q.coeff p)
  change (Polynomial.mapRingHom f) (crossoverBivariateDeterminant D B E)=_
  unfold crossoverBivariateDeterminant
  dsimp only
  rw [RingHom.map_det]
  congr 1
  apply Matrix.ext
  intro i j
  change (Polynomial.mapRingHom f)
    (C (C (D i j))+(X:ℂ[X][X])*C (C (B i j))+C (X:ℂ[X])*C (C (E i j)))=
    C (D i j+z*E i j)+(X:ℂ[X])*C (B i j)
  simp only [map_add,map_mul,Polynomial.coe_mapRingHom,Polynomial.map_C,Polynomial.map_X,
    f,Polynomial.coe_evalRingHom,Polynomial.eval_C,Polynomial.eval_X]
  ac_rfl

def crossoverBorderedSourcePolynomial (D B : Matrix I I ℂ) (V : Matrix I K ℂ) (J : Matrix K I ℂ) :
    ℂ[X] :=
  (Matrix.fromBlocks
    (D.map Polynomial.C+(X:ℂ[X]) • B.map Polynomial.C)
    (V.map Polynomial.C) (J.map Polynomial.C) (0:Matrix K K ℂ[X])).det

theorem eval_crossoverBorderedSourcePolynomial (D B : Matrix I I ℂ)
    (V : Matrix I K ℂ) (J : Matrix K I ℂ) (z : ℂ) :
    (crossoverBorderedSourcePolynomial D B V J).eval z=
      (Matrix.fromBlocks (D+z • B) V J (0:Matrix K K ℂ)).det := by
  change (Polynomial.evalRingHom z) ((Matrix.fromBlocks _ _ _ _).det)=_
  rw [RingHom.map_det]
  congr 1
  ext (i|i) (j|j) <;> simp [Matrix.smul_apply,smul_eq_mul]
  ring

private theorem coeff_crossoverBivariateDeterminant_eq_border (D B : Matrix I I ℂ)
    (V : Matrix I K ℂ) (J : Matrix K I ℂ) :
    (crossoverBivariateDeterminant D (V*J) B).coeff (Fintype.card K)=
      Polynomial.C ((-1:ℂ)^Fintype.card K)*crossoverBorderedSourcePolynomial D B V J := by
  apply Polynomial.funext
  intro z
  rw [eval_coeff_crossoverBivariateDeterminant,Polynomial.eval_mul,Polynomial.eval_C,
    eval_crossoverBorderedSourcePolynomial,coeff_det_add_X_smul_mul_eq_bordered]

set_option maxHeartbeats 1300000 in
/-- A uniform bound for the source grade on a normal perturbation circle
bounds the same grade of the bordered determinant. -/
theorem norm_coeff_crossoverBorderedSourcePolynomial_le (D B : Matrix I I ℂ)
    (V : Matrix I K ℂ) (J : Matrix K I ℂ) (p : ℕ) {t C : ℝ} (ht : 0<t) (hC : 0≤C)
    (h : ∀ z∈sphere (0:ℂ) t,
      ‖((D+z • (V*J)).map Polynomial.C+(X:ℂ[X]) • B.map Polynomial.C).det.coeff p‖≤C) :
    ‖(crossoverBorderedSourcePolynomial D B V J).coeff p‖≤C/t^Fintype.card K := by
  let Q := crossoverBivariateDeterminant D B (V*J)
  let r := Fintype.card K
  have hQ (z : ℂ) (hz : z∈sphere (0:ℂ) t) : ‖(Q.coeff p).eval z‖≤C :=
    (eval_coeff_crossoverBivariateDeterminant D B (V*J) p z).symm ▸ h z hz
  have hCoeff := norm_coeff_le_of_circle_bound (Q.coeff p) r ht hC hQ
  rw [← coeff_coeff_bivariate_swap Q p r,show Bivariate.swap Q=
      crossoverBivariateDeterminant D (V*J) B from swap_crossoverBivariateDeterminant ..,
    coeff_crossoverBivariateDeterminant_eq_border,Polynomial.coeff_C_mul,norm_mul,norm_pow,
    norm_neg,norm_one,one_pow,one_mul] at hCoeff
  exact hCoeff

end Bivariate

set_option maxHeartbeats 1600000 in
/-- Each grade of the bordered source determinant has a factorial
denominator. The growth of the inverse correction enters only to its rank. -/
theorem norm_coeff_crossoverBorderedSourcePolynomial_le_factorial
    {I K : Type*} [Fintype I] [LinearOrder I] [Fintype K] [DecidableEq K] {p r : ℕ}
    (D B A : Matrix I I ℂ) (V : Matrix I K ℂ) (J : Matrix K I ℂ)
    {t C F M A₀ : ℝ} (ht : 0<t) (hC : 0≤C) (hF : 1≤F) (hM : 0≤M) (hA₀ : 0≤A₀)
    (hA : ∀ i, (∑ j,‖A i j‖)≤C)
    (hB : ∀ (s w : {s : Finset I // s.card=p}),
      ‖(B.submatrix (w.val.orderEmbOfFin w.property) (s.val.orderEmbOfFin s.property)).det‖≤M)
    (hCircle : ∀ z∈sphere (0:ℂ) t, let D₀ := D+z • (V*J)
      IsUnit D₀.det ∧ ‖D₀.det‖≤A₀*‖D.det‖ ∧
      ∃ (L : Matrix I (Fin r) ℂ) (R : Matrix (Fin r) I ℂ), D₀⁻¹=A+L*R ∧
        ∀ i, (∑ j,‖(L*R) i j‖)≤C*F) :
    ‖(crossoverBorderedSourcePolynomial D B V J).coeff p‖≤
      (A₀*‖D.det‖*((2*C)^p*F^r*M*((Fintype.card I:ℝ)^p/(p.factorial:ℝ))))/
        t^Fintype.card K := by
  let H := (2*C)^p*F^r*M*((Fintype.card I:ℝ)^p/(p.factorial:ℝ))
  have hH : 0≤H := by unfold H; positivity
  apply norm_coeff_crossoverBorderedSourcePolynomial_le D B V J p ht
    (mul_nonneg (mul_nonneg hA₀ (norm_nonneg _)) hH)
  intro z hz
  let D₀ := D+z • (V*J)
  obtain ⟨hUnit,hDet,L,R,hInv,hLR⟩ := hCircle z hz
  let D₁ := D₀.map Polynomial.C
  let P := ((D₀⁻¹*B).map Polynomial.C)
  have hFact : D₁+(X:ℂ[X]) • B.map Polynomial.C=D₁*(1+(X:ℂ[X]) • P) := by
    rw [Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul]
    congr 2
    unfold D₁ P
    rw [← Matrix.map_mul,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hUnit,Matrix.one_mul]
  change ‖(D₁+(X:ℂ[X]) • B.map Polynomial.C).det.coeff p‖≤_
  rw [hFact,Matrix.det_mul,show D₁.det=Polynomial.C D₀.det from (RingHom.map_det Polynomial.C D₀).symm,
    Polynomial.coeff_C_mul,norm_mul]
  have hGrade : ‖(1+(X:ℂ[X]) • P).det.coeff p‖≤H := by
    unfold P H
    rw [hInv]
    exact norm_coeff_det_one_add_mul_le A B L R hC hF hM hA hLR hB
  exact mul_le_mul hDet hGrade (norm_nonneg _) (mul_nonneg hA₀ (norm_nonneg _))

end NHBandPoisson
