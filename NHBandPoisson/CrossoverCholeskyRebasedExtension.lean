module

public import NHBandPoisson.CrossoverCholeskyShearIntervalTransport
public import NHBandPoisson.CrossoverCholeskyRowMultiplication

/-! Extending the Cholesky factor by one row commutes with
restriction and translation of the path to its starting point. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)
local notation "V[" k "]" => C(unitInterval,EuclideanSpace ℝ (Fin k×Fin 2))

private theorem crossoverConjugateShearReadout_realification {k : ℕ} (u : Fin k→ℂ) :
    crossoverConjugateShearReadout (ginibreComplexVectorRealification u)=star u := by
  funext i
  simp [crossoverConjugateShearReadout,ginibreComplexVectorRealification,Complex.eta]

theorem crossoverConjugateShearPath_rightTransport {k : ℕ} (C : M[k]) (z : V[k]) (t : unitInterval) :
    crossoverConjugateShearPath (crossoverShearRightTransport C z) t=
      crossoverConjugateShearPath z t ᵥ* C := by
  let v (i : Fin k) := Complex.mk (z t (i,0)) (z t (i,1))
  have hv : ginibreComplexVectorRealification v=z t := by
    apply PiLp.ext
    rintro ⟨i,j⟩
    fin_cases j <;> simp [ginibreComplexVectorRealification,v]
  change crossoverConjugateShearReadout (gaussianMatrixReadout (gaussianComplexMatrixRealification Cᴴ) (z t))=
    crossoverConjugateShearReadout (z t) ᵥ* C
  rw [← hv,gaussianMatrixReadout_realification_eq,crossoverConjugateShearReadout_realification,
    crossoverConjugateShearReadout_realification,Matrix.star_mulVec,Matrix.conjTranspose_conjTranspose]

private theorem crossoverConjugateShearReadout_sub {k : ℕ} (u v : EuclideanSpace ℝ (Fin k×Fin 2)) :
    crossoverConjugateShearReadout (u-v)=crossoverConjugateShearReadout u-crossoverConjugateShearReadout v := by
  funext i
  apply Complex.ext <;> simp [crossoverConjugateShearReadout,PiLp.sub_apply]
  ring

theorem crossoverPositiveShearPathWeight_extend_of_fixed (k : ℕ) (x : X[k]) (b : P) (z : V[k])
    (t : unitInterval) (hx : crossoverPositiveShearPathWeight k (x,t)=x.2 t) :
    let e : Fin k⊕Fin 1≃Fin (k+1) := finSumFinEquiv
    crossoverPositiveShearPathWeight (k+1) (crossoverQuadraticStateExtend k ((x,b),z),t)=
      (crossoverTriangularRowMatrix k (x.2 t,b t,crossoverConjugateShearPath z t)).submatrix e.symm e.symm := by
  intro e
  have hExtension : (crossoverQuadraticStateExtend k ((x,b),z)).2 t=
      (crossoverTriangularRowMatrix k (x.2 t,b t,crossoverConjugateShearPath z t)).submatrix e.symm e.symm := rfl
  ext i j
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last =>
      simp [crossoverPositiveShearPathWeight,crossoverQuadraticStateExtend,crossoverAppendLogPath,
        crossoverTriangularRowMatrix,Matrix.submatrix_apply,e,finSumFinEquiv_symm_last]
      change _=((Complex.exp (b t:ℂ)) • (1:Matrix (Fin 1) (Fin 1) ℂ)) 0 0
      rw [Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one]
    | cast j =>
      have h := Fin.castSucc_lt_last j
      simp only [crossoverPositiveShearPathWeight,show ¬Fin.last k < j.castSucc from not_lt_of_ge h.le,
        h.ne.symm,ite_false,hExtension]
  | cast i =>
    induction j using Fin.lastCases with
    | last =>
      simp [crossoverPositiveShearPathWeight,Fin.castSucc_lt_last,crossoverTriangularRowMatrix,
        Matrix.submatrix_apply,e,finSumFinEquiv_symm_last,finSumFinEquiv_symm_apply_castSucc]
      rfl
    | cast j =>
      have hEntry : (crossoverQuadraticStateExtend k ((x,b),z)).2 t i.castSucc j.castSucc=x.2 t i j := by
        rw [hExtension]
        simp only [Matrix.submatrix_apply,e,finSumFinEquiv_symm_apply_castSucc]
        rfl
      have h := congrArg (fun A : M[k] ↦ A i j) hx
      change (if i.castSucc<j.castSucc then 0
        else if i.castSucc=j.castSucc then (Real.exp ((crossoverQuadraticStateExtend k ((x,b),z)).1 t i.castSucc):ℂ)
        else (crossoverQuadraticStateExtend k ((x,b),z)).2 t i.castSucc j.castSucc)=_
      rw [hEntry]
      change (if i.castSucc<j.castSucc then 0
        else if i.castSucc=j.castSucc then (Real.exp (Fin.snoc (α:=fun _ ↦ ℝ) (x.1 t) (b t) i.castSucc):ℂ)
        else x.2 t i j)=(crossoverQuadraticStateExtend k ((x,b),z)).2 t i.castSucc j.castSucc
      rw [hEntry,Fin.snoc_castSucc]
      simpa only [Fin.castSucc_lt_castSucc_iff,Fin.castSucc_inj,crossoverPositiveShearPathWeight] using h

theorem crossoverPositiveShearPathWeight_extend_fixed (k : ℕ) (x : X[k]) (b : P) (z : V[k])
    (t : unitInterval) (hx : crossoverPositiveShearPathWeight k (x,t)=x.2 t) :
    let y := crossoverQuadraticStateExtend k ((x,b),z)
    crossoverPositiveShearPathWeight (k+1) (y,t)=y.2 t :=
  crossoverPositiveShearPathWeight_extend_of_fixed k x b z t hx

theorem crossoverCholeskyStateRebase_extend (k : ℕ) (a : unitInterval) (φ : C(unitInterval,unitInterval))
    (x : X[k]) (hx : ∀ t,crossoverPositiveShearPathWeight k (x,t)=x.2 t) (b : P) (z : V[k]) :
    let C : M[k] := (Real.exp (-b a):ℂ) • (x.2 a : M[k])
    crossoverCholeskyStateRebase (k+1) a φ (crossoverQuadraticStateExtend k ((x,b),z))=
      crossoverQuadraticStateExtend k ((crossoverCholeskyStateRebase k a φ x,crossoverRebasedIntervalPath a φ b),
        crossoverShearRightTransport C (crossoverRebasedIntervalPath a φ z)) := by
  intro C
  let z' := crossoverShearRightTransport C (crossoverRebasedIntervalPath a φ z)
  let u (t : unitInterval) := crossoverConjugateShearPath z t
  let y := crossoverQuadraticStateExtend k ((x,b),z)
  refine Prod.ext (ContinuousMap.ext fun t ↦ ?_) (ContinuousMap.ext fun t ↦ ?_)
  · funext i
    induction i using Fin.lastCases with
    | last =>
      change Fin.snoc (α:=fun _ ↦ ℝ) (x.1 (φ t)) (b (φ t)) (Fin.last k)-
        Fin.snoc (α:=fun _ ↦ ℝ) (x.1 a) (b a) (Fin.last k)=
          Fin.snoc (α:=fun _ ↦ ℝ) (x.1 (φ t)-x.1 a) (b (φ t)-b a) (Fin.last k)
      simp only [Fin.snoc_last]
    | cast i =>
      change Fin.snoc (α:=fun _ ↦ ℝ) (x.1 (φ t)) (b (φ t)) i.castSucc-
        Fin.snoc (α:=fun _ ↦ ℝ) (x.1 a) (b a) i.castSucc=
          Fin.snoc (α:=fun _ ↦ ℝ) (x.1 (φ t)-x.1 a) (b (φ t)-b a) i.castSucc
      simp only [Fin.snoc_castSucc,Pi.sub_apply]
  · let e : Fin k⊕Fin 1≃Fin (k+1) := finSumFinEquiv
    let J (s : unitInterval) : M[k] := x.2 s
    let Y (s : unitInterval) : M[k+1] := y.2 s
    let B : M[k] := (J a)⁻¹*J (φ t)
    let v := crossoverConjugateShearPath z' t
    let R := crossoverTriangularRowMatrix k (B,b (φ t)-b a,v)
    have hA : IsUnit (J a).det := by
      change IsUnit (Matrix.det (x.2 a : M[k]))
      rw [← hx a]
      exact isUnit_det_crossoverPositiveShearPathWeight k (x,a)
    have hY : IsUnit (Y a).det := by
      have hFixed := crossoverPositiveShearPathWeight_extend_fixed k x b z a (hx a)
      change crossoverPositiveShearPathWeight (k+1) (y,a)=Y a at hFixed
      rw [← hFixed]
      exact isUnit_det_crossoverPositiveShearPathWeight (k+1) (y,a)
    have hV : v=(u (φ t)-u a) ᵥ* C := by
      unfold v z'
      rw [crossoverConjugateShearPath_rightTransport]
      change crossoverConjugateShearReadout (z (φ t)-z a) ᵥ* C=_
      rw [crossoverConjugateShearReadout_sub]
      rfl
    have hShear : u a+(Real.exp (b a):ℂ) • (v ᵥ* (J a)⁻¹)=u (φ t) := by
      rw [hV]
      change u a+(Real.exp (b a):ℂ) • (((u (φ t)-u a) ᵥ* ((Real.exp (-b a):ℂ) • J a)) ᵥ* (J a)⁻¹)=_
      rw [Matrix.vecMul_smul,Matrix.smul_vecMul,Matrix.vecMul_vecMul,
        Matrix.mul_nonsing_inv _ hA,Matrix.vecMul_one,smul_smul,← Complex.ofReal_mul,← Real.exp_add,
        add_neg_cancel,Real.exp_zero,Complex.ofReal_one,one_smul]
      abel
    change (crossoverPositiveShearPathWeight (k+1) (y,a))⁻¹*
      crossoverPositiveShearPathWeight (k+1) (y,φ t)=
        (crossoverTriangularRowMatrix k ((crossoverCholeskyStateRebase k a φ x).2 t,b (φ t)-b a,v)).submatrix
          e.symm e.symm
    rw [crossoverPositiveShearPathWeight_extend_fixed k x b z a (hx a),
      crossoverPositiveShearPathWeight_extend_fixed k x b z (φ t) (hx (φ t))]
    have hB : (crossoverCholeskyStateRebase k a φ x).2 t=B := by
      change (crossoverPositiveShearPathWeight k (x,a))⁻¹*crossoverPositiveShearPathWeight k (x,φ t)=_
      rw [hx a,hx (φ t)]
    rw [hB]
    change (Y a)⁻¹*Y (φ t)=R.submatrix e.symm e.symm
    apply ((Matrix.isUnit_iff_isUnit_det _).mpr hY).mul_left_cancel
    rw [← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hY,Matrix.one_mul]
    change (crossoverTriangularRowMatrix k (x.2 (φ t),b (φ t),u (φ t))).submatrix e.symm e.symm=
      (crossoverTriangularRowMatrix k (x.2 a,b a,u a)).submatrix e.symm e.symm*R.submatrix e.symm e.symm
    rw [Matrix.submatrix_mul_equiv,show R=crossoverTriangularRowMatrix k (B,b (φ t)-b a,v) from rfl,
      crossoverTriangularRowMatrix_mul k (J a) B hA,hShear]
    unfold B
    rw [← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hA,Matrix.one_mul]
    rw [show b a+(b (φ t)-b a)=b (φ t) by ring]

end NHBandPoisson
