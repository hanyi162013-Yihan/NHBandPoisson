module

public import NHBandPoisson.CrossoverArcPencilPolynomial
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Topology.Instances.Matrix

/-! At a simple arc-pencil root, the root Jacobian cancels the
derivative denominator in the normalized companion polynomial. -/

@[expose] public noncomputable section

open Matrix Polynomial Set

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "M" => Matrix I I ℂ

def crossoverArcPinnedOutputMatrix (Y P Q : M) (j : I) (ε w : ℂ) : M :=
  Matrix.updateCol ((Y-(ε*w) • P)*Q) j (fun i ↦ (P*Q) i j)

theorem det_crossoverArc_sub_source_eq_pinnedOutput (Y P Q : M) (j : I) (ε w : ℂ)
    (hQ : Q.det=1) (hPin : ∀ i, (Y*Q) i j=0) :
    (Y-(ε*w) • P).det=(-ε*w)*(crossoverArcPinnedOutputMatrix Y P Q j ε w).det := by
  let K := crossoverArcPinnedOutputMatrix Y P Q j ε w
  have hJ : ∀ i, K i j=(P*Q) i j := by
    intro i
    simp [K,crossoverArcPinnedOutputMatrix]
  have hCol : (Y-(ε*w) • P)*Q=Matrix.updateCol K j ((-ε*w) • fun i ↦ K i j) := by
    ext i n
    by_cases hn : n=j
    · subst n
      rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.sub_apply,hPin,
        Matrix.updateCol_apply,ite_eq_left rfl,Pi.smul_apply,hJ,Matrix.smul_apply]
      simp only [smul_eq_mul,zero_sub]
      ring
    · simp [K,crossoverArcPinnedOutputMatrix,hn]
  have hK : Matrix.updateCol K j (fun i ↦ K i j)=K := by
    ext i n
    by_cases hn : n=j <;> simp [hn]
  rw [← mul_one (Y-(ε*w) • P).det,← hQ,← Matrix.det_mul,hCol,Matrix.det_updateCol_smul,hK]

def crossoverArcPinnedCompanionPolynomial (p : ℂ[X]) (u : ℂ) : ℂ[X] :=
  Polynomial.C ((p.derivative.eval u)⁻¹)*(p.comp (X+Polynomial.C u)).divX

theorem eval_zero_crossoverArcPinnedCompanionPolynomial (p : ℂ[X]) (u : ℂ)
    (hSimple : p.derivative.eval u≠0) :
    (crossoverArcPinnedCompanionPolynomial p u).eval 0=1 := by
  let q := p.comp (X+Polynomial.C u)
  have hD : q.derivative.eval 0=p.derivative.eval u := by
    simp [q,Polynomial.derivative_comp]
  have hC : q.coeff 1=p.derivative.eval u := by
    rw [← Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_derivative] at hD
    simpa using hD
  unfold crossoverArcPinnedCompanionPolynomial
  rw [Polynomial.eval_mul,Polynomial.eval_C]
  change (p.derivative.eval u)⁻¹*q.divX.eval 0=1
  rw [← Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_divX,zero_add,hC,
    inv_mul_cancel₀ hSimple]

theorem mul_eval_crossoverArcPinnedCompanionPolynomial (p : ℂ[X]) (u w : ℂ)
    (hRoot : p.eval u=0) (hSimple : p.derivative.eval u≠0) :
    w*(p.derivative.eval u*(crossoverArcPinnedCompanionPolynomial p u).eval w)=p.eval (u+w) := by
  let q := p.comp (X+Polynomial.C u)
  have hQ : q.coeff 0=0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simpa [q] using hRoot
  have hShift : q.divX.eval w*w=p.eval (u+w) := by
    have h := congrArg (Polynomial.eval w) (Polynomial.divX_mul_X_add q)
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,hQ,add_zero] at h
    simpa [q,add_comm] using h
  unfold crossoverArcPinnedCompanionPolynomial
  rw [Polynomial.eval_mul,Polynomial.eval_C,← mul_assoc (p.derivative.eval u),mul_inv_cancel₀ hSimple,one_mul]
  exact (mul_comm _ _).trans hShift

theorem arcPinnedCompanion_cancels_derivativeJacobian
    (p : ℂ[X]) (u w : ℂ) (Y P Q : M) (j : I) (ε : ℂ)
    (hRoot : p.eval u=0) (hSimple : p.derivative.eval u≠0)
    (hQ : Q.det=1) (hPin : ∀ i, (Y*Q) i j=0)
    (hEval : ∀ z, p.eval (u+z)=(Y-(ε*z) • P).det) :
    ‖p.derivative.eval u‖^2*‖(crossoverArcPinnedCompanionPolynomial p u).eval w‖^2=
      ‖ε‖^2*‖(crossoverArcPinnedOutputMatrix Y P Q j ε w).det‖^2 := by
  let f (z : ℂ) := p.derivative.eval u*(crossoverArcPinnedCompanionPolynomial p u).eval z
  let g (z : ℂ) := -ε*(crossoverArcPinnedOutputMatrix Y P Q j ε z).det
  have hF : Continuous f := (Polynomial.continuous _).const_mul _
  have hG : Continuous g := by
    apply Continuous.const_mul
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i n
    by_cases hn : n=j
    · subst n
      simpa [crossoverArcPinnedOutputMatrix,Matrix.updateCol_apply]
        using (continuous_const : Continuous (fun _ : ℂ ↦ (P*Q) i j))
    · simp only [crossoverArcPinnedOutputMatrix,Matrix.updateCol_apply,ite_eq_right hn,
        Matrix.sub_mul,Matrix.smul_mul,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
      fun_prop
  have hEq (z : ℂ) (hz : z∈({0}ᶜ : Set ℂ)) : f z=g z := by
    apply mul_left_cancel₀ (show z≠0 from hz)
    calc
      z*f z=p.eval (u+z) := mul_eval_crossoverArcPinnedCompanionPolynomial p u z hRoot hSimple
      _=(Y-(ε*z) • P).det := hEval z
      _=(-ε*z)*(crossoverArcPinnedOutputMatrix Y P Q j ε z).det :=
        det_crossoverArc_sub_source_eq_pinnedOutput Y P Q j ε z hQ hPin
      _=z*g z := by unfold g; ring
  have hClosed : IsClosed {z | f z=g z} := isClosed_eq hF hG
  have hAll := closure_minimal hEq hClosed
  rw [(dense_compl_singleton (0:ℂ)).closure_eq] at hAll
  have h := congrArg (fun z : ℂ ↦ ‖z‖^2) (hAll (Set.mem_univ w))
  simpa only [f,g,norm_mul,norm_neg,mul_pow] using h

end NHBandPoisson
