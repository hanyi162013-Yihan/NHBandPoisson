module

public import NHBandPoisson.CrossoverArcPinnedCompanion

/-! The polynomial quotient at an arc-pencil root is the bordered
determinant in any pinned frame, including at displacement zero. -/

@[expose] public noncomputable section

open Matrix Polynomial Set

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "M" => Matrix I I ℂ

theorem det_crossoverArc_sub_source_mul_frameDet (Y P Q : M) (j : I) (ε w : ℂ)
    (hPin : ∀ i,(Y*Q) i j=0) :
    (Y-(ε*w) • P).det*Q.det=(-ε*w)*(crossoverArcPinnedOutputMatrix Y P Q j ε w).det := by
  let K := crossoverArcPinnedOutputMatrix Y P Q j ε w
  have hJ (i : I) : K i j=(P*Q) i j := by simp [K,crossoverArcPinnedOutputMatrix]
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
  rw [← Matrix.det_mul,hCol,Matrix.det_updateCol_smul,hK]

theorem eval_divX_comp_add_mul_frameDet_eq_arcBorder
    (p : ℂ[X]) (u w : ℂ) (Y P Q : M) (j : I) (ε : ℂ)
    (hRoot : p.eval u=0) (hPin : ∀ i,(Y*Q) i j=0)
    (hEval : ∀ z,p.eval (u+z)=(Y-(ε*z) • P).det) :
    (p.comp (X+Polynomial.C u)).divX.eval w*Q.det=
      -ε*(crossoverArcPinnedOutputMatrix Y P Q j ε w).det := by
  let r := p.comp (X+Polynomial.C u)
  let f (z : ℂ) := r.divX.eval z*Q.det
  let g (z : ℂ) := -ε*(crossoverArcPinnedOutputMatrix Y P Q j ε z).det
  have hF : Continuous f := (Polynomial.continuous _).mul_const _
  have hG : Continuous g := by
    apply Continuous.const_mul
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i k
    by_cases hk : k=j
    · subst k
      simpa [crossoverArcPinnedOutputMatrix,Matrix.updateCol_apply]
        using (continuous_const : Continuous (fun _ : ℂ ↦ (P*Q) i j))
    · simp only [crossoverArcPinnedOutputMatrix,Matrix.updateCol_apply,ite_eq_right hk,
        Matrix.sub_mul,Matrix.smul_mul,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
      fun_prop
  have h₀ : r.coeff 0=0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simpa [r] using hRoot
  have hShift (z : ℂ) : r.divX.eval z*z=p.eval (u+z) := by
    have h := congrArg (Polynomial.eval z) r.divX_mul_X_add
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,h₀,add_zero] at h
    simpa [r,add_comm] using h
  have hEq (z : ℂ) (hz : z∈({0}ᶜ : Set ℂ)) : f z=g z := by
    apply mul_left_cancel₀ (show z≠0 from hz)
    calc
      z*f z=(r.divX.eval z*z)*Q.det := by unfold f; ring
      _=(Y-(ε*z) • P).det*Q.det := by rw [hShift,hEval]
      _=(-ε*z)*(crossoverArcPinnedOutputMatrix Y P Q j ε z).det :=
        det_crossoverArc_sub_source_mul_frameDet Y P Q j ε z hPin
      _=z*g z := by unfold g; ring
  have hAll := closure_minimal hEq (isClosed_eq hF hG)
  rw [(dense_compl_singleton (0:ℂ)).closure_eq] at hAll
  exact hAll (Set.mem_univ w)

theorem derivative_mul_eval_crossoverArcPinnedCompanionPolynomial
    (p : ℂ[X]) (u w : ℂ) (hSimple : p.derivative.eval u≠0) :
    p.derivative.eval u*(crossoverArcPinnedCompanionPolynomial p u).eval w=
      (p.comp (X+Polynomial.C u)).divX.eval w := by
  unfold crossoverArcPinnedCompanionPolynomial
  rw [Polynomial.eval_mul,Polynomial.eval_C,← mul_assoc,mul_inv_cancel₀ hSimple,one_mul]

end NHBandPoisson
