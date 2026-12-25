module

public import NHBandPoisson.CrossoverVolterraResponse

/-! The transfer matrix of the localized rank-one causal equation has
determinant one. Its trace evaluates the bordered response. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "M" => Matrix (Fin 2) (Fin 2) ℂ
local notation "J" => Icc (0:ℝ) 1

def crossoverArcBipartiteCoupling (r s : ℂ) : M := !![0,r;s,0]

theorem crossoverArcBipartiteCoupling_det (r s : ℂ) :
    (crossoverArcBipartiteCoupling r s).det=-r*s := by
  simp [crossoverArcBipartiteCoupling, Matrix.det_fin_two]

theorem hasDerivWithinAt_det_crossoverArcBipartiteSolution_zero (r s : ℂ) (p q : ℝ→ℂ)
    (Φ : ℝ→M) (S : Set ℝ) (t : ℝ)
    (hΦ : HasDerivWithinAt Φ
      (crossoverArcBipartiteCoupling r s*Matrix.diagonal ![p t,q t]*Φ t) S t) :
    HasDerivWithinAt (fun x ↦ (Φ x).det) 0 S t := by
  have hEntry (i j : Fin 2) :
      HasDerivWithinAt (fun x ↦ Φ x i j)
        ((crossoverArcBipartiteCoupling r s*Matrix.diagonal ![p t,q t]*Φ t) i j) S t := by
    let L : M→L[ℝ]ℂ :=
      ({ toFun := fun M' ↦ M' i j
         map_add' := fun _ _ ↦ rfl
         map_smul' := fun _ _ ↦ rfl } : M→ₗ[ℝ]ℂ).toContinuousLinearMap
    exact L.hasFDerivAt.comp_hasDerivWithinAt t hΦ
  have hA (j : Fin 2) (t : ℝ) :
      (crossoverArcBipartiteCoupling r s*Matrix.diagonal ![p t,q t]*Φ t) 0 j=
        r*q t*Φ t 1 j := by
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_diagonal, Matrix.mul_diagonal]
    simp [crossoverArcBipartiteCoupling]
  have hB (j : Fin 2) (t : ℝ) :
      (crossoverArcBipartiteCoupling r s*Matrix.diagonal ![p t,q t]*Φ t) 1 j=
        s*p t*Φ t 0 j := by
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_diagonal, Matrix.mul_diagonal]
    simp [crossoverArcBipartiteCoupling]
  have h :=
    ((hEntry 0 0).mul (hEntry 1 1)).sub
      ((hEntry 0 1).mul (hEntry 1 0))
  simp only [hA, hB] at h
  have hZero : r*q t*Φ t 1 0*Φ t 1 1 + Φ t 0 0*(s*p t*Φ t 0 1) -
      (r*q t*Φ t 1 1*Φ t 1 0 + Φ t 0 1*(s*p t*Φ t 0 0))=0 := by ring
  rw [hZero] at h
  change HasDerivWithinAt (fun x ↦ Φ x 0 0*Φ x 1 1-Φ x 0 1*Φ x 1 0) 0 S t at h
  simpa only [Matrix.det_fin_two] using h

theorem det_crossoverArcBipartiteSolution_eq_one (r s : ℂ) (p q : ℝ→ℂ)
    (Φ : ℝ→M) (h₀ : Φ 0=1)
    (hΦ : ∀ t∈J, HasDerivWithinAt Φ
      (crossoverArcBipartiteCoupling r s*Matrix.diagonal ![p t,q t]*Φ t) J t) :
    (Φ 1).det=1 := by
  have hDeriv (t : ℝ) (ht : t∈J) := hasDerivWithinAt_det_crossoverArcBipartiteSolution_zero
    r s p q Φ J t (hΦ t ht)
  have hCont : ContinuousOn (fun t ↦ (Φ t).det) J :=
    fun t ht ↦ (hDeriv t ht).continuousWithinAt
  have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le zero_le_one hCont
    (fun t ht ↦ ((hDeriv t (mem_Icc_of_Ioo ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).hasDerivWithinAt)
    (intervalIntegrable_const (c:=(0:ℂ)))
  rw [intervalIntegral.integral_zero, h₀, Matrix.det_one] at h
  exact sub_eq_zero.mp h.symm

theorem crossoverArcBipartiteResponse_det_trace_balance (r s : ℂ) (B Y : M)
    (h : crossoverArcBipartiteCoupling r s*B=Y-1) :
    r*s*B.det=Y.trace-Y.det-1 := by
  have hd := congrArg Matrix.det h
  rw [Matrix.det_mul, crossoverArcBipartiteCoupling_det] at hd
  have hTr : (Y-1).det=Y.det-Y.trace+1 := by
    rw [Matrix.det_fin_two, Matrix.det_fin_two, Matrix.trace, Fin.sum_univ_two]
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0:Fin 2)≠1),
      Matrix.one_apply_ne (by decide : (1:Fin 2)≠0), sub_zero, Matrix.diag_apply]
    ring
  rw [hTr] at hd
  linear_combination -hd

theorem crossoverArcBipartiteResponse_det_trace_of_endpoint (r s : ℂ) (B Y : M)
    (hY : Y.det=1) (h : crossoverArcBipartiteCoupling r s*B=Y-1) :
    r*s*B.det=Y.trace-2 := by
  rw [crossoverArcBipartiteResponse_det_trace_balance r s B Y h,hY]
  ring

theorem crossoverArcBipartiteResponse_det_trace (r s : ℂ) (p q : ℝ→ℂ)
    (Φ : ℝ→M) (h₀ : Φ 0=1)
    (hΦ : ∀ t∈J, HasDerivWithinAt Φ
      (crossoverArcBipartiteCoupling r s*Matrix.diagonal ![p t,q t]*Φ t) J t)
    (hp : ContinuousOn p J) (hq : ContinuousOn q J) :
    r*s*(∫ t in (0:ℝ)..1, Matrix.diagonal ![p t,q t]*Φ t).det=(Φ 1).trace-2 := by
  let A := crossoverArcBipartiteCoupling r s
  let E (t : ℝ) : M := Matrix.diagonal ![p t,q t]
  have hE : ContinuousOn E J := by
    apply continuousOn_pi.2
    intro i
    apply continuousOn_pi.2
    intro j
    fin_cases i <;> fin_cases j <;> simp [E, hp, hq, continuousOn_const]
  have hY : ContinuousOn Φ J := fun t ht ↦ (hΦ t ht).continuousWithinAt
  have hEY : IntervalIntegrable (fun t ↦ E t*Φ t) volume 0 1 :=
    (hE.mul hY).intervalIntegrable_of_Icc zero_le_one
  let L : M→L[ℝ]M :=
    ({ toFun := fun Y ↦ A*Y
       map_add' := Matrix.mul_add A
       map_smul' := fun r Y ↦ by simp } : M→ₗ[ℝ]M).toContinuousLinearMap
  have hC : ContinuousOn (fun t ↦ A*(E t*Φ t)) J :=
    L.continuous.comp_continuousOn (hE.mul hY)
  have hEval := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le zero_le_one hY
    (fun t ht ↦ by
      have h := (hΦ t (mem_Icc_of_Ioo ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
      simpa only [A, E, Matrix.mul_assoc] using h.hasDerivWithinAt (s:=Ioi t))
    (hC.intervalIntegrable_of_Icc zero_le_one)
  change (∫ t in (0:ℝ)..1, L (E t*Φ t))=Φ 1-Φ 0 at hEval
  rw [L.intervalIntegral_comp_comm hEY, h₀] at hEval
  change A*(∫ t in (0:ℝ)..1, E t*Φ t)=Φ 1-1 at hEval
  exact crossoverArcBipartiteResponse_det_trace_of_endpoint r s _ _
    (det_crossoverArcBipartiteSolution_eq_one r s p q Φ h₀ hΦ) hEval

end NHBandPoisson
