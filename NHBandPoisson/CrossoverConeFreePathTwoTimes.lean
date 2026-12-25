module

public import NHBandPoisson.CrossoverFreeConeTerminalTransition

/-! Splitting the free Cholesky path at an interior time retains the
joint law of the intermediate and final cone states. -/

@[expose] public noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory Set
open scoped Matrix.Norms.Elementwise ProbabilityTheory Topology

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "P[" k "]" => C(unitInterval,M[k])
local notation "X[" k "]" => C(unitInterval,Fin k → ℝ) × C(unitInterval,Fin k → Fin k → ℂ)

private theorem measurable_crossoverConeMatrixMul_pair (k : ℕ) :
    Measurable (fun p : M[k] × M[k] ↦ p.1*p.2) := by
  apply Measurable.of_eval_matrix
  intro i j
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun l _ ↦ measurable_fst.eval_matrix.mul measurable_snd.eval_matrix

set_option maxHeartbeats 2700000 in
theorem map_crossoverFreeCholeskyState_pair_terminal {T : ℝ} (hT : 0<T)
    (v : ℕ → ℝ) (k : ℕ) (u : unitInterval) (hu₀ : 0<u) (hu₁ : u<1) :
    let hL := mul_pos hT (sub_pos.mpr hu₀)
    let hR := mul_pos hT (sub_pos.mpr hu₁)
    (crossoverFreeCholeskyState hT v k : Measure X[k+1]).map
      (fun x ↦ (x.2 u,x.2 1)) =
      (((crossoverFreeCholeskyTerminalLaw hL v k : Measure M[k+1]).prod
       (crossoverFreeCholeskyTerminalLaw hR v k : Measure M[k+1])).map
        (fun p ↦ (p.1,p.1*p.2))) := by
  intro hL hR
  let A := crossoverCholeskyStateRebase (k+1) 0 (crossoverAffineTime 0 u hu₀.le)
  let B := crossoverCholeskyStateRebase (k+1) u (crossoverAffineTime u 1 hu₁.le)
  let F (x : X[k+1]) : M[k+1] := x.2 1
  let G (x : X[k+1]) := (A x,B x)
  let H (p : X[k+1] × X[k+1]) := (F p.1,F p.2)
  let L (x : X[k+1]) : M[k+1] × M[k+1] := (x.2 u,x.2 1)
  let J (p : M[k+1] × M[k+1]) := (p.1,p.1*p.2)
  let μ := (crossoverFreeCholeskyState hT v k : Measure X[k+1])
  let μL := (crossoverFreeCholeskyState hL v k : Measure X[k+1])
  let μR := (crossoverFreeCholeskyState hR v k : Measure X[k+1])
  have hF : Measurable F := ((continuous_eval_const (1:unitInterval)).comp continuous_snd).measurable
  have hG : Measurable G := ((continuous_crossoverCholeskyStateRebase (k+1) 0 _).prodMk
    (continuous_crossoverCholeskyStateRebase (k+1) u _)).measurable
  have hH : Measurable H := hF.prodMap hF
  have hJ : Measurable J := measurable_fst.prodMk (measurable_crossoverConeMatrixMul_pair (k+1))
  have hCross : μ.map G = μL.prod μR := by
    simpa only [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod] using
      congrArg (fun p : ProbabilityMeasure (X[k+1] × X[k+1]) ↦ (p : Measure (X[k+1] × X[k+1])))
        (crossoverFreeCholeskyState_disjoint_affine_rebase hT v k 0 u u 1 hu₀ hu₁ le_rfl)
  have hEq : L =ᵐ[μ] J ∘ H ∘ G := by
    filter_upwards [ae_crossoverFreeCholeskyState_fixed hT v k,
      ae_crossoverFreeCholeskyState_atIdentity hT v k] with x hx hInit
    let R (s : unitInterval) : M[k+1] := crossoverPositiveShearPathWeight (k+1) (x,s)
    have hZero : R 0=1 := (hx 0).trans hInit.2
    have hUnit : IsUnit (R u).det := isUnit_det_crossoverPositiveShearPathWeight (k+1) (x,u)
    have hA : F (A x) = x.2 u := by
      change (R 0)⁻¹*R (crossoverAffineTime 0 u hu₀.le 1) = _
      rw [crossoverAffineTime_one,hZero,inv_one,Matrix.one_mul]
      exact hx u
    have hB : F (A x)*F (B x) = x.2 1 := by
      change ((R 0)⁻¹*R (crossoverAffineTime 0 u hu₀.le 1))*
        ((R u)⁻¹*R (crossoverAffineTime u 1 hu₁.le 1)) = _
      rw [crossoverAffineTime_one,crossoverAffineTime_one,hZero,inv_one,Matrix.one_mul,
        ← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hUnit,Matrix.one_mul]
      exact hx 1
    exact Prod.ext hA.symm hB.symm
  simp only [crossoverFreeCholeskyTerminalLaw]
  change μ.map L = ((μL.map F).prod (μR.map F)).map J
  rw [Measure.map_prod_map _ _ hF hF,← hCross]
  change μ.map L = ((μ.map G).map H).map J
  rw [Measure.map_map hH hG,Measure.map_map hJ (hH.comp hG)]
  exact Measure.map_congr hEq

set_option maxHeartbeats 2700000 in
theorem map_crossoverFreeWeylConePathLaw_pair_terminal {T : ℝ} (hT : 0<T)
    (k : ℕ) (u : unitInterval) (hu₀ : 0<u) (hu₁ : u<1) :
    let hL := mul_pos hT (sub_pos.mpr hu₀)
    let hR := mul_pos hT (sub_pos.mpr hu₁)
    let v (i : ℕ) := ((k:ℝ)-2*i)/4
    (crossoverFreeWeylConePathLaw hT k : Measure P[k+1]).map (fun f ↦ (f u,f 1)) =
      (((crossoverFreeCholeskyTerminalLaw hL v k : Measure M[k+1]).prod
       (crossoverFreeCholeskyTerminalLaw hR v k : Measure M[k+1])).map
        (fun p ↦ (p.1*p.1ᴴ,(p.1*p.2)*(p.1*p.2)ᴴ))) := by
  intro hL hR v
  let E (f : P[k+1]) : M[k+1] × M[k+1] := (f u,f 1)
  let F := crossoverCholeskyConeReadout (k+1)
  let J (a : M[k+1]) := a*aᴴ
  let G (p : M[k+1] × M[k+1]) := (p.1,p.1*p.2)
  let W (p : M[k+1] × M[k+1]) := (J p.1,J p.2)
  let R (x : X[k+1]) : M[k+1] × M[k+1] := (x.2 u,x.2 1)
  let μ := (crossoverFreeCholeskyState hT v k : Measure X[k+1])
  let A := (crossoverFreeCholeskyTerminalLaw hL v k : Measure M[k+1])
  let B := (crossoverFreeCholeskyTerminalLaw hR v k : Measure M[k+1])
  have hE : Measurable E := (continuous_eval_const u).measurable.prodMk
    (continuous_eval_const (1:unitInterval)).measurable
  have hF : Measurable F := (continuous_crossoverCholeskyConeReadout (k+1)).measurable
  have hG : Measurable G := measurable_fst.prodMk (measurable_crossoverConeMatrixMul_pair (k+1))
  have hJ : Measurable J := (continuous_id.matrix_mul continuous_id.matrix_conjTranspose).measurable
  have hW : Measurable W := hJ.prodMap hJ
  have hU (t : unitInterval) : Measurable (fun x : X[k+1] ↦ (x.2 t : M[k+1])) := by
    apply Measurable.of_eval_matrix
    intro i j
    have hE : Continuous (fun x : X[k+1] ↦ (x.2 t : M[k+1])) :=
      (continuous_eval_const t).comp continuous_snd
    exact (hE.matrix_elem i j).measurable
  have hR' : Measurable R := (hU u).prodMk (hU 1)
  have hEq : E ∘ F =ᵐ[μ] W ∘ R := by
    filter_upwards [ae_crossoverFreeCholeskyState_fixed hT v k] with x hx
    have he (t : unitInterval) : F x t = J (x.2 t) := by
      change crossoverPositiveShearPathWeight (k+1) (x,t) *
        (crossoverPositiveShearPathWeight (k+1) (x,t))ᴴ = _
      rw [hx t]
    exact Prod.ext (he u) (he 1)
  change (μ.map F).map E = (A.prod B).map (W ∘ G)
  have hP := map_crossoverFreeCholeskyState_pair_terminal hT v k u hu₀ hu₁
  change μ.map R = (A.prod B).map G at hP
  rw [Measure.map_map hE hF,Measure.map_congr hEq,← Measure.map_map hW hR',hP,Measure.map_map hW hG]

end NHBandPoisson
