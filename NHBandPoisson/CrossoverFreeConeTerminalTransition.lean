module

public import NHBandPoisson.CrossoverFreeCholeskyTerminalSemigroup

/-! On the cone, a new free increment acts by congruence with
the Cholesky factor of the preceding state. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)

def crossoverFreeWeylConeTerminalLaw {T : ℝ} (hT : 0<T) (k : ℕ) : ProbabilityMeasure M[k+1] :=
  (crossoverFreeWeylConePathLaw hT k).map (fun f ↦ f 1)

private theorem measurable_matrix_gram (k : ℕ) : Measurable (fun A : M[k] ↦ A*Aᴴ) := by
  apply Measurable.of_eval_matrix
  intro i j
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply]
  exact Finset.measurable_sum _ fun l _ ↦ measurable_id.eval_matrix.mul
    (continuous_star.measurable.comp measurable_id.eval_matrix)

private theorem measurable_matrix_congruence (k : ℕ) :
    Measurable (fun p : M[k]×M[k] ↦ (p.1*p.2)*p.1ᴴ) := by
  have hMul {f g : M[k]×M[k]→M[k]} (hf : Measurable f) (hg : Measurable g) :
      Measurable (fun x ↦ f x*g x) := by
    apply Measurable.of_eval_matrix
    intro i j
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun l _ ↦ hf.eval_matrix.mul hg.eval_matrix
  apply hMul (hMul measurable_fst measurable_snd)
  apply Measurable.of_eval_matrix
  intro i j
  simp only [Matrix.conjTranspose_apply]
  exact continuous_star.measurable.comp measurable_fst.eval_matrix

theorem crossoverFreeWeylConeTerminalLaw_eq_gram_map {T : ℝ} (hT : 0<T) (k : ℕ) :
    let v (i : ℕ) := ((k:ℝ)-2*i)/4
    crossoverFreeWeylConeTerminalLaw hT k=
      (crossoverFreeCholeskyTerminalLaw hT v k).map (fun A ↦ A*Aᴴ) := by
  intro v
  let μ := (crossoverFreeCholeskyState hT v k:Measure X[k+1])
  let F (x : X[k+1]) : M[k+1] := x.2 1
  let E (f : C(unitInterval,M[k+1])) := f 1
  let G (A : M[k+1]) := A*Aᴴ
  let C := crossoverCholeskyConeReadout (k+1)
  have hF : Measurable F := ((continuous_eval_const (1:unitInterval)).comp continuous_snd).measurable
  have hE : Measurable E := (continuous_eval_const (1:unitInterval)).measurable
  have hC : Measurable C := (continuous_crossoverCholeskyConeReadout (k+1)).measurable
  have hG : Measurable G := measurable_matrix_gram (k+1)
  apply ProbabilityMeasure.toMeasure_injective
  simp only [crossoverFreeWeylConeTerminalLaw,crossoverFreeWeylConePathLaw,crossoverFreeWeylCholeskyState,
    crossoverFreeCholeskyTerminalLaw,ProbabilityMeasure.toMeasure_map]
  change (μ.map C).map E=(μ.map F).map G
  rw [Measure.map_map hE hC,Measure.map_map hG hF]
  apply Measure.map_congr
  filter_upwards [ae_crossoverFreeCholeskyState_fixed hT v k] with x hx
  change crossoverPositiveShearPathWeight (k+1) (x,1)*(crossoverPositiveShearPathWeight (k+1) (x,1))ᴴ=F x*(F x)ᴴ
  rw [hx 1]

theorem crossoverFreeWeylConeTerminalLaw_congruence_transition {S T : ℝ} (hS : 0<S) (hT : 0<T) (k : ℕ) :
    let v (i : ℕ) := ((k:ℝ)-2*i)/4
    crossoverFreeWeylConeTerminalLaw (add_pos hS hT) k=
      ((crossoverFreeCholeskyTerminalLaw hS v k).prod (crossoverFreeWeylConeTerminalLaw hT k)).map
        (fun p : M[k+1]×M[k+1] ↦ (p.1*p.2)*p.1ᴴ) := by
  intro v
  rw [crossoverFreeWeylConeTerminalLaw_eq_gram_map,crossoverFreeWeylConeTerminalLaw_eq_gram_map,
    crossoverFreeCholeskyTerminalLaw_semigroup hS hT]
  let μ := (crossoverFreeCholeskyTerminalLaw hS v k:Measure M[k+1])
  let ν := (crossoverFreeCholeskyTerminalLaw hT v k:Measure M[k+1])
  let A (p : M[k+1]×M[k+1]) := p.1*p.2
  let G (x : M[k+1]) := x*xᴴ
  let B (p : M[k+1]×M[k+1]) := (p.1*p.2)*p.1ᴴ
  have hG : Measurable G := measurable_matrix_gram (k+1)
  have hA : Measurable A := by
    apply Measurable.of_eval_matrix
    intro i j
    simp only [A,Matrix.mul_apply]
    exact Finset.measurable_sum _ fun l _ ↦ measurable_fst.eval_matrix.mul measurable_snd.eval_matrix
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod]
  change ((μ.prod ν).map A).map G=(μ.prod (ν.map G)).map B
  nth_rw 2 [← Measure.map_id (μ:=μ)]
  rw [Measure.map_prod_map _ _ measurable_id hG,Measure.map_map hG hA,
    Measure.map_map (measurable_matrix_congruence (k+1)) (measurable_id.prodMap hG)]
  congr 1
  funext p
  change (p.1*p.2)*(p.1*p.2)ᴴ=(p.1*(p.2*p.2ᴴ))*p.1ᴴ
  simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]

end NHBandPoisson
