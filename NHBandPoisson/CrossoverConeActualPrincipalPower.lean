module

public import NHBandPoisson.CrossoverConePrincipalPower
public import NHBandPoisson.CrossoverCholeskyIndependentDiagPaths
public import NHBandPoisson.CrossoverCholeskyDiagonalEvaluation

/-! Independent Cholesky log diagonals give the exact joint Gaussian law
of the free cone's principal determinant differences. -/

public noncomputable section

open Function Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "V[" k "]" => Fin k → ℝ
local notation "P" => C(unitInterval,ℝ)
local notation "Z[" k "]" => C(unitInterval,V[k]) × C(unitInterval,Fin k → Fin k → ℂ)

set_option maxHeartbeats 2500000 in
theorem map_crossoverFreeWeylConeTerminalLaw_principalLogDiagonal {T : ℝ} (hT : 0<T) (k : ℕ) :
    (crossoverFreeWeylConeTerminalLaw hT k : Measure M[k+1]).map
      (crossoverConePrincipalLogDiagonal (k+1)) =
      Measure.pi (fun i : Fin (k+1) ↦ gaussianReal (T*((k:ℝ)/2-i.val)) T.toNNReal) := by
  let v (i : ℕ) := ((k:ℝ)-2*i)/4
  let μ := (crossoverFreeCholeskyState hT v k : Measure Z[k+1])
  let B (p : Z[k+1]) : M[k+1] := p.2 1
  let G (A : M[k+1]) := A*Aᴴ
  let L := crossoverConePrincipalLogDiagonal (k+1)
  let H := crossoverCholeskyLogHistories (k+1)
  let E (q : P) := 2*q 1
  let F (q : Fin (k+1) → P) (i : Fin (k+1)) := E (q i)
  have hB : Measurable B := ((continuous_eval_const (1:unitInterval)).comp continuous_snd).measurable
  have hG : Measurable G := (continuous_id.matrix_mul continuous_id.matrix_conjTranspose).measurable
  have hL : Measurable L := measurable_crossoverConePrincipalLogDiagonal (k+1)
  have hH := (continuous_crossoverCholeskyLogHistories (k+1)).measurable
  have hE : Measurable E := (continuous_eval_const (1:unitInterval)).measurable.const_mul _
  have hF : Measurable F := Measurable.of_eval fun i ↦ hE.comp (measurable_pi_apply i)
  rw [crossoverFreeWeylConeTerminalLaw_eq_gram_map,ProbabilityMeasure.toMeasure_map,
    crossoverFreeCholeskyTerminalLaw]
  change (((crossoverFreeCholeskyState hT v k).map B : Measure M[k+1]).map G).map L = _
  rw [ProbabilityMeasure.toMeasure_map]
  change ((μ.map B).map G).map L = _
  rw [Measure.map_map hG hB,Measure.map_map hL (hG.comp hB)]
  have hEq : L ∘ (G ∘ B) =ᵐ[μ] F ∘ (H ∘ Prod.fst) := by
    filter_upwards [ae_crossoverFreeCholeskyState_fixed hT v k] with x hx
    have hTri := (crossoverPositiveShearPathWeight_lower_and_diag (k+1) (x,1)).1
    rw [hx 1] at hTri
    have hEqDiag (i : Fin (k+1)) : x.2 1 i i = (Real.exp (x.1 1 i):ℂ) := by
      rw [← hx 1]
      simp only [crossoverPositiveShearPathWeight,lt_irrefl,ite_false,ite_true]
    have hPos (i : Fin (k+1)) : 0 < B x i i := by
      change 0 < x.2 1 i i
      rw [hEqDiag i]
      exact Complex.pos_iff.mpr ⟨Real.exp_pos _,rfl⟩
    change crossoverConePrincipalLogDiagonal (k+1) (B x*(B x)ᴴ) = F (H x.1)
    rw [crossoverConePrincipalLogDiagonal_gram_of_lower hTri hPos]
    funext i
    change 2*Real.log (x.2 1 i i).re = 2*x.1 1 i
    rw [hEqDiag i,Complex.ofReal_re,Real.log_exp]
  rw [Measure.map_congr hEq,← Measure.map_map hF (hH.comp measurable_fst),
    ← Measure.map_map hH measurable_fst]
  have hHist : (μ.map Prod.fst).map H =
      Measure.pi (fun i : Fin (k+1) ↦ (crossoverCholeskyDiagonalFreePathLaw T (v i.val):Measure P)) := by
    simpa only [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_pi,μ,H] using
      congrArg (fun p : ProbabilityMeasure (Fin (k+1) → P) ↦ (p : Measure (Fin (k+1) → P)))
        (map_crossoverFreeCholeskyState_logHistories hT v k)
  rw [hHist]
  change (Measure.pi (fun i : Fin (k+1) ↦
    (crossoverCholeskyDiagonalFreePathLaw T (v i.val):Measure P))).map (fun q i ↦ E (q i)) = _
  rw [Measure.pi_map_pi (fun _ ↦ hE.aemeasurable)]
  congr 1
  funext i
  unfold E
  rw [map_crossoverCholeskyDiagonalFreePathLaw_doubleEval hT.le]
  change gaussianReal (2*T*v i.val*1) (T*1).toNNReal = _
  congr 1
  · unfold v
    ring
  · rw [mul_one]

theorem integral_crossoverFreeWeylConeTerminalLaw_principalPower {T : ℝ} (hT : 0<T)
    (k : ℕ) (s : V[k+1]) :
    (∫ Q, crossoverConePrincipalPower s Q ∂(crossoverFreeWeylConeTerminalLaw hT k : Measure M[k+1])) =
      Real.exp (T/2*∑ i, ((s i+((k:ℝ)/2-i.val))^2-((k:ℝ)/2-i.val)^2)) := by
  let μ := (crossoverFreeWeylConeTerminalLaw hT k : Measure M[k+1])
  let D := crossoverConePrincipalLogDiagonal (k+1)
  let d (i : Fin (k+1)) : ℝ := (k:ℝ)/2-i.val
  let ν (i : Fin (k+1)) := gaussianReal (T*d i) T.toNNReal
  let f (y : V[k+1]) := Real.exp (∑ i, s i*y i)
  have hf : Measurable f := Real.measurable_exp.comp
    (Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).const_mul _)
  have hD : Measurable D := measurable_crossoverConePrincipalLogDiagonal (k+1)
  change (∫ Q, f (D Q) ∂μ) = _
  rw [← integral_map hD.aemeasurable hf.aestronglyMeasurable,
    map_crossoverFreeWeylConeTerminalLaw_principalLogDiagonal hT k]
  change (∫ y, f y ∂Measure.pi ν) = _
  simp only [f,Real.exp_sum]
  rw [integral_fintype_prod_eq_prod (fun i y ↦ Real.exp (s i*y))]
  have h (i : Fin (k+1)) : (∫ y, Real.exp (s i*y) ∂ν i) =
      Real.exp (T/2*((s i+d i)^2-(d i)^2)) := by
    change mgf (fun y ↦ y) (ν i) (s i) = _
    rw [mgf_fun_id_gaussianReal,Real.coe_toNNReal _ hT.le]
    unfold d
    ring_nf
  simp_rw [h,← Real.exp_sum,← Finset.mul_sum]
  rfl

end NHBandPoisson
