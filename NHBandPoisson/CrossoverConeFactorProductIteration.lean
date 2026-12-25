module

public import NHBandPoisson.CrossoverConeIsotropicFactorProducts

/-! Isotropic Gram products remain isotropic through arbitrary finite
iteration and under weak limits. The actual free factors form the same
multiplicative convolution powers on a uniform mesh. -/

@[expose] public noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory Unitary
open scoped Matrix.Norms.Elementwise Topology

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "U[" k "]" => ComplexUnitary (Fin k)

local instance (k : ℕ) : MeasurableMul₂ M[k] := ⟨measurable_crossoverConeMatrixProduct k⟩

def crossoverConeFactorProductLaw {k : ℕ} (ν : ProbabilityMeasure M[k]) :
    ℕ → ProbabilityMeasure M[k]
  | 0 => diracProba 1
  | n+1 => ⟨(crossoverConeFactorProductLaw ν n : Measure M[k]) ∗ₘ (ν : Measure M[k]),inferInstance⟩

private theorem measurableSet_crossoverConeMatrix_isUnit (k : ℕ) :
    MeasurableSet {A : M[k] | IsUnit A} := by
  have h : {A : M[k] | IsUnit A} = {A | A.det ≠ 0} := by
    ext A
    exact (Matrix.isUnit_iff_isUnit_det A).trans isUnit_iff_ne_zero
  rw [h]
  exact (isClosed_eq continuous_id.matrix_det continuous_const).measurableSet.compl

theorem ae_crossoverConeFactorProductLaw_isUnit {k : ℕ} (ν : ProbabilityMeasure M[k])
    (hν : ∀ᵐ A ∂(ν : Measure M[k]), IsUnit A) (n : ℕ) :
    ∀ᵐ A ∂(crossoverConeFactorProductLaw ν n : Measure M[k]), IsUnit A := by
  induction n with
  | zero =>
    change ∀ᵐ A ∂Measure.dirac (1 : M[k]), IsUnit A
    exact (ae_dirac_iff (measurableSet_crossoverConeMatrix_isUnit k)).mpr isUnit_one
  | succ n ih =>
    let μ := (crossoverConeFactorProductLaw ν n : Measure M[k])
    let f (p : M[k] × M[k]) := p.1*p.2
    have hF : Measurable f := measurable_crossoverConeMatrixProduct k
    change ∀ᵐ A ∂(μ.prod (ν : Measure M[k])).map f, IsUnit A
    have hS : MeasurableSet {p : M[k] × M[k] | IsUnit (f p)} :=
      hF (measurableSet_crossoverConeMatrix_isUnit k)
    rw [ae_map_iff hF.aemeasurable (measurableSet_crossoverConeMatrix_isUnit k),Measure.ae_prod_iff_ae_ae hS]
    exact ih.mono fun a ha ↦ hν.mono fun b hb ↦ ha.mul hb

theorem map_crossoverConeFactorProductLaw_gram_unitary (k : ℕ)
    (ν : ProbabilityMeasure M[k+1]) (hUnit : ∀ᵐ A ∂(ν : Measure M[k+1]), IsUnit A)
    (hInv : ∀ u : U[k+1], ((ν : Measure M[k+1]).map crossoverConeGramReadout).map
      (crossoverConeFactorCongruence u.val) = (ν : Measure M[k+1]).map crossoverConeGramReadout)
    (n : ℕ) (u : U[k+1]) :
    ((crossoverConeFactorProductLaw ν n : Measure M[k+1]).map crossoverConeGramReadout).map
      (crossoverConeFactorCongruence u.val) =
      (crossoverConeFactorProductLaw ν n : Measure M[k+1]).map crossoverConeGramReadout := by
  induction n generalizing u with
  | zero =>
    change ((Measure.dirac (1 : M[k+1])).map crossoverConeGramReadout).map
      (crossoverConeFactorCongruence u.val) = _
    have hG : crossoverConeGramReadout (1 : M[k+1]) = 1 := by simp [crossoverConeGramReadout]
    have hU : crossoverConeFactorCongruence u.val (1 : M[k+1]) = 1 := by
      change (u.val*1)*u.valᴴ = 1
      rw [Matrix.mul_one]
      exact Matrix.mem_unitaryGroup_iff.mp u.property
    rw [show (crossoverConeFactorProductLaw ν 0 : Measure M[k+1]) = Measure.dirac 1 from rfl,
      Measure.map_dirac' (measurable_crossoverConeGramReadout (k+1)),hG,
      Measure.map_dirac' (measurable_crossoverConeFactorCongruence u.val),hU]
  | succ n ih =>
    exact map_crossoverConeGram_mconv_unitary_invariant k _ _
      (ae_crossoverConeFactorProductLaw_isUnit ν hUnit n) ih hInv u

theorem map_crossoverConeFactorCongruence_eq_of_tendsto_invariant {k : ℕ}
    (ν : ℕ → ProbabilityMeasure M[k]) (μ : ProbabilityMeasure M[k])
    (hν : Tendsto ν atTop (𝓝 μ))
    (hInv : ∀ n (u : U[k]), (ν n : Measure M[k]).map (crossoverConeFactorCongruence u.val) = ν n)
    (u : U[k]) :
    (μ : Measure M[k]).map (crossoverConeFactorCongruence u.val) = μ := by
  let : BorelSpace M[k] := inferInstanceAs (BorelSpace (Fin k → Fin k → ℂ))
  let : TopologicalSpace.PseudoMetrizableSpace M[k] :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin k → Fin k → ℂ))
  let f := crossoverConeFactorCongruence u.val
  have hC := (ProbabilityMeasure.continuous_map f.continuous).continuousAt.tendsto.comp hν
  have hEq (n : ℕ) : (ν n).map f = ν n := by
    apply ProbabilityMeasure.toMeasure_injective
    exact hInv n u
  have h' : Tendsto (fun n ↦ (ν n).map f) atTop (𝓝 μ) := hν.congr fun n ↦ (hEq n).symm
  exact congrArg (fun m : ProbabilityMeasure M[k] ↦ (m : Measure M[k])) (tendsto_nhds_unique hC h')

private theorem crossoverFreeCholeskyTerminalLaw_congr_time {S T : ℝ} (hS : 0 < S) (hT : 0 < T)
    (h : S = T) (v : ℕ → ℝ) (k : ℕ) :
    crossoverFreeCholeskyTerminalLaw hS v k = crossoverFreeCholeskyTerminalLaw hT v k := by
  subst T
  rfl

set_option maxHeartbeats 1600000 in
theorem crossoverConeFactorProductLaw_freeCholesky {t : ℝ} (ht : 0 < t) (k : ℕ) (v : ℕ → ℝ) (n : ℕ) :
    crossoverConeFactorProductLaw (crossoverFreeCholeskyTerminalLaw ht v k) (n+1) =
      crossoverFreeCholeskyTerminalLaw (show 0 < (n+1 : ℕ)*t from mul_pos (by positivity) ht) v k := by
  let ν := crossoverFreeCholeskyTerminalLaw ht v k
  induction n with
  | zero =>
    apply ProbabilityMeasure.toMeasure_injective
    change Measure.dirac 1 ∗ₘ (ν : Measure M[k+1]) =
      (crossoverFreeCholeskyTerminalLaw (show 0 < (0+1 : ℕ)*t from mul_pos (by positivity) ht) v k : Measure M[k+1])
    rw [Measure.dirac_one_mconv]
    exact congrArg (fun m : ProbabilityMeasure M[k+1] ↦ (m : Measure M[k+1]))
      (crossoverFreeCholeskyTerminalLaw_congr_time ht _ (by norm_num) v k)
  | succ n ih =>
    apply ProbabilityMeasure.toMeasure_injective
    let t₀ : ℝ := (n+1 : ℕ)*t
    have ht₀ : 0 < t₀ := mul_pos (by positivity) ht
    change ((crossoverConeFactorProductLaw ν (n+1) : Measure M[k+1]) ∗ₘ (ν : Measure M[k+1])) =
      (crossoverFreeCholeskyTerminalLaw (show 0 < (n+1+1 : ℕ)*t from mul_pos (by positivity) ht) v k : Measure M[k+1])
    rw [ih]
    have hLaw := crossoverFreeCholeskyTerminalLaw_semigroup ht₀ ht v k
    have h := congrArg (fun μ : ProbabilityMeasure M[k+1] ↦ (μ : Measure M[k+1])) hLaw
    change (crossoverFreeCholeskyTerminalLaw (add_pos ht₀ ht) v k : Measure M[k+1]) =
      ((crossoverFreeCholeskyTerminalLaw ht₀ v k : Measure M[k+1]) ∗ₘ (ν : Measure M[k+1])) at h
    rw [← h]
    have he : t₀+t = (n+1+1 : ℕ)*t := by
      unfold t₀
      push_cast
      ring
    exact congrArg (fun m : ProbabilityMeasure M[k+1] ↦ (m : Measure M[k+1]))
      (crossoverFreeCholeskyTerminalLaw_congr_time (add_pos ht₀ ht) _ he v k)

end NHBandPoisson
