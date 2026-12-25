module

public import NHBandPoisson.CrossoverConeActualGaussianTangentAgreement

/-! Uniformly meshed free products and the isotropic Gaussian products
give an explicit finite-time weak convergence criterion for angular symmetry. -/

@[expose] public noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory Unitary
open scoped Matrix.Norms.Elementwise Topology

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "U[" k "]" => ComplexUnitary (Fin k)

theorem crossoverFreeWeylConeTerminalLaw_eq_gram_mesh_product {T : ℝ} (hT : 0 < T)
    (k n : ℕ) :
    let v (i : ℕ) := ((k:ℝ)-2*i)/4
    let t := T/(n+1:ℕ)
    let ht : 0<t := div_pos hT (by positivity)
    crossoverFreeWeylConeTerminalLaw hT k =
      (crossoverConeFactorProductLaw (crossoverFreeCholeskyTerminalLaw ht v k) (n+1)).map
        crossoverConeGramReadout := by
  intro v t ht
  rw [crossoverConeFactorProductLaw_freeCholesky ht k v n]
  have he : ((n+1:ℕ):ℝ)*t = T := by
    unfold t
    have hN : ((n+1:ℕ):ℝ) ≠ 0 := by positivity
    field_simp
  have hF {S : ℝ} (hS : 0 < S) (h : S = T) :
      crossoverFreeCholeskyTerminalLaw hS v k = crossoverFreeCholeskyTerminalLaw hT v k := by
    subst S
    rfl
  rw [hF _ he,crossoverFreeWeylConeTerminalLaw_eq_gram_map]
  rfl

def crossoverConeIsotropicMeshGramLaw {T : ℝ} (hT : 0 < T) (k n : ℕ) : ProbabilityMeasure M[k+1] :=
  let t := T/(n+1:ℕ)
  let ht : 0<t := div_pos hT (by positivity)
  (crossoverConeFactorProductLaw (crossoverConeIsotropicGaussianFactorLaw k ht) (n+1)).map
    crossoverConeGramReadout

theorem map_crossoverConeIsotropicMeshGramLaw_unitary {T : ℝ} (hT : 0 < T)
    (k n : ℕ) (u : U[k+1]) :
    (crossoverConeIsotropicMeshGramLaw hT k n : Measure M[k+1]).map
      (crossoverConeFactorCongruence u.val) =
      crossoverConeIsotropicMeshGramLaw hT k n :=
  map_crossoverConeIsotropicGaussianFactorProductLaw_gram_unitary k
    (div_pos hT (by positivity : 0 < ((n+1 : ℕ) : ℝ))) (n+1) u

theorem map_crossoverFreeWeylConeTerminalLaw_unitary_of_isotropic_mesh_limit {T : ℝ} (hT : 0 < T)
    (k : ℕ)
    (h : Tendsto (crossoverConeIsotropicMeshGramLaw hT k) atTop (𝓝 (crossoverFreeWeylConeTerminalLaw hT k)))
    (u : U[k+1]) :
    (crossoverFreeWeylConeTerminalLaw hT k : Measure M[k+1]).map (crossoverConeFactorCongruence u.val) =
      crossoverFreeWeylConeTerminalLaw hT k :=
  map_crossoverConeFactorCongruence_eq_of_tendsto_invariant _ _ h
    (fun n ↦ map_crossoverConeIsotropicMeshGramLaw_unitary hT k n) u

end NHBandPoisson
