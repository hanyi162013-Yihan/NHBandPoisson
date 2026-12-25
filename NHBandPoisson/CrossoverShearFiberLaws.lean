module

public import NHBandPoisson.CrossoverMatrixShearMeshClosure
public import NHBandPoisson.CrossoverCyclicComplexShearFreezing

/-! The lattice and continuum free-shear laws for a fixed weight path. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "U[" k "]" => Fin k×Fin 2
local notation "D[" k "," l "]" => EuclideanSpace ℝ (Fin (l+1)×U[k])
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "V[" k "]" => C(unitInterval,EuclideanSpace ℝ U[k])

def crossoverCyclicComplexShearFiberLaw (k l : ℕ) (q W : ℝ) (w : unitInterval→M[k]) :
    ProbabilityMeasure V[k] :=
  let ν : ProbabilityMeasure D[k,l] :=
    ⟨multivariateGaussian 0 (crossoverCyclicProperComplexDriverCovariance k l q W),inferInstance⟩
  ν.map (crossoverGaussianBlockPrefixPath (fun i ↦
    gaussianComplexMatrixRealification (w (crossoverGridEndpoint l i.castSucc))ᴴ))

def crossoverBrownianShearMeshFiberLaw (k m : ℕ) (t : ℝ) (w : unitInterval→M[k]) :
    ProbabilityMeasure V[k] :=
  let Q := ProbabilityMeasure.pi (fun _ : U[k] ↦ crossoverBrownianFreeDriverLaw t)
  let a (i : Fin (m+1)) := crossoverGridEndpoint m i.castSucc
  let b (i : Fin (m+1)) := crossoverGridEndpoint m i.succ
  Q.map (crossoverMatrixMeshPath a b (fun i ↦ gaussianComplexMatrixRealification (w (a i))ᴴ))

end NHBandPoisson
