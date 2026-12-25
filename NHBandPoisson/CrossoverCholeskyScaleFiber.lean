module

public import NHBandPoisson.CrossoverCholeskyCommonScale
public import NHBandPoisson.CrossoverQuadraticProposalPinnedLimit

/-! The weighted Gaussian shear law, its endpoint covariance, and
the pinned return factor depend only on the relative log diagonals. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace NHBandPoisson

local notation "B" => C(unitInterval,ℝ)
local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)
local notation "V[" k "]" => C(unitInterval,EuclideanSpace ℝ (Fin k×Fin 2))
local notation "R[" k "]" => Matrix (Fin k×Fin 2) (Fin k×Fin 2) ℝ

theorem crossoverBrownianShearIntegratedGram_commonScale {k : ℕ} (s v : B) (x : X[k]) :
    crossoverBrownianShearIntegratedGram k (fun t ↦ crossoverTriangularShearWeight k
      ((crossoverCholeskyPathScale s x,s+v),t))=
    crossoverBrownianShearIntegratedGram k (fun t ↦ crossoverTriangularShearWeight k ((x,v),t)) :=
  congrArg (crossoverBrownianShearIntegratedGram k)
    (funext fun t ↦ crossoverTriangularShearWeight_commonScale s v x t)

theorem crossoverBrownianShearMeshFiberLaw_commonScale {k : ℕ}
    (m : ℕ) (T : ℝ) (s v : B) (x : X[k]) :
    crossoverBrownianShearMeshFiberLaw k m T (fun t ↦ crossoverTriangularShearWeight k
      ((crossoverCholeskyPathScale s x,s+v),t))=
    crossoverBrownianShearMeshFiberLaw k m T (fun t ↦ crossoverTriangularShearWeight k ((x,v),t)) :=
  congrArg (crossoverBrownianShearMeshFiberLaw k m T)
    (funext fun t ↦ crossoverTriangularShearWeight_commonScale s v x t)

theorem crossoverBrownianShearLimit_commonScale {k : ℕ}
    (T : ℝ) (s v : B) (x : X[k]) {μ ν : ProbabilityMeasure V[k]}
    (hμ : Tendsto (fun m ↦ crossoverBrownianShearMeshFiberLaw k m T
      (fun t ↦ crossoverTriangularShearWeight k ((crossoverCholeskyPathScale s x,s+v),t))) atTop (𝓝 μ))
    (hν : Tendsto (fun m ↦ crossoverBrownianShearMeshFiberLaw k m T
      (fun t ↦ crossoverTriangularShearWeight k ((x,v),t))) atTop (𝓝 ν)) :
    μ=ν :=
  tendsto_nhds_unique (hμ.congr fun m ↦ crossoverBrownianShearMeshFiberLaw_commonScale m T s v x) hν

theorem crossoverFreeCholeskyShearFiber_commonScale {k : ℕ} {T : ℝ} (hT : 0<T)
    (s v : B) (x : X[k]) :
    crossoverFreeCholeskyShearFiber k hT (crossoverCholeskyPathScale s x,s+v)=
      crossoverFreeCholeskyShearFiber k hT (x,v) :=
  crossoverBrownianShearLimit_commonScale (T/2) s v x
    (tendsto_crossoverFreeCholeskyShearFiber k hT _) (tendsto_crossoverFreeCholeskyShearFiber k hT _)

theorem crossoverShearEndpointDensityRatio_commonScale {k : ℕ} (T : ℝ)
    (s v : B) (x : X[k]) :
    crossoverShearEndpointDensity
      (T • crossoverBrownianShearIntegratedGram k (fun t ↦ crossoverTriangularShearWeight k
        ((crossoverCholeskyPathScale s x,s+v),t))) 0/crossoverShearEndpointDensity (T • (1:R[k])) 0=
    crossoverShearEndpointDensity
      (T • crossoverBrownianShearIntegratedGram k (fun t ↦ crossoverTriangularShearWeight k ((x,v),t)))
      0/crossoverShearEndpointDensity (T • (1:R[k])) 0 := by
  rw [crossoverBrownianShearIntegratedGram_commonScale]

end NHBandPoisson
