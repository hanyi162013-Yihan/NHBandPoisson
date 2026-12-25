module

public import NHBandPoisson.CrossoverFrameCurrentShearSplit

/-! The frozen lower frame and current diagonal are read directly
from the factor that excludes the current shear driver. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder

namespace NHBandPoisson

local notation "E[" n "]" => EuclideanSpace ℝ (Fin (n + 1))
local notation "D[" k "," n "]" => EuclideanSpace ℝ (((Fin n × Fin k) ⊕ Fin k) × Fin 2)
local notation "P[" n "," k "]" => CrossoverHierarchicalFrameDrivers n k
local notation "A[" k "," n "]" => (Fin n → HermitianMatrixCoordinates k) × (Fin n → ℝ)

def crossoverFrameOtherDriverBase (n k : ℕ) :
    (m : ℕ) → CrossoverFrameOtherDrivers n k m → P[n,k] × E[n]
  | 0 => id
  | m + 1 => fun p ↦ crossoverFrameOtherDriverBase n k m p.1

theorem measurePreserving_crossoverFrameOtherDriverBase (n k : ℕ) (q W : ℝ) :
    ∀ m, MeasurePreserving (crossoverFrameOtherDriverBase n k m)
      (crossoverFrameOtherDriverLaw n k q W m)
      ((crossoverHierarchicalFrameDriverLaw n q W k).prod (quadraticRingReferenceGaussian q W (n + 1)))
  | 0 => MeasurePreserving.id _
  | m + 1 => by
    let μ := crossoverFrameOtherDriverLaw n k q W m
    let ν := (quadraticRingReferenceGaussian q W (n + 1)).prod
      (gaussianProperComplex (ginibreFrameReindexedRowCovariance (k := k + 1 + m)
        (ginibreCyclicComplexRowCovariance n q W)))
    let _ : IsProbabilityMeasure ν := by unfold ν quadraticRingReferenceGaussian gaussianProperComplex; infer_instance
    have h : MeasurePreserving Prod.fst (μ.prod ν) μ := measurePreserving_fst
    exact (measurePreserving_crossoverFrameOtherDriverBase n k q W m).comp h

theorem crossoverHierarchicalFrameDriverPrefix_currentShearSplit_symm (n k : ℕ) :
    ∀ (m : ℕ) (p : CrossoverFrameOtherDrivers n k m) (z : D[k,n]),
      crossoverHierarchicalFrameDriverPrefix n (k + 1) m ((crossoverFrameCurrentShearSplit n k m).symm (p, z)) =
        ((crossoverFrameOtherDriverBase n k m p).1, ((crossoverFrameOtherDriverBase n k m p).2, z))
  | 0 => fun _ _ ↦ rfl
  | m + 1 => fun p z ↦ crossoverHierarchicalFrameDriverPrefix_currentShearSplit_symm n k m p.1 z

def crossoverFrameOtherFrozenDriverReadout {n k m : ℕ} (K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (p : CrossoverFrameOtherDrivers n k m) : A[k,n] :=
  let b := crossoverFrameOtherDriverBase n k m p
  ((crossoverHierarchicalFrameDriverReadout K k b.1).1, crossoverCoupledFreeDiagonal b.2)

theorem measurePreserving_crossoverFrameOtherFrozenDriverReadout (n k m : ℕ) (q W : ℝ)
    (hK : (ginibreCyclicComplexRowCovariance n q W).PosDef) :
    let K := ginibreCyclicComplexRowCovariance n q W
    let μ := ginibreFrameHierarchicalLaw n q W hK k
    let ν := ginibreScalarTangentFreeLaw n q W
    MeasurePreserving (crossoverFrameOtherFrozenDriverReadout (k := k) (m := m) K)
      (crossoverFrameOtherDriverLaw n k q W m) (μ.prod ν) := by
  intro K μ ν
  let ρ := crossoverHierarchicalFrameDriverLaw n q W k
  let η := quadraticRingReferenceGaussian q W (n + 1)
  let T (p : P[n,k]) := (crossoverHierarchicalFrameDriverReadout K k p).1
  let U := crossoverCoupledFreeDiagonal (n := n)
  let _ : IsProbabilityMeasure ρ := isProbabilityMeasure_crossoverHierarchicalFrameDriverLaw n q W k
  let _ : IsProbabilityMeasure η := by unfold η quadraticRingReferenceGaussian; infer_instance
  have hT : MeasurePreserving T ρ μ := by
    refine ⟨measurable_fst.comp (measurable_crossoverHierarchicalFrameDriverReadout K k), ?_⟩
    change ρ.map (Prod.fst ∘ crossoverHierarchicalFrameDriverReadout K k) = μ
    rw [← Measure.map_map measurable_fst (measurable_crossoverHierarchicalFrameDriverReadout K k),
      show ρ.map (crossoverHierarchicalFrameDriverReadout K k) = _ from
        map_crossoverHierarchicalFrameDriverReadout n q W hK k]
    exact map_fst_crossoverHierarchicalFrameCoupling n q W hK k
  have hU : MeasurePreserving U η ν :=
    ⟨measurable_crossoverCoupledFreeDiagonal n, map_crossoverCoupledFreeDiagonal_eq_freeLaw n q W⟩
  exact (hT.prod hU).comp (measurePreserving_crossoverFrameOtherDriverBase n k q W m)

end NHBandPoisson
