module

public import NHBandPoisson.CrossoverFrameFrozenDriverLaw

/-! A lower frozen row and any higher free row can be read from
the same recursive sample with the required product law. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder

namespace NHBandPoisson

local notation "D[" k "," n "]" => EuclideanSpace ℝ (((Fin n × Fin k) ⊕ Fin k) × Fin 2)
local notation "A[" k "," n "]" => (Fin n → HermitianMatrixCoordinates k) × (Fin n → ℝ)

def crossoverHierarchicalFrameDriverPrefix (n k : ℕ) :
    (m : ℕ) → CrossoverHierarchicalFrameDrivers n (k + m) → CrossoverHierarchicalFrameDrivers n k
  | 0 => id
  | m + 1 => fun p ↦ crossoverHierarchicalFrameDriverPrefix n k m p.1

theorem measurePreserving_crossoverHierarchicalFrameDriverPrefix (n k : ℕ) (q W : ℝ) :
    ∀ m, MeasurePreserving (crossoverHierarchicalFrameDriverPrefix n k m)
      (crossoverHierarchicalFrameDriverLaw n q W (k + m))
      (crossoverHierarchicalFrameDriverLaw n q W k)
  | 0 => MeasurePreserving.id _
  | m + 1 => by
    let h := k + m
    let μ := crossoverHierarchicalFrameDriverLaw n q W h
    let ν := (quadraticRingReferenceGaussian q W (n + 1)).prod
      (gaussianProperComplex (ginibreFrameReindexedRowCovariance (k := h)
        (ginibreCyclicComplexRowCovariance n q W)))
    let _ : IsProbabilityMeasure ν := by unfold ν quadraticRingReferenceGaussian gaussianProperComplex; infer_instance
    have hp : MeasurePreserving Prod.fst (μ.prod ν) μ := measurePreserving_fst
    exact (measurePreserving_crossoverHierarchicalFrameDriverPrefix n k q W m).comp hp

def crossoverHierarchicalFrameHigherDriverReadout (n k m : ℕ)
    (K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (p : CrossoverHierarchicalFrameDrivers n (k + 1 + m + 1)) :
    A[k,n] × (D[k,n] × D[k+1+m,n]) :=
  let lower := crossoverHierarchicalFrameDriverPrefix n (k + 1) m p.1
  let r := crossoverHierarchicalFrameFrozenDriverReadout (k := k) K lower
  (r.1, (r.2, p.2.2))

theorem measurePreserving_crossoverHierarchicalFrameHigherDriverReadout (n k m : ℕ) (q W : ℝ)
    (hK : (ginibreCyclicComplexRowCovariance n q W).PosDef) :
    let K := ginibreCyclicComplexRowCovariance n q W
    let θ := (ginibreFrameHierarchicalLaw n q W hK k).prod (ginibreScalarTangentFreeLaw n q W)
    let μ := gaussianProperComplex (ginibreFrameReindexedRowCovariance (k := k) K)
    let ν := gaussianProperComplex (ginibreFrameReindexedRowCovariance (k := k + 1 + m) K)
    MeasurePreserving (crossoverHierarchicalFrameHigherDriverReadout n k m K)
      (crossoverHierarchicalFrameDriverLaw n q W (k + 1 + m + 1)) (θ.prod (μ.prod ν)) := by
  intro K θ μ ν
  let h := k + 1 + m
  let μlow := crossoverHierarchicalFrameDriverLaw n q W (k + 1)
  let μfull := crossoverHierarchicalFrameDriverLaw n q W h
  let η := quadraticRingReferenceGaussian q W (n + 1)
  let R := crossoverHierarchicalFrameFrozenDriverReadout (k := k) K
  let T := crossoverHierarchicalFrameDriverPrefix n (k + 1) m
  let _ : IsProbabilityMeasure μfull := isProbabilityMeasure_crossoverHierarchicalFrameDriverLaw n q W h
  let _ : IsProbabilityMeasure η := by unfold η quadraticRingReferenceGaussian; infer_instance
  let _ : IsProbabilityMeasure μ := by unfold μ gaussianProperComplex; infer_instance
  let _ : IsProbabilityMeasure ν := by unfold ν gaussianProperComplex; infer_instance
  have hT : MeasurePreserving T μfull μlow := measurePreserving_crossoverHierarchicalFrameDriverPrefix n (k + 1) q W m
  have hR : MeasurePreserving R μlow (θ.prod μ) :=
    ⟨measurable_crossoverHierarchicalFrameFrozenDriverReadout K,
      map_crossoverHierarchicalFrameFrozenDriverReadout q W hK⟩
  have hP : MeasurePreserving (Prod.snd : _ × D[h,n] → _) (η.prod ν) ν := measurePreserving_snd
  have hA := measurePreserving_prodAssoc θ μ ν
  change MeasurePreserving (MeasurableEquiv.prodAssoc ∘ Prod.map (R ∘ T) Prod.snd)
    (μfull.prod (η.prod ν)) (θ.prod (μ.prod ν))
  exact hA.comp ((hR.comp hT).prod hP)

end NHBandPoisson
