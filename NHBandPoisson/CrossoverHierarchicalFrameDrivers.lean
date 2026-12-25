module

public import NHBandPoisson.CrossoverHierarchicalFrameCoupling

/-! The recursive frame coupling can be read from one product
of independent rank drivers. This retains the free higher rows
while a lower shear projection is being replaced. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder

namespace NHBandPoisson

local notation "F[" k "," n "]" => Fin n → HermitianMatrixCoordinates k
local notation "E[" n "]" => EuclideanSpace ℝ (Fin (n + 1))
local notation "D[" k "," n "]" => EuclideanSpace ℝ (((Fin n × Fin k) ⊕ Fin k) × Fin 2)
local notation "U[" k "," n "]" => F[k,n] × F[k,n+1]

def CrossoverHierarchicalFrameDrivers (n : ℕ) : ℕ → Type
  | 0 => Unit
  | k + 1 => CrossoverHierarchicalFrameDrivers n k × (E[n] × D[k,n])

instance crossoverHierarchicalFrameDriversMeasurableSpace (n : ℕ) :
    ∀ k, MeasurableSpace (CrossoverHierarchicalFrameDrivers n k)
  | 0 => inferInstanceAs (MeasurableSpace Unit)
  | k + 1 =>
    let _ := crossoverHierarchicalFrameDriversMeasurableSpace n k
    inferInstanceAs (MeasurableSpace (CrossoverHierarchicalFrameDrivers n k × (E[n] × D[k,n])))

def crossoverHierarchicalFrameDriverLaw (n : ℕ) (q W : ℝ) :
    (k : ℕ) → Measure (CrossoverHierarchicalFrameDrivers n k)
  | 0 => Measure.dirac ()
  | k + 1 =>
    (crossoverHierarchicalFrameDriverLaw n q W k).prod
      ((quadraticRingReferenceGaussian q W (n + 1)).prod
        (gaussianProperComplex (ginibreFrameReindexedRowCovariance (k := k)
          (ginibreCyclicComplexRowCovariance n q W))))

theorem isProbabilityMeasure_crossoverHierarchicalFrameDriverLaw (n : ℕ) (q W : ℝ) :
    ∀ k, IsProbabilityMeasure (crossoverHierarchicalFrameDriverLaw n q W k)
  | 0 => inferInstanceAs (IsProbabilityMeasure (Measure.dirac ()))
  | k + 1 => by
    let _ := isProbabilityMeasure_crossoverHierarchicalFrameDriverLaw n q W k
    let _ : IsProbabilityMeasure (quadraticRingReferenceGaussian q W (n + 1)) := by
      unfold quadraticRingReferenceGaussian
      infer_instance
    let _ : IsProbabilityMeasure (gaussianProperComplex (ginibreFrameReindexedRowCovariance (k := k)
        (ginibreCyclicComplexRowCovariance n q W))) := by unfold gaussianProperComplex; infer_instance
    exact Measure.prod.instIsProbabilityMeasure (crossoverHierarchicalFrameDriverLaw n q W k)
      ((quadraticRingReferenceGaussian q W (n + 1)).prod
        (gaussianProperComplex (ginibreFrameReindexedRowCovariance (k := k)
          (ginibreCyclicComplexRowCovariance n q W))))

def crossoverHierarchicalFrameDriverReadout {n : ℕ} (K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    (k : ℕ) → CrossoverHierarchicalFrameDrivers n k → U[k,n]
  | 0 => fun _ ↦ (0, 0)
  | k + 1 => fun p ↦ crossoverHierarchicalFrameCoupledStep K (crossoverHierarchicalFrameDriverReadout K k p.1, p.2)

theorem measurable_crossoverHierarchicalFrameDriverReadout {n : ℕ}
    (K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    ∀ k, Measurable (crossoverHierarchicalFrameDriverReadout K k)
  | 0 => measurable_const
  | k + 1 => (measurable_crossoverHierarchicalFrameCoupledStep K).comp
    (((measurable_crossoverHierarchicalFrameDriverReadout K k).comp measurable_fst).prodMk measurable_snd)

theorem map_crossoverHierarchicalFrameDriverReadout (n : ℕ) (q W : ℝ)
    (hK : (ginibreCyclicComplexRowCovariance n q W).PosDef) (k : ℕ) :
    let K := ginibreCyclicComplexRowCovariance n q W
    (crossoverHierarchicalFrameDriverLaw n q W k).map
      (crossoverHierarchicalFrameDriverReadout K k) = crossoverHierarchicalFrameCoupling n q W k := by
  intro K
  induction k with
  | zero =>
    let _ : IsProbabilityMeasure (volume : Measure F[0,n]) :=
      isProbabilityMeasure_ginibreFrameHierarchicalLaw q W hK 0
    have hConst : (fun x : F[0,n] ↦ (x, (0 : F[0,n+1]))) = fun _ ↦ ((0 : F[0,n]), (0 : F[0,n+1])) := by
      funext x
      have hZero : x = 0 := Subsingleton.elim _ _
      rw [hZero]
    rw [crossoverHierarchicalFrameCoupling, hConst, Measure.map_const, measure_univ, one_smul]
    change (Measure.dirac (() : Unit)).map (fun _ : Unit ↦ ((0 : F[0,n]), (0 : F[0,n+1]))) = _
    rw [Measure.map_dirac' measurable_const]
  | succ k ih =>
    let T := crossoverHierarchicalFrameDriverReadout K k
    let μ := crossoverHierarchicalFrameDriverLaw n q W k
    let ν := (quadraticRingReferenceGaussian q W (n + 1)).prod
      (gaussianProperComplex (ginibreFrameReindexedRowCovariance (k := k) K))
    let _ : IsProbabilityMeasure ν := by
      unfold ν quadraticRingReferenceGaussian gaussianProperComplex
      infer_instance
    have hT : Measurable T := measurable_crossoverHierarchicalFrameDriverReadout K k
    change (μ.prod ν).map (crossoverHierarchicalFrameCoupledStep K ∘ Prod.map T id) =
      ((crossoverHierarchicalFrameCoupling n q W k).prod ν).map (crossoverHierarchicalFrameCoupledStep K)
    rw [← Measure.map_map (measurable_crossoverHierarchicalFrameCoupledStep K) (hT.prodMap measurable_id),
      ← Measure.map_prod_map μ ν hT measurable_id, Measure.map_id, show μ.map T = _ from ih]

end NHBandPoisson
