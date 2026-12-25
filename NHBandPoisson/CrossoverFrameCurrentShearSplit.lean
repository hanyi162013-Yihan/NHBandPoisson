module

public import NHBandPoisson.CrossoverIndependentHigherFrameDriver

/-! Splitting out a current shear driver leaves its lower frame,
its diagonal, and every higher driver on a product factor. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder

namespace NHBandPoisson

local notation "E[" n "]" => EuclideanSpace ℝ (Fin (n + 1))
local notation "D[" k "," n "]" => EuclideanSpace ℝ (((Fin n × Fin k) ⊕ Fin k) × Fin 2)
local notation "P[" n "," k "]" => CrossoverHierarchicalFrameDrivers n k

def CrossoverFrameOtherDrivers (n k : ℕ) : ℕ → Type
  | 0 => P[n,k] × E[n]
  | m + 1 => CrossoverFrameOtherDrivers n k m × (E[n] × D[k+1+m,n])

instance crossoverFrameOtherDriversMeasurableSpace (n k : ℕ) :
    ∀ m, MeasurableSpace (CrossoverFrameOtherDrivers n k m)
  | 0 => inferInstanceAs (MeasurableSpace (P[n,k] × E[n]))
  | m + 1 =>
    let _ := crossoverFrameOtherDriversMeasurableSpace n k m
    inferInstanceAs (MeasurableSpace (CrossoverFrameOtherDrivers n k m × (E[n] × D[k+1+m,n])))

def crossoverFrameOtherDriverLaw (n k : ℕ) (q W : ℝ) :
    (m : ℕ) → Measure (CrossoverFrameOtherDrivers n k m)
  | 0 => (crossoverHierarchicalFrameDriverLaw n q W k).prod (quadraticRingReferenceGaussian q W (n + 1))
  | m + 1 => (crossoverFrameOtherDriverLaw n k q W m).prod
    ((quadraticRingReferenceGaussian q W (n + 1)).prod
      (gaussianProperComplex (ginibreFrameReindexedRowCovariance (k := k + 1 + m)
        (ginibreCyclicComplexRowCovariance n q W))))

theorem isProbabilityMeasure_crossoverFrameOtherDriverLaw (n k : ℕ) (q W : ℝ) :
    ∀ m, IsProbabilityMeasure (crossoverFrameOtherDriverLaw n k q W m)
  | 0 => by
    let _ := isProbabilityMeasure_crossoverHierarchicalFrameDriverLaw n q W k
    let _ : IsProbabilityMeasure (quadraticRingReferenceGaussian q W (n + 1)) := by
      unfold quadraticRingReferenceGaussian
      infer_instance
    exact Measure.prod.instIsProbabilityMeasure (crossoverHierarchicalFrameDriverLaw n q W k)
      (quadraticRingReferenceGaussian q W (n + 1))
  | m + 1 => by
    let _ := isProbabilityMeasure_crossoverFrameOtherDriverLaw n k q W m
    let _ : IsProbabilityMeasure (quadraticRingReferenceGaussian q W (n + 1)) := by
      unfold quadraticRingReferenceGaussian
      infer_instance
    let _ : IsProbabilityMeasure (gaussianProperComplex (ginibreFrameReindexedRowCovariance (k := k + 1 + m)
        (ginibreCyclicComplexRowCovariance n q W))) := by unfold gaussianProperComplex; infer_instance
    exact Measure.prod.instIsProbabilityMeasure (crossoverFrameOtherDriverLaw n k q W m)
      ((quadraticRingReferenceGaussian q W (n + 1)).prod
        (gaussianProperComplex (ginibreFrameReindexedRowCovariance (k := k + 1 + m)
          (ginibreCyclicComplexRowCovariance n q W))))

def crossoverFrameCurrentShearSplit (n k : ℕ) :
    (m : ℕ) → P[n,k+1+m] ≃ᵐ CrossoverFrameOtherDrivers n k m × D[k,n]
  | 0 => (MeasurableEquiv.prodAssoc : (P[n,k] × E[n]) × D[k,n] ≃ᵐ P[n,k] × E[n] × D[k,n]).symm
  | m + 1 =>
    let R := crossoverFrameCurrentShearSplit n k m
    let A := CrossoverFrameOtherDrivers n k m
    let B := D[k,n]
    let C := E[n] × D[k+1+m,n]
    ((R.prodCongr (MeasurableEquiv.refl C)).trans
      ((MeasurableEquiv.prodAssoc : (A × B) × C ≃ᵐ A × B × C).trans
        (((MeasurableEquiv.refl A).prodCongr (MeasurableEquiv.prodComm : B × C ≃ᵐ C × B)).trans
          (MeasurableEquiv.prodAssoc : (A × C) × B ≃ᵐ A × C × B).symm)))

theorem measurePreserving_crossoverFrameCurrentShearSplit (n k : ℕ) (q W : ℝ) (m : ℕ) :
    let K := ginibreCyclicComplexRowCovariance n q W
    let μ := gaussianProperComplex (ginibreFrameReindexedRowCovariance (k := k) K)
    MeasurePreserving (crossoverFrameCurrentShearSplit n k m) (crossoverHierarchicalFrameDriverLaw n q W (k + 1 + m))
      ((crossoverFrameOtherDriverLaw n k q W m).prod μ) := by
  intro K μ
  let η := quadraticRingReferenceGaussian q W (n + 1)
  let _ : IsProbabilityMeasure η := by unfold η quadraticRingReferenceGaussian; infer_instance
  let _ : IsProbabilityMeasure μ := by unfold μ gaussianProperComplex; infer_instance
  induction m with
  | zero =>
    exact (measurePreserving_prodAssoc (crossoverHierarchicalFrameDriverLaw n q W k) η μ).symm _
  | succ m ih =>
    let ν := η.prod (gaussianProperComplex (ginibreFrameReindexedRowCovariance (k := k + 1 + m) K))
    let α := crossoverFrameOtherDriverLaw n k q W m
    let β := crossoverHierarchicalFrameDriverLaw n q W (k + 1 + m)
    let _ : IsProbabilityMeasure α := isProbabilityMeasure_crossoverFrameOtherDriverLaw n k q W m
    let _ : IsProbabilityMeasure β := isProbabilityMeasure_crossoverHierarchicalFrameDriverLaw n q W _
    let _ : IsProbabilityMeasure ν := by unfold ν gaussianProperComplex; infer_instance
    have h₁ := measurePreserving_prodAssoc α μ ν
    have h₂ := (MeasurePreserving.id α).prod (Measure.measurePreserving_swap (μ := μ) (ν := ν))
    have h₃ := (measurePreserving_prodAssoc α ν μ).symm _
    exact h₃.comp (h₂.comp (h₁.comp (ih.prod (MeasurePreserving.id ν))))

end NHBandPoisson
