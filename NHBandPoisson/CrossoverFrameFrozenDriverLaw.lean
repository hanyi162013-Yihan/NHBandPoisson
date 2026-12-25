module

public import NHBandPoisson.CrossoverHierarchicalFrameDrivers
public import NHBandPoisson.CrossoverFrozenShearTransferMoments

/-! The lower conditioned frame and the closed current diagonal
are independent of the current free Gaussian shear. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder

namespace NHBandPoisson

variable {n k : ℕ}
local notation "J" => Fin (n + 1)
local notation "X" => Fin n → HermitianMatrixCoordinates k
local notation "D" => EuclideanSpace ℝ (((Fin n × Fin k) ⊕ Fin k) × Fin 2)

def crossoverHierarchicalFrameFrozenDriverReadout (K : Matrix J J ℂ) (p : CrossoverHierarchicalFrameDrivers n (k + 1)) :
    (X × (Fin n → ℝ)) × D :=
  (((crossoverHierarchicalFrameDriverReadout K k p.1).1, crossoverCoupledFreeDiagonal p.2.1), p.2.2)

theorem measurable_crossoverHierarchicalFrameFrozenDriverReadout (K : Matrix J J ℂ) :
    Measurable (crossoverHierarchicalFrameFrozenDriverReadout (k := k) K) :=
  ((measurable_fst.comp ((measurable_crossoverHierarchicalFrameDriverReadout K k).comp measurable_fst)).prodMk
    ((measurable_crossoverCoupledFreeDiagonal n).comp measurable_snd.fst)).prodMk measurable_snd.snd

theorem map_crossoverHierarchicalFrameFrozenDriverReadout (q W : ℝ)
    (hK : (ginibreCyclicComplexRowCovariance n q W).PosDef) :
    let K := ginibreCyclicComplexRowCovariance n q W
    let μ := ginibreFrameHierarchicalLaw n q W hK k
    let ν := ginibreScalarTangentFreeLaw n q W
    let σ := gaussianProperComplex (ginibreFrameReindexedRowCovariance (k := k) K)
    (crossoverHierarchicalFrameDriverLaw n q W (k + 1)).map
      (crossoverHierarchicalFrameFrozenDriverReadout (k := k) K) = (μ.prod ν).prod σ := by
  intro K μ ν σ
  let μ₀ := crossoverHierarchicalFrameDriverLaw n q W k
  let η := quadraticRingReferenceGaussian q W (n + 1)
  let T (p : CrossoverHierarchicalFrameDrivers n k) := (crossoverHierarchicalFrameDriverReadout K k p).1
  let U := crossoverCoupledFreeDiagonal (n := n)
  let e := MeasurableEquiv.prodAssoc (α := X) (β := Fin n → ℝ) (γ := D)
  let _ : IsProbabilityMeasure η := by unfold η quadraticRingReferenceGaussian; infer_instance
  let _ : IsProbabilityMeasure σ := by unfold σ gaussianProperComplex; infer_instance
  let _ : IsProbabilityMeasure ν := by
    unfold ν
    rw [← map_crossoverCoupledFreeDiagonal_eq_freeLaw n q W]
    exact (Measure.isProbabilityMeasure_map_iff (measurable_crossoverCoupledFreeDiagonal n).aemeasurable).mpr inferInstance
  have hT : Measurable T := measurable_fst.comp (measurable_crossoverHierarchicalFrameDriverReadout K k)
  have hU : Measurable U := measurable_crossoverCoupledFreeDiagonal n
  have hμ : μ₀.map T = μ := by
    change μ₀.map (Prod.fst ∘ crossoverHierarchicalFrameDriverReadout K k) = μ
    rw [← Measure.map_map measurable_fst (measurable_crossoverHierarchicalFrameDriverReadout K k),
      show μ₀.map (crossoverHierarchicalFrameDriverReadout K k) = _ from
        map_crossoverHierarchicalFrameDriverReadout n q W hK k]
    exact map_fst_crossoverHierarchicalFrameCoupling n q W hK k
  have hν : η.map U = ν := map_crossoverCoupledFreeDiagonal_eq_freeLaw n q W
  change (μ₀.prod (η.prod σ)).map (e.symm ∘ Prod.map T (Prod.map U id)) = _
  rw [← Measure.map_map e.symm.measurable (hT.prodMap (hU.prodMap measurable_id)),
    ← Measure.map_prod_map μ₀ (η.prod σ) hT (hU.prodMap measurable_id),
    ← Measure.map_prod_map η σ hU measurable_id, Measure.map_id, hμ, hν]
  exact (measurePreserving_prodAssoc μ ν σ).symm e |>.map_eq

end NHBandPoisson
