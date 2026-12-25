module

public import NHBandPoisson.CrossoverBulkPhysicalTraceSplit
public import NHBandPoisson.CrossoverBulkQuadraticTraceProbability
public import Mathlib.MeasureTheory.Measure.Prod

/-! The exact flavor readouts identify which fields enter the
compact and positive–compact traces. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l+1)
local notation "M" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ
local notation "X" => HermitianMatrixCoordinates (k+1)
local notation "Block" => GinibreSpecialLinearBlocks M

theorem crossoverBulkPhysicalCompactTrace_eq_of_angular
    (a : ℂ) (hA : IsUnit (ginibreFlatAugmentedSiteEdge (l+1) a).det)
    (R V R' V' Y : J→M) (A B A' B' : J→Block) (hY : ∀ i,(Y i).IsHermitian) :
    crossoverBulkPhysicalCompactTrace a R V Y A B=crossoverBulkPhysicalCompactTrace a R' V' Y A' B' :=
  (crossoverBulkPhysicalCompactTrace_eq_traceLag a hA R V Y A B hY).trans
    (crossoverBulkPhysicalCompactTrace_eq_traceLag a hA R' V' Y A' B' hY).symm

theorem crossoverBulkPhysicalMixedTrace_eq_of_positive_angular
    (a : ℂ) (hA : IsUnit (ginibreFlatAugmentedSiteEdge (l+1) a).det)
    (R V R' V' Y : J→M) (A A' : J→Block) (x : J→X) (hY : ∀ i,(Y i).IsHermitian) :
    crossoverBulkPhysicalMixedTrace a R V Y A x=crossoverBulkPhysicalMixedTrace a R' V' Y A' x :=
  (trace_shiftedTensorTerms_mixed_eq_crossoverBulkPhysicalMixedKernel a hA R V Y A x hY).trans
    (trace_shiftedTensorTerms_mixed_eq_crossoverBulkPhysicalMixedKernel a hA R' V' Y A' x hY).symm

theorem measureReal_preimage_fst_prod_probability
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) (ν : Measure Ξ) [IsFiniteMeasure μ] [IsProbabilityMeasure ν] (A : Set Ω) :
    (μ.prod ν).real (Prod.fst ⁻¹' A)=μ.real A := by
  rw [show Prod.fst ⁻¹' A=A×ˢ (Set.univ : Set Ξ) by ext x; simp, measureReal_prod_prod,probReal_univ,mul_one]

theorem measureReal_preimage_snd_probability_prod
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsFiniteMeasure ν] (A : Set Ξ) :
    (μ.prod ν).real (Prod.snd ⁻¹' A)=ν.real A := by
  rw [show Prod.snd ⁻¹' A=(Set.univ : Set Ω)×ˢ A by ext x; simp, measureReal_prod_prod,probReal_univ,one_mul]

end NHBandPoisson
