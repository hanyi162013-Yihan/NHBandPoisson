module

public import NHBandPoisson.PartitionWindowCountPoissonError
public import NHBandPoisson.IndependentCountVectorMomentError
public import NHBandPoisson.ConfigurationWindowCountComparison

/-! The independent-path Poisson error in terms of the actual expected
Gaussian counts and multiple-hit moments in the observation windows. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal BigOperators

namespace NHBandPoisson

theorem integrable_scaledBandWindowCount_real {W L : ℕ}
    (μ : Measure (BandMatrix W L)) [IsFiniteMeasure μ] (s : ℝ) (z : ℂ)
    {B : Set ℂ} (hB : MeasurableSet B) :
    Integrable (fun A ↦ (scaledBandWindowCount s z B A:ℝ)) μ := by
  simp_rw [scaledBandWindowCount_cast_eq_sum]
  exact integrable_configurationWindowCount μ (measurable_unfoldedRingEigenvalues s z) hB

variable {I : Type*} [Fintype I]

theorem countVectorTotal_scaledBandWindowCount_of_disjoint {W L : ℕ}
    (s : ℝ) (z : ℂ) (A : BandMatrix W L)
    {B : I→Set ℂ} (hDis : Pairwise (fun i j ↦ Disjoint (B i) (B j))) :
    countVectorTotal (fun i ↦ scaledBandWindowCount s z (B i) A)=
      scaledBandWindowCount s z (⋃ i,B i) A := by
  classical
  have hInd (w : ℂ) : (∑ i,(B i).indicator (1:ℂ→ℕ) w)=(⋃ i,B i).indicator (1:ℂ→ℕ) w := by
    by_cases hw : w∈⋃ i,B i
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hw
      rw [Set.indicator_of_mem hw,Finset.sum_eq_single i]
      · rw [Set.indicator_of_mem hi]
      · intro j _ hj
        exact Set.indicator_of_notMem (fun he ↦ Set.disjoint_left.mp (hDis hj.symm) hi he) _
      · simp
    · rw [Set.indicator_of_notMem hw]
      exact Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem
        (fun h ↦ hw (mem_iUnion.mpr ⟨i,h⟩)) _
  unfold countVectorTotal
  simp_rw [scaledBandWindowCount_eq_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun j _ ↦ hInd _)

theorem countVectorCoordinateMean_scaledBandWindowCountVectorLaw {W L : ℕ}
    (μ : Measure (BandMatrix W L)) (s : ℝ) (z : ℂ)
    {B : I→Set ℂ} (hB : ∀ i,MeasurableSet (B i)) (i : I) :
    countVectorCoordinateMean (scaledBandWindowCountVectorLaw μ s z B) i=
      ∫ A,(scaledBandWindowCount s z (B i) A:ℝ) ∂μ := by
  unfold countVectorCoordinateMean scaledBandWindowCountVectorLaw
  rw [integral_map (measurable_scaledBandWindowCountVector s z hB).aemeasurable
    (Measurable.of_discrete : Measurable (fun k : I→ℕ ↦ (k i:ℝ))).aestronglyMeasurable]

theorem integrable_countVectorCoordinate_scaledBandWindowCountVectorLaw {W L : ℕ}
    (μ : Measure (BandMatrix W L)) [IsFiniteMeasure μ] (s : ℝ) (z : ℂ)
    {B : I→Set ℂ} (hB : ∀ i,MeasurableSet (B i)) (i : I) :
    Integrable (fun k : I→ℕ ↦ (k i:ℝ)) (scaledBandWindowCountVectorLaw μ s z B) := by
  unfold scaledBandWindowCountVectorLaw
  apply (integrable_map_measure
    (Measurable.of_discrete : Measurable (fun k : I→ℕ ↦ (k i:ℝ))).aestronglyMeasurable
    (measurable_scaledBandWindowCountVector s z hB).aemeasurable).mpr
  exact integrable_scaledBandWindowCount_real μ s z (hB i)

theorem expectedCountVectorMultipleHit_scaledBandWindowCountVectorLaw {W L : ℕ}
    (μ : Measure (BandMatrix W L)) (s : ℝ) (z : ℂ)
    {B : I→Set ℂ} (hB : ∀ i,MeasurableSet (B i))
    (hDis : Pairwise (fun i j ↦ Disjoint (B i) (B j))) :
    expectedCountVectorMultipleHit (scaledBandWindowCountVectorLaw μ s z B)=
      ∫ A,multipleHitCount (scaledBandWindowCount s z (⋃ i,B i) A:ℝ) ∂μ := by
  unfold expectedCountVectorMultipleHit scaledBandWindowCountVectorLaw
  rw [integral_map (measurable_scaledBandWindowCountVector s z hB).aemeasurable
    (Measurable.of_discrete : Measurable (fun k : I→ℕ ↦ multipleHitCount (countVectorTotal k:ℝ))).aestronglyMeasurable]
  simp_rw [fun A ↦ countVectorTotal_scaledBandWindowCount_of_disjoint s z A hDis]

theorem sum_countVectorCoordinateMean_scaledBandWindowCountVectorLaw {W L : ℕ}
    (μ : Measure (BandMatrix W L)) [IsFiniteMeasure μ] (s : ℝ) (z : ℂ)
    {B : I→Set ℂ} (hB : ∀ i,MeasurableSet (B i))
    (hDis : Pairwise (fun i j ↦ Disjoint (B i) (B j))) :
    (∑ i,countVectorCoordinateMean (scaledBandWindowCountVectorLaw μ s z B) i)=
      ∫ A,(scaledBandWindowCount s z (⋃ i,B i) A:ℝ) ∂μ := by
  simp_rw [countVectorCoordinateMean_scaledBandWindowCountVectorLaw μ s z hB]
  rw [← integral_finsetSum _ (fun i _ ↦ integrable_scaledBandWindowCount_real μ s z (hB i))]
  apply integral_congr_ae
  apply ae_of_all
  intro A
  change (∑ i,(scaledBandWindowCount s z (B i) A:ℝ))=
    (scaledBandWindowCount s z (⋃ i,B i) A:ℝ)
  rw [← Nat.cast_sum,← countVectorTotal_scaledBandWindowCount_of_disjoint s z A hDis]
  rfl

namespace OpenPathPartition

/-- Finite-array Poisson error for disjoint windows, written in terms
of moments of the actual Gaussian path counts. -/
theorem abs_unfoldedRingLeafWindowCountLaw_sub_targetPoisson_le_of_moments {L : ℕ}
    (P : OpenPathPartition L) (W : ℕ) (s : ℝ) (z : ℂ) {B : I→Set ℂ}
    (hB : ∀ i,MeasurableSet (B i)) (hDis : Pairwise (fun i j ↦ Disjoint (B i) (B j)))
    (ν : I→ℝ≥0) (S : Set (I→ℕ)) :
    let μ (l : P.Leaf) := openMatrixLaw W (P.leafLength l)
    let U := ⋃ i,B i
    |((matrixLaw W L).map (P.unfoldedRingLeafWindowCountVector s z B)).real S-
      (poissonCountVectorLaw ν).real S|≤
        (∑ l,(∫ A,(scaledBandWindowCount s z U A:ℝ) ∂μ l)^2)+
        2*(∑ l,∫ A,multipleHitCount (scaledBandWindowCount s z U A:ℝ) ∂μ l)+
        ∑ i,|(∑ l,∫ A,(scaledBandWindowCount s z (B i) A:ℝ) ∂μ l)-(ν i:ℝ)| := by
  intro μ U
  let Q (l : P.Leaf) := scaledBandWindowCountVectorLaw (μ l) s z B
  let : ∀ l,IsProbabilityMeasure (Q l) := fun l ↦
    isProbabilityMeasure_scaledBandWindowCountVectorLaw (μ l) s z hB
  rw [map_unfoldedRingLeafWindowCountVector P W s z hB]
  have h := abs_independentCountVectorSum_sub_targetPoisson_le_of_moments Q
    (fun l i ↦ integrable_countVectorCoordinate_scaledBandWindowCountVectorLaw (μ l) s z hB i) ν S
  have hTotal (l : P.Leaf) := sum_countVectorCoordinateMean_scaledBandWindowCountVectorLaw (μ l) s z hB hDis
  have hCoord (l : P.Leaf) (i : I) := countVectorCoordinateMean_scaledBandWindowCountVectorLaw (μ l) s z hB i
  have hMulti (l : P.Leaf) := expectedCountVectorMultipleHit_scaledBandWindowCountVectorLaw (μ l) s z hB hDis
  change _≤(∑ l,(∑ i,countVectorCoordinateMean (Q l) i)^2)+
    2*(∑ l,expectedCountVectorMultipleHit (Q l))+
    ∑ i,|(∑ l,countVectorCoordinateMean (Q l) i)-(ν i:ℝ)| at h
  have heT (l : P.Leaf) : (∑ i,countVectorCoordinateMean (Q l) i)=
      ∫ A,(scaledBandWindowCount s z U A:ℝ) ∂μ l := hTotal l
  have heC (l : P.Leaf) (i : I) : countVectorCoordinateMean (Q l) i=
      ∫ A,(scaledBandWindowCount s z (B i) A:ℝ) ∂μ l := hCoord l i
  have heM (l : P.Leaf) : expectedCountVectorMultipleHit (Q l)=
      ∫ A,multipleHitCount (scaledBandWindowCount s z U A:ℝ) ∂μ l := hMulti l
  simp_rw [heT,heM,heC] at h
  exact h

end OpenPathPartition

end NHBandPoisson
