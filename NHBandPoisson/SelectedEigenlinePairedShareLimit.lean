module

public import NHBandPoisson.SelectedEigenlinePairedShareLaw
public import NHBandPoisson.CompactSecondMarginalSubsequence
public import NHBandPoisson.GroupedPowerCovarianceSupport

/-! Joint convergence of the invariant geometry and the block overlap
identifies the wide-block law of a selected pair of eigenline shares. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

set_option maxHeartbeats 2600000 in
theorem tendsto_selectedScaledPairedCoordinateShare_with_geometry
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [PseudoMetrizableSpace X] [SecondCountableTopology X]
    (W L : ℕ → ℕ) (hW : Tendsto W atTop atTop)
    (μ : ∀ n, Measure (BandMatrix (W n + 2) (L n))) [∀ n, IsProbabilityMeasure (μ n)]
    (hInv : ∀ n (U : BlockUnitaryFamily (W n + 2) (L n)), (μ n).map (unitaryBlockConjugation U) = μ n)
    (hSupport : ∀ n, ∀ᵐ x ∂μ n, HasPositiveOrientedBlockRepresentatives x)
    (left left' : Bool) {s t : ∀ n, BandMatrix (W n + 2) (L n) → Fin (Fintype.card (Site (W n + 2) (L n)))}
    (hs : ∀ n, Measurable (s n)) (ht : ∀ n, Measurable (t n))
    (hsInv : ∀ n U x, s n (unitaryBlockConjugation U x) = s n x)
    (htInv : ∀ n U x, t n (unitaryBlockConjugation U x) = t n x)
    {g : ∀ n, BandMatrix (W n + 2) (L n) → X} (hg : ∀ n, Measurable (g n))
    (hgInv : ∀ n U x, g n (unitaryBlockConjugation U x) = g n x)
    {b : ∀ n, BandMatrix (W n + 2) (L n) → Fin (L n)} (hb : ∀ n, Measurable (b n))
    (hbInv : ∀ n U x, b n (unitaryBlockConjugation U x) = b n x)
    (i : ∀ n, Fin (W n + 2)) {Q : ProbabilityMeasure (X × ℝ)}
    (hOverlap : Tendsto (fun n ↦ observationLaw (μ n) ((hg n).prodMk
      (measurable_selectedPairedBlockOverlap left left' (hs n) (ht n) (hb n)))) atTop (𝓝 Q)) :
    Tendsto (fun n ↦ observationLaw (μ n) ((hg n).prodMk
      (measurable_selectedScaledPairedCoordinateShare left left' (hs n) (ht n) (hb n) (i n)))) atTop
      (𝓝 (gaussianPairedShareWithGeometryLaw Q)) := by
  have h := tendsto_finitePairedShareWithGeometryLaw_of_overlap W hW _ Q hOverlap
  exact h.congr fun n ↦ (observationLaw_selectedScaledPairedCoordinateShare_eq_overlap_kernel (μ n)
    (hInv n) (hSupport n) left left' (hs n) (ht n) (hsInv n) (htInv n) (hg n) (hgInv n) (hb n) (hbInv n) (i n)).symm

set_option maxHeartbeats 3300000 in
theorem exists_selectedScaledPairedCoordinateShare_subsequence_of_geometry
    {X : Type*} [MetricSpace X] [CompleteSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (W L : ℕ → ℕ) (hW : Tendsto W atTop atTop)
    (μ : ∀ n, Measure (BandMatrix (W n + 2) (L n))) [∀ n, IsProbabilityMeasure (μ n)]
    (hInv : ∀ n (U : BlockUnitaryFamily (W n + 2) (L n)), (μ n).map (unitaryBlockConjugation U) = μ n)
    (hSupport : ∀ n, ∀ᵐ x ∂μ n, HasPositiveOrientedBlockRepresentatives x)
    (left left' : Bool) {s t : ∀ n, BandMatrix (W n + 2) (L n) → Fin (Fintype.card (Site (W n + 2) (L n)))}
    (hs : ∀ n, Measurable (s n)) (ht : ∀ n, Measurable (t n))
    (hsInv : ∀ n U x, s n (unitaryBlockConjugation U x) = s n x)
    (htInv : ∀ n U x, t n (unitaryBlockConjugation U x) = t n x)
    {g : ∀ n, BandMatrix (W n + 2) (L n) → X} (hg : ∀ n, Measurable (g n))
    (hgInv : ∀ n U x, g n (unitaryBlockConjugation U x) = g n x)
    {b : ∀ n, BandMatrix (W n + 2) (L n) → Fin (L n)} (hb : ∀ n, Measurable (b n))
    (hbInv : ∀ n U x, b n (unitaryBlockConjugation U x) = b n x)
    (i : ∀ n, Fin (W n + 2)) {P : ProbabilityMeasure X}
    (hGeom : Tendsto (fun n ↦ observationLaw (μ n) (hg n)) atTop (𝓝 P)) :
    ∃ (a : ℕ → ℕ) (Q : ProbabilityMeasure (X × ℝ)), StrictMono a ∧ Q.map Prod.fst = P ∧
      (∀ᵐ y ∂(Q : Measure (X × ℝ)), y.2 ∈ Icc (0 : ℝ) 1) ∧
      Tendsto (fun n ↦ observationLaw (μ (a n)) ((hg (a n)).prodMk
        (measurable_selectedPairedBlockOverlap left left' (hs (a n)) (ht (a n)) (hb (a n))))) atTop (𝓝 Q) ∧
      Tendsto (fun n ↦ observationLaw (μ (a n)) ((hg (a n)).prodMk
        (measurable_selectedScaledPairedCoordinateShare left left' (hs (a n)) (ht (a n)) (hb (a n)) (i (a n))))) atTop
        (𝓝 (gaussianPairedShareWithGeometryLaw Q)) := by
  let R n := selectedPairedBlockOverlap left left' (s n) (t n) (b n)
  have hR n : Measurable (R n) := measurable_selectedPairedBlockOverlap left left' (hs n) (ht n) (hb n)
  let U n := observationLaw (μ n) ((hg n).prodMk (hR n))
  have hObs n : (U n).map Prod.fst = observationLaw (μ n) (hg n) := ProbabilityMeasure.toMeasure_injective
    (Measure.map_map measurable_fst ((hg n).prodMk (hR n)))
  have hU : Tendsto (fun n ↦ (U n).map Prod.fst) atTop (𝓝 P) := hGeom.congr fun n ↦ (hObs n).symm
  have hSupp n : ∀ᵐ y ∂(U n : Measure (X × ℝ)), y.2 ∈ Icc (0 : ℝ) 1 := by
    apply (ae_map_iff ((hg n).prodMk (hR n)).aemeasurable (measurable_snd measurableSet_Icc)).mpr
    filter_upwards [hSupport n] with x hx
    obtain ⟨v, hv, hvb⟩ := hx left (s n x)
    obtain ⟨w, hw, hwb⟩ := hx left' (t n x)
    dsimp only [R, selectedPairedBlockOverlap]
    rw [hv, hw]
    exact blockProjectorDirectionOverlap_lineProjector_mem_Icc v w (b n x) (hvb _) (hwb _)
  obtain ⟨a, Q, ha, hQ, hWeak⟩ := exists_probabilityMeasure_prod_subsequence_of_compact_snd U P hU (Icc 0 1)
    isCompact_Icc hSupp
  have hQSupp : ∀ᵐ y ∂(Q : Measure (X × ℝ)), y.2 ∈ Icc (0 : ℝ) 1 :=
    ae_mem_closed_of_tendsto_probabilityMeasure (isClosed_Icc.preimage continuous_snd) hWeak (fun n ↦ hSupp (a n))
  let μ' n : Measure (BandMatrix ((W ∘ a) n + 2) ((L ∘ a) n)) := μ (a n)
  let : ∀ n, IsProbabilityMeasure (μ' n) := fun n ↦ inferInstanceAs (IsProbabilityMeasure (μ (a n)))
  refine ⟨a, Q, ha, hQ, hQSupp, hWeak, ?_⟩
  exact tendsto_selectedScaledPairedCoordinateShare_with_geometry (W ∘ a) (L ∘ a) (hW.comp ha.tendsto_atTop)
    μ' (fun n ↦ hInv (a n)) (fun n ↦ hSupport (a n)) left left'
    (fun n ↦ hs (a n)) (fun n ↦ ht (a n)) (fun n ↦ hsInv (a n)) (fun n ↦ htInv (a n))
    (fun n ↦ hg (a n)) (fun n ↦ hgInv (a n)) (fun n ↦ hb (a n)) (fun n ↦ hbInv (a n)) (fun n ↦ i (a n)) hWeak

end NHBandPoisson
