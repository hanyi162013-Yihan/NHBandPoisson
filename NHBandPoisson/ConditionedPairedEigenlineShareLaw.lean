module

public import NHBandPoisson.SelectedEigenlinePairedShareLimit

/-! The full finite same-row pair kernel and its growing-width limit
remain valid under invariant conditioning on the ring or open chain. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

theorem measurePreserving_unitaryBlockConjugation_cond_gaussianBlockBandLaw {W L : ℕ}
    (ordinaryOpen : Bool) {E : Set (BandMatrix W L)} (hE : MeasurableSet E)
    (U : BlockUnitaryFamily W L) (hInv : unitaryBlockConjugation U ⁻¹' E = E) :
    MeasurePreserving (unitaryBlockConjugation U) (cond (gaussianBlockBandLaw ordinaryOpen W L) E)
      (cond (gaussianBlockBandLaw ordinaryOpen W L) E) := by
  have h := measurePreserving_gaussianBlockBandLaw_unitaryBlockConjugation ordinaryOpen U
  refine ⟨h.measurable, ?_⟩
  have hMap := cond_map_of_measurePreserving h hE
  rwa [hInv] at hMap

set_option maxHeartbeats 3100000 in
theorem conditionedObservationLaw_selectedScaledPairedCoordinateShare_eq_overlap_kernel
    {n L : ℕ} {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (ordinaryOpen : Bool) (hL : 4 ≤ L) {E : Set (BandMatrix (n + 2) L)}
    (hE : MeasurableSet E) (hEPos : gaussianBlockBandLaw ordinaryOpen (n + 2) L E ≠ 0)
    (hEInv : ∀ U : BlockUnitaryFamily (n + 2) L, unitaryBlockConjugation U ⁻¹' E = E)
    (left left' : Bool) {s t : BandMatrix (n + 2) L → Fin (Fintype.card (Site (n + 2) L))}
    (hs : Measurable s) (ht : Measurable t)
    (hsInv : ∀ U x, s (unitaryBlockConjugation U x) = s x)
    (htInv : ∀ U x, t (unitaryBlockConjugation U x) = t x)
    {g : BandMatrix (n + 2) L → X} (hg : Measurable g)
    (hgInv : ∀ U x, g (unitaryBlockConjugation U x) = g x)
    {b : BandMatrix (n + 2) L → Fin L} (hb : Measurable b)
    (hbInv : ∀ U x, b (unitaryBlockConjugation U x) = b x)
    (i : Fin (n + 2)) :
    let μ := gaussianBlockBandLaw ordinaryOpen (n + 2) L
    conditionedObservationLaw μ (hg.prodMk (measurable_selectedScaledPairedCoordinateShare left left' hs ht hb i)) E =
      finitePairedShareWithGeometryLaw n
        (conditionedObservationLaw μ (hg.prodMk (measurable_selectedPairedBlockOverlap left left' hs ht hb)) E) := by
  intro μ
  let ν := cond μ E
  let : IsProbabilityMeasure ν := cond_isProbabilityMeasure hEPos
  have hU (U : BlockUnitaryFamily (n + 2) L) : ν.map (unitaryBlockConjugation U) = ν :=
    (measurePreserving_unitaryBlockConjugation_cond_gaussianBlockBandLaw ordinaryOpen hE U (hEInv U)).map_eq
  have hSupp : ∀ᵐ A ∂ν, HasPositiveOrientedBlockRepresentatives A := cond_absolutelyContinuous.ae_le
    (ae_gaussianBlockBandLaw_hasPositiveOrientedBlockRepresentatives ordinaryOpen (by omega) hL)
  have hPos : μ E ≠ 0 := hEPos
  simp only [conditionedObservationLaw, dite_eq_left hPos]
  exact observationLaw_selectedScaledPairedCoordinateShare_eq_overlap_kernel ν hU hSupp left left'
    hs ht hsInv htInv hg hgInv hb hbInv i

set_option maxHeartbeats 3900000 in
theorem tendsto_conditionedSelectedScaledPairedCoordinateShare_with_geometry
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [PseudoMetrizableSpace X] [SecondCountableTopology X]
    (ordinaryOpen : Bool) (W L : ℕ → ℕ) (hW : Tendsto W atTop atTop) (hL : ∀ n, 4 ≤ L n)
    {E : ∀ n, Set (BandMatrix (W n + 2) (L n))} (hE : ∀ n, MeasurableSet (E n))
    (hEPos : ∀ n, gaussianBlockBandLaw ordinaryOpen (W n + 2) (L n) (E n) ≠ 0)
    (hEInv : ∀ n (U : BlockUnitaryFamily (W n + 2) (L n)), unitaryBlockConjugation U ⁻¹' E n = E n)
    (left left' : Bool) {s t : ∀ n, BandMatrix (W n + 2) (L n) → Fin (Fintype.card (Site (W n + 2) (L n)))}
    (hs : ∀ n, Measurable (s n)) (ht : ∀ n, Measurable (t n))
    (hsInv : ∀ n U x, s n (unitaryBlockConjugation U x) = s n x)
    (htInv : ∀ n U x, t n (unitaryBlockConjugation U x) = t n x)
    {g : ∀ n, BandMatrix (W n + 2) (L n) → X} (hg : ∀ n, Measurable (g n))
    (hgInv : ∀ n U x, g n (unitaryBlockConjugation U x) = g n x)
    {b : ∀ n, BandMatrix (W n + 2) (L n) → Fin (L n)} (hb : ∀ n, Measurable (b n))
    (hbInv : ∀ n U x, b n (unitaryBlockConjugation U x) = b n x)
    (i : ∀ n, Fin (W n + 2)) {Q : ProbabilityMeasure (X × ℝ)}
    (hOverlap : Tendsto (fun n ↦ conditionedObservationLaw (gaussianBlockBandLaw ordinaryOpen (W n + 2) (L n))
      ((hg n).prodMk (measurable_selectedPairedBlockOverlap left left' (hs n) (ht n) (hb n))) (E n)) atTop (𝓝 Q)) :
    Tendsto (fun n ↦ conditionedObservationLaw (gaussianBlockBandLaw ordinaryOpen (W n + 2) (L n))
      ((hg n).prodMk (measurable_selectedScaledPairedCoordinateShare left left' (hs n) (ht n) (hb n) (i n))) (E n))
      atTop (𝓝 (gaussianPairedShareWithGeometryLaw Q)) := by
  have h := tendsto_finitePairedShareWithGeometryLaw_of_overlap W hW _ Q hOverlap
  exact h.congr fun n ↦ (conditionedObservationLaw_selectedScaledPairedCoordinateShare_eq_overlap_kernel ordinaryOpen
    (hL n) (hE n) (hEPos n) (hEInv n) left left' (hs n) (ht n) (hsInv n) (htInv n)
    (hg n) (hgInv n) (hb n) (hbInv n) (i n)).symm

end NHBandPoisson
