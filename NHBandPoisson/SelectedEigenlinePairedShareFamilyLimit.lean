module

public import NHBandPoisson.SelectedEigenlinePairedShareFamilyLaw
public import NHBandPoisson.PairedShareFamilyOverlapLimit
public import NHBandPoisson.SelectedEigenlinePairedShareLimit
public import NHBandPoisson.ObservationVariationWeakLimit

/-! Jointly converging overlap vectors yield conditionally independent
Gaussian-square pairs for a finite family of distinct selected blocks. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {I : Type*} [Fintype I]

set_option maxHeartbeats 3600000 in
theorem tendsto_selectedScaledPairedCoordinateShareFamily_with_geometry
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [PseudoMetrizableSpace X] [SecondCountableTopology X]
    (W L : ℕ → ℕ) (hW : Tendsto W atTop atTop)
    (μ : ∀ n, Measure (BandMatrix (W n + 2) (L n))) [∀ n, IsProbabilityMeasure (μ n)]
    (hInv : ∀ n (U : BlockUnitaryFamily (W n + 2) (L n)), (μ n).map (unitaryBlockConjugation U) = μ n)
    (hSupport : ∀ n, ∀ᵐ x ∂μ n, HasPositiveOrientedBlockRepresentatives x)
    (left left' : I → Bool)
    {s t : ∀ n, I → BandMatrix (W n + 2) (L n) → Fin (Fintype.card (Site (W n + 2) (L n)))}
    (hs : ∀ n j, Measurable (s n j)) (ht : ∀ n j, Measurable (t n j))
    (hsInv : ∀ n j U x, s n j (unitaryBlockConjugation U x) = s n j x)
    (htInv : ∀ n j U x, t n j (unitaryBlockConjugation U x) = t n j x)
    {g : ∀ n, BandMatrix (W n + 2) (L n) → X} (hg : ∀ n, Measurable (g n))
    (hgInv : ∀ n U x, g n (unitaryBlockConjugation U x) = g n x)
    {b : ∀ n, I → BandMatrix (W n + 2) (L n) → Fin (L n)} (hb : ∀ n j, Measurable (b n j))
    (hbInv : ∀ n j U x, b n j (unitaryBlockConjugation U x) = b n j x)
    (hDistinct : ∀ n, ∀ᵐ x ∂μ n, Injective (fun j ↦ b n j x))
    (i : ∀ n, I → Fin (W n + 2)) {Q : ProbabilityMeasure (X × (I → ℝ))}
    (hOverlap : Tendsto (fun n ↦ observationLaw (μ n) ((hg n).prodMk (Measurable.of_eval fun j ↦
      measurable_selectedPairedBlockOverlap (left j) (left' j) (hs n j) (ht n j) (hb n j)))) atTop (𝓝 Q)) :
    Tendsto (fun n ↦ observationLaw (μ n) ((hg n).prodMk (Measurable.of_eval fun j ↦
      measurable_selectedScaledPairedCoordinateShare (left j) (left' j) (hs n j) (ht n j) (hb n j) (i n j))))
      atTop (𝓝 (gaussianPairedShareFamilyWithGeometryLaw Q)) := by
  have h := tendsto_finitePairedShareFamilyWithGeometryLaw_of_overlap W hW _ Q hOverlap
  exact h.congr fun n ↦ (observationLaw_selectedScaledPairedCoordinateShareFamily_eq_overlap_kernel
    (μ n) (hInv n) (hSupport n) left left' (hs n) (ht n) (hsInv n) (htInv n)
    (hg n) (hgInv n) (hb n) (hbInv n) (hDistinct n) (i n)).symm

set_option maxHeartbeats 3600000 in
theorem tendsto_selectedScaledPairedCoordinateShareFamily_with_geometry_of_vanishing_collisions
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [PseudoMetrizableSpace X] [SecondCountableTopology X]
    (W L : ℕ → ℕ) (hW : Tendsto W atTop atTop)
    (μ : ∀ n, Measure (BandMatrix (W n + 2) (L n))) [∀ n, IsProbabilityMeasure (μ n)]
    (hInv : ∀ n (U : BlockUnitaryFamily (W n + 2) (L n)), (μ n).map (unitaryBlockConjugation U) = μ n)
    (hSupport : ∀ n, ∀ᵐ x ∂μ n, HasPositiveOrientedBlockRepresentatives x)
    (left left' : I → Bool)
    {s t : ∀ n, I → BandMatrix (W n + 2) (L n) → Fin (Fintype.card (Site (W n + 2) (L n)))}
    (hs : ∀ n j, Measurable (s n j)) (ht : ∀ n j, Measurable (t n j))
    (hsInv : ∀ n j U x, s n j (unitaryBlockConjugation U x) = s n j x)
    (htInv : ∀ n j U x, t n j (unitaryBlockConjugation U x) = t n j x)
    {g : ∀ n, BandMatrix (W n + 2) (L n) → X} (hg : ∀ n, Measurable (g n))
    (hgInv : ∀ n U x, g n (unitaryBlockConjugation U x) = g n x)
    {b : ∀ n, I → BandMatrix (W n + 2) (L n) → Fin (L n)} (hb : ∀ n j, Measurable (b n j))
    (hbInv : ∀ n j U x, b n j (unitaryBlockConjugation U x) = b n j x)
    (hBad : Tendsto (fun n ↦ (μ n).real (selectedBlockCollisionEvent (b n))) atTop (𝓝 0))
    (i : ∀ n, I → Fin (W n + 2)) {Q : ProbabilityMeasure (X × (I → ℝ))}
    (hOverlap : Tendsto (fun n ↦ observationLaw (μ n) ((hg n).prodMk (Measurable.of_eval fun j ↦
      measurable_selectedPairedBlockOverlap (left j) (left' j) (hs n j) (ht n j) (hb n j)))) atTop (𝓝 Q)) :
    Tendsto (fun n ↦ observationLaw (μ n) ((hg n).prodMk (Measurable.of_eval fun j ↦
      measurable_selectedScaledPairedCoordinateShare (left j) (left' j) (hs n j) (ht n j) (hb n j) (i n j))))
      atTop (𝓝 (gaussianPairedShareFamilyWithGeometryLaw Q)) := by
  let P n := observationLaw (μ n) ((hg n).prodMk (Measurable.of_eval fun j ↦
    measurable_selectedScaledPairedCoordinateShare (left j) (left' j) (hs n j) (ht n j) (hb n j) (i n j)))
  let R n := observationLaw (μ n) ((hg n).prodMk (Measurable.of_eval fun j ↦
    measurable_selectedPairedBlockOverlap (left j) (left' j) (hs n j) (ht n j) (hb n j)))
  have h := tendsto_finitePairedShareFamilyWithGeometryLaw_of_overlap W hW R Q hOverlap
  apply tendsto_probabilityMeasure_of_tendsto_of_eventVariation P _ _ h
  intro ε hε
  filter_upwards [hBad.eventually (gt_mem_nhds hε)] with n hn
  intro D _
  exact (abs_measureReal_selectedScaledPairedCoordinateShareFamily_sub_overlap_kernel_le
    (μ n) (hInv n) (hSupport n) left left' (hs n) (ht n) (hsInv n) (htInv n)
    (hg n) (hgInv n) (hb n) (hbInv n) (i n) D).trans_lt hn

set_option maxHeartbeats 4200000 in
theorem exists_selectedScaledPairedCoordinateShareFamily_subsequence_of_geometry_of_vanishing_collisions
    {X : Type*} [MetricSpace X] [CompleteSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (W L : ℕ → ℕ) (hW : Tendsto W atTop atTop)
    (μ : ∀ n, Measure (BandMatrix (W n + 2) (L n))) [∀ n, IsProbabilityMeasure (μ n)]
    (hInv : ∀ n (U : BlockUnitaryFamily (W n + 2) (L n)), (μ n).map (unitaryBlockConjugation U) = μ n)
    (hSupport : ∀ n, ∀ᵐ x ∂μ n, HasPositiveOrientedBlockRepresentatives x)
    (left left' : I → Bool)
    {s t : ∀ n, I → BandMatrix (W n + 2) (L n) → Fin (Fintype.card (Site (W n + 2) (L n)))}
    (hs : ∀ n j, Measurable (s n j)) (ht : ∀ n j, Measurable (t n j))
    (hsInv : ∀ n j U x, s n j (unitaryBlockConjugation U x) = s n j x)
    (htInv : ∀ n j U x, t n j (unitaryBlockConjugation U x) = t n j x)
    {g : ∀ n, BandMatrix (W n + 2) (L n) → X} (hg : ∀ n, Measurable (g n))
    (hgInv : ∀ n U x, g n (unitaryBlockConjugation U x) = g n x)
    {b : ∀ n, I → BandMatrix (W n + 2) (L n) → Fin (L n)} (hb : ∀ n j, Measurable (b n j))
    (hbInv : ∀ n j U x, b n j (unitaryBlockConjugation U x) = b n j x)
    (hBad : Tendsto (fun n ↦ (μ n).real (selectedBlockCollisionEvent (b n))) atTop (𝓝 0))
    (i : ∀ n, I → Fin (W n + 2)) {P : ProbabilityMeasure X}
    (hGeom : Tendsto (fun n ↦ observationLaw (μ n) (hg n)) atTop (𝓝 P)) :
    ∃ (a : ℕ → ℕ) (Q : ProbabilityMeasure (X × (I → ℝ))), StrictMono a ∧ Q.map Prod.fst = P ∧
      (∀ᵐ y ∂(Q : Measure (X × (I → ℝ))), ∀ j, y.2 j ∈ Icc (0 : ℝ) 1) ∧
      Tendsto (fun n ↦ observationLaw (μ (a n)) ((hg (a n)).prodMk (Measurable.of_eval fun j ↦
        measurable_selectedPairedBlockOverlap (left j) (left' j) (hs (a n) j) (ht (a n) j) (hb (a n) j)))) atTop (𝓝 Q) ∧
      Tendsto (fun n ↦ observationLaw (μ (a n)) ((hg (a n)).prodMk (Measurable.of_eval fun j ↦
        measurable_selectedScaledPairedCoordinateShare (left j) (left' j) (hs (a n) j) (ht (a n) j) (hb (a n) j) (i (a n) j))))
        atTop (𝓝 (gaussianPairedShareFamilyWithGeometryLaw Q)) := by
  let R n (x : BandMatrix (W n + 2) (L n)) j := selectedPairedBlockOverlap (left j) (left' j) (s n j) (t n j) (b n j) x
  have hR n : Measurable (R n) := Measurable.of_eval fun j ↦
    measurable_selectedPairedBlockOverlap (left j) (left' j) (hs n j) (ht n j) (hb n j)
  let U n := observationLaw (μ n) ((hg n).prodMk (hR n))
  have hObs n : (U n).map Prod.fst = observationLaw (μ n) (hg n) := ProbabilityMeasure.toMeasure_injective
    (Measure.map_map measurable_fst ((hg n).prodMk (hR n)))
  have hU : Tendsto (fun n ↦ (U n).map Prod.fst) atTop (𝓝 P) := hGeom.congr fun n ↦ (hObs n).symm
  let K : Set (I → ℝ) := univ.pi fun _ ↦ Icc 0 1
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hSupp n : ∀ᵐ y ∂(U n : Measure (X × (I → ℝ))), y.2 ∈ K := by
    apply (ae_map_iff ((hg n).prodMk (hR n)).aemeasurable (measurable_snd hK.isClosed.measurableSet)).mpr
    filter_upwards [hSupport n] with x hx
    intro j _
    obtain ⟨v, hv, hvb⟩ := hx (left j) (s n j x)
    obtain ⟨w, hw, hwb⟩ := hx (left' j) (t n j x)
    dsimp only [R, selectedPairedBlockOverlap]
    rw [hv, hw]
    exact blockProjectorDirectionOverlap_lineProjector_mem_Icc v w (b n j x) (hvb _) (hwb _)
  obtain ⟨a, Q, ha, hQ, hWeak⟩ := exists_probabilityMeasure_prod_subsequence_of_compact_snd U P hU K hK hSupp
  have hQSupp : ∀ᵐ y ∂(Q : Measure (X × (I → ℝ))), y.2 ∈ K :=
    ae_mem_closed_of_tendsto_probabilityMeasure (hK.isClosed.preimage continuous_snd) hWeak (fun n ↦ hSupp (a n))
  let μ' n : Measure (BandMatrix ((W ∘ a) n + 2) ((L ∘ a) n)) := μ (a n)
  let : ∀ n, IsProbabilityMeasure (μ' n) := fun n ↦ inferInstanceAs (IsProbabilityMeasure (μ (a n)))
  refine ⟨a, Q, ha, hQ, hQSupp.mono (fun y hy j ↦ hy j (mem_univ j)), hWeak, ?_⟩
  exact tendsto_selectedScaledPairedCoordinateShareFamily_with_geometry_of_vanishing_collisions (W ∘ a) (L ∘ a) (hW.comp ha.tendsto_atTop)
    μ' (fun n ↦ hInv (a n)) (fun n ↦ hSupport (a n)) left left'
    (fun n ↦ hs (a n)) (fun n ↦ ht (a n)) (fun n ↦ hsInv (a n)) (fun n ↦ htInv (a n))
    (fun n ↦ hg (a n)) (fun n ↦ hgInv (a n)) (fun n ↦ hb (a n)) (fun n ↦ hbInv (a n))
    (hBad.comp ha.tendsto_atTop) (fun n ↦ i (a n)) hWeak

set_option maxHeartbeats 4200000 in
theorem exists_selectedScaledPairedCoordinateShareFamily_subsequence_of_geometry
    {X : Type*} [MetricSpace X] [CompleteSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (W L : ℕ → ℕ) (hW : Tendsto W atTop atTop)
    (μ : ∀ n, Measure (BandMatrix (W n + 2) (L n))) [∀ n, IsProbabilityMeasure (μ n)]
    (hInv : ∀ n (U : BlockUnitaryFamily (W n + 2) (L n)), (μ n).map (unitaryBlockConjugation U) = μ n)
    (hSupport : ∀ n, ∀ᵐ x ∂μ n, HasPositiveOrientedBlockRepresentatives x)
    (left left' : I → Bool)
    {s t : ∀ n, I → BandMatrix (W n + 2) (L n) → Fin (Fintype.card (Site (W n + 2) (L n)))}
    (hs : ∀ n j, Measurable (s n j)) (ht : ∀ n j, Measurable (t n j))
    (hsInv : ∀ n j U x, s n j (unitaryBlockConjugation U x) = s n j x)
    (htInv : ∀ n j U x, t n j (unitaryBlockConjugation U x) = t n j x)
    {g : ∀ n, BandMatrix (W n + 2) (L n) → X} (hg : ∀ n, Measurable (g n))
    (hgInv : ∀ n U x, g n (unitaryBlockConjugation U x) = g n x)
    {b : ∀ n, I → BandMatrix (W n + 2) (L n) → Fin (L n)} (hb : ∀ n j, Measurable (b n j))
    (hbInv : ∀ n j U x, b n j (unitaryBlockConjugation U x) = b n j x)
    (hDistinct : ∀ n, ∀ᵐ x ∂μ n, Injective (fun j ↦ b n j x))
    (i : ∀ n, I → Fin (W n + 2)) {P : ProbabilityMeasure X}
    (hGeom : Tendsto (fun n ↦ observationLaw (μ n) (hg n)) atTop (𝓝 P)) :
    ∃ (a : ℕ → ℕ) (Q : ProbabilityMeasure (X × (I → ℝ))), StrictMono a ∧ Q.map Prod.fst = P ∧
      (∀ᵐ y ∂(Q : Measure (X × (I → ℝ))), ∀ j, y.2 j ∈ Icc (0 : ℝ) 1) ∧
      Tendsto (fun n ↦ observationLaw (μ (a n)) ((hg (a n)).prodMk (Measurable.of_eval fun j ↦
        measurable_selectedPairedBlockOverlap (left j) (left' j) (hs (a n) j) (ht (a n) j) (hb (a n) j)))) atTop (𝓝 Q) ∧
      Tendsto (fun n ↦ observationLaw (μ (a n)) ((hg (a n)).prodMk (Measurable.of_eval fun j ↦
        measurable_selectedScaledPairedCoordinateShare (left j) (left' j) (hs (a n) j) (ht (a n) j) (hb (a n) j) (i (a n) j))))
        atTop (𝓝 (gaussianPairedShareFamilyWithGeometryLaw Q)) := by
  have hZero n : (μ n).real (selectedBlockCollisionEvent (b n)) = 0 := by
    have h := ae_iff.mp (hDistinct n)
    simp only [Measure.real, selectedBlockCollisionEvent, h, ENNReal.toReal_zero]
  have hBad : Tendsto (fun n ↦ (μ n).real (selectedBlockCollisionEvent (b n))) atTop (𝓝 0) :=
    tendsto_const_nhds.congr (fun n ↦ (hZero n).symm)
  exact exists_selectedScaledPairedCoordinateShareFamily_subsequence_of_geometry_of_vanishing_collisions
    W L hW μ hInv hSupport left left' hs ht hsInv htInv hg hgInv hb hbInv hBad i hGeom

end NHBandPoisson
