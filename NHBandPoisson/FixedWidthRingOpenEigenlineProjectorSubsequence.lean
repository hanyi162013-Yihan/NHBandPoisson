module

public import NHBandPoisson.FixedWidthRingOpenEigenlineProjectorLaw
public import NHBandPoisson.CompactSecondMarginalSubsequence

/-! At fixed width the Haar projector kernel is continuous in the
finite block partition and the unit directions. Compactness yields
joint subsequential limits with a given convergent spectral geometry. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {W k : ℕ}

def fixedWidthUnitProjectorStates (W k : ℕ) : Set (FixedWidthProjectorState W k) :=
  {p | ∀ j, directionLengthSq (p.2 j) = 1}

theorem isCompact_fixedWidthUnitProjectorStates :
    IsCompact (fixedWidthUnitProjectorStates W k) := by
  let S : Set (Fin k → Fin W → ℂ) := {p | ∀ j r, p j r ∈ closedBall (0 : ℂ) 1}
  have hS : IsCompact S := isCompact_pi_infinite
    (fun _ : Fin k ↦ isCompact_pi_infinite (fun _ : Fin W ↦ isCompact_closedBall (0 : ℂ) 1))
  have hClosed : IsClosed (fixedWidthUnitProjectorStates W k) := by
    have hEq : fixedWidthUnitProjectorStates W k =
        ⋂ j : Fin k, (fun p : FixedWidthProjectorState W k ↦ directionLengthSq (p.2 j)) ⁻¹' {1} := by
      ext p
      simp [fixedWidthUnitProjectorStates]
    rw [hEq]
    exact isClosed_iInter fun j ↦ isClosed_singleton.preimage
      (continuous_directionLengthSq.comp ((continuous_apply j).comp continuous_snd))
  apply (isCompact_univ.prod hS).of_isClosed_subset hClosed
  intro p hp
  refine ⟨mem_univ _, ?_⟩
  intro j r
  rw [mem_closedBall, dist_zero_right]
  have hsum : ‖p.2 j r‖ ^ 2 ≤ directionLengthSq (p.2 j) :=
    Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖p.2 j i‖) (Finset.mem_univ r)
  have hj : directionLengthSq (p.2 j) = 1 := hp j
  exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp (by linarith)

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem continuous_fixedWidthProjectorReadout :
    Continuous (fixedWidthProjectorReadout (X := X) (k := k) (W := W)) :=
  (continuous_fst.comp continuous_fst).prodMk
    (continuous_fixedWidthHaarProjectorRows.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))

theorem continuous_fixedWidthEigenlineProjectorWithGeometryLaw [PseudoMetrizableSpace X] :
    Continuous (fixedWidthEigenlineProjectorWithGeometryLaw (X := X) (k := k) (W := W)) := by
  let P : ProbabilityMeasure (Fin k → ComplexUnitary (Fin W)) :=
    ⟨Measure.pi (fun _ : Fin k ↦ complexUnitaryHaar (Fin W)), inferInstance⟩
  have hProd : Continuous (fun Q : ProbabilityMeasure (X × FixedWidthProjectorState W k) ↦ Q.prod P) :=
    ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_const)
  exact (ProbabilityMeasure.continuous_map continuous_fixedWidthProjectorReadout).comp hProd

set_option maxHeartbeats 12500000 in
theorem exists_fixedWidthRingOpenEigenlineProjector_subsequence
    {X : Type*} [MetricSpace X] [CompleteSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {d : ℕ} (L : ℕ → ℕ) (hL : ∀ n, 4 ≤ L n) (ordinaryOpen left : Fin k → Bool)
    {s : ∀ n, Fin k → BandMatrix (d + 1) (L n) → Fin (Fintype.card (Site (d + 1) (L n)))}
    (hs : ∀ n j, Measurable (s n j)) (hsInv : ∀ n j U x, s n j (unitaryBlockConjugation U x) = s n j x)
    {b : ∀ n, Fin k → BandMatrix (d + 1) (L n) → Fin (L n)} (hb : ∀ n j, Measurable (b n j))
    (hbInv : ∀ n j U x, b n j (unitaryBlockConjugation U x) = b n j x)
    {g : ∀ n, BandMatrix (d + 1) (L n) → X} (hg : ∀ n, Measurable (g n))
    (hgInv : ∀ n U x, g n (unitaryBlockConjugation U x) = g n x)
    {P : ProbabilityMeasure X} (hGeom : Tendsto (fun n ↦ observationLaw (matrixLaw (d + 1) (L n)) (hg n)) atTop (𝓝 P)) :
    let hD n := (hg n).prodMk (measurable_fixedWidthRingOpenProjectorState ordinaryOpen left (hs n) (hb n))
    let hM n := (hg n).prodMk (measurable_fixedWidthRingOpenEigenlineProjectorRows ordinaryOpen left (hs n) (hb n))
    ∃ (t : ℕ → ℕ) (Q : ProbabilityMeasure (X × FixedWidthProjectorState (d + 1) k)), StrictMono t ∧ Q.map Prod.fst = P ∧
      (∀ᵐ p ∂(Q : Measure (X × FixedWidthProjectorState (d + 1) k)), p.2 ∈ fixedWidthUnitProjectorStates (d + 1) k) ∧
      Tendsto (fun n ↦ observationLaw (matrixLaw (d + 1) (L (t n))) (hD (t n))) atTop (𝓝 Q) ∧
      Tendsto (fun n ↦ observationLaw (matrixLaw (d + 1) (L (t n))) (hM (t n))) atTop
        (𝓝 (fixedWidthEigenlineProjectorWithGeometryLaw Q)) := by
  intro hD hM
  let K := fixedWidthUnitProjectorStates (d + 1) k
  have hK : IsCompact K := isCompact_fixedWidthUnitProjectorStates
  let R n := observationLaw (matrixLaw (d + 1) (L n)) (hD n)
  have hProj n : (R n).map Prod.fst = observationLaw (matrixLaw (d + 1) (L n)) (hg n) :=
    ProbabilityMeasure.toMeasure_injective (Measure.map_map measurable_fst (hD n))
  have hSupp n : ∀ᵐ p ∂(R n : Measure (X × FixedWidthProjectorState (d + 1) k)), p.2 ∈ K := by
    apply (ae_map_iff (hD n).aemeasurable (measurable_snd hK.isClosed.measurableSet)).mpr
    filter_upwards [ae_matrixLaw_hasPositiveOrientedBlockRepresentatives_cutPairView (Nat.succ_pos d) (hL n)] with x hx
    intro j
    exact directionLengthSq_fixedWidthRingOpenEigenlineDirections_eq_one ordinaryOpen left (s n) (b n) hx j
  obtain ⟨t, Q, ht, hQ, hWeak⟩ := exists_probabilityMeasure_prod_subsequence_of_compact_snd
    R P (hGeom.congr fun n ↦ (hProj n).symm) K hK hSupp
  let : PseudoMetricSpace (X × FixedWidthProjectorState (d + 1) k) :=
    pseudoMetrizableSpacePseudoMetric _
  have hUnit := ae_mem_closed_of_tendsto_probabilityMeasure (hK.isClosed.preimage continuous_snd) hWeak
    (fun n ↦ hSupp (t n))
  refine ⟨t, Q, ht, hQ, hUnit, hWeak, ?_⟩
  have hCont : Continuous (fixedWidthEigenlineProjectorWithGeometryLaw (X := X) (W := d + 1) (k := k)) :=
    continuous_fixedWidthEigenlineProjectorWithGeometryLaw
  have hLim : Tendsto (fun n ↦ fixedWidthEigenlineProjectorWithGeometryLaw (R (t n))) atTop
      (𝓝 (fixedWidthEigenlineProjectorWithGeometryLaw Q)) :=
    hCont.continuousAt.tendsto.comp hWeak
  refine hLim.congr fun n ↦ ?_
  exact (observationLaw_fixedWidthRingOpenEigenlineProjectorRows_eq (hL (t n)) ordinaryOpen left
    (hs (t n)) (hsInv (t n)) (hb (t n)) (hbInv (t n)) (hg (t n)) (hgInv (t n))).symm

end NHBandPoisson
