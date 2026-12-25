module

public import NHBandPoisson.PeriodicParticipationEnvelopeEvent

/-! At any fixed finite family of sampled ranks, normalized marked
eigenvectors retain almost all their mass in shrinking cyclic collars. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

def periodicRankCollarEvent {W L k : ℕ} [NeZero L]
    (left : Fin k → Bool) (s : ℝ) (z : ℂ) (r : Fin k → Fin (Fintype.card (Site W L)))
    (radius : ℕ) (η : ℝ) : Set (FullAnchorInput W L) :=
  {x | ∀ i, ∃ v : BandVector W L,
    totalMass v = 1 ∧ (∀ b, 0 < blockMass v b) ∧
    (fullRankSelectedEigenpair left s z r x i).2 = lineProjector v ∧
    IsBlockMassMaximizer (blockMass v) ((readFullRankAnchorSubfamily left s z r x).2 i) ∧
    1 - η ≤ ∑ b ∈ cyclicBlockBall ((readFullRankAnchorSubfamily left s z r x).2 i) radius, blockMass v b}

set_option maxHeartbeats 2900000 in
theorem exists_periodicRankCollarEvent_tendsto
    (hCoupling : BulkPeriodicNearestBlockProfileCoupling)
    (hLower : ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ c > 0,
      ∀ W : ℕ, 1 ≤ W → ∀ z ∈ bulk δ, c ≤ bulkMeanDensityLimit W z)
    {δ K : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) (hK : 0 ≤ K)
    (W L : ℕ → ℕ) [∀ n, NeZero (L n)]
    (hW : ∀ n, 0 < W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n * L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ)
    {k : ℕ} (q : Fin k → ℕ)
    (r : ∀ n, Fin k → Fin (Fintype.card (Site (W n) (L n))))
    (hr : ∀ᶠ n in atTop, ∀ i, (r n i).val = q i)
    (left : Fin k → Bool) :
    let N n := W n * L n
    let s n := Real.sqrt ((N n : ℝ) * bulkMeanDensityLimit (W n) (z n))
    let η n := (N n : ℝ) * ((N n : ℝ) ^ (-K)) ^ 2
    ∃ radius : ℕ → ℕ,
      Tendsto (fun n ↦ 2 * (radius n : ℝ) / (L n : ℝ)) atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, 2 * radius n + 1 ≤ L n) ∧
      Tendsto (fun n ↦ (fullOrientedLineAnchorLaw (W n) (L n)).real
        (periodicRankCollarEvent left (s n) (z n) (r n) (radius n) (η n))ᶜ) atTop (𝓝 0) := by
  intro N s η
  obtain ⟨C, hC, a, ha, E, hE, hGood⟩ :=
    eventually_exists_ringParticipationEnvelopeEvent (K := K) (half_pos hδ) (by linarith) hK W L hW hL hN
  let radius n := poissonCollarBlocks a (W n) (N n)
  obtain ⟨_, hRadius, hSmall⟩ := poissonCollarBlocks_singleCut_scale ha W L hW hL hN
    (singleCutBandwidthScale_of_poisson hN hScale)
  refine ⟨radius, ?_, ?_, ?_⟩
  · simpa only [← mul_div_assoc, mul_zero] using hRadius.const_mul (2 : ℝ)
  · filter_upwards [hSmall] with n hn
    change 2 * radius n + 2 * radius n < L n at hn
    omega
  let μ n := fullOrientedLineAnchorLaw (W n) (L n)
  let B n i := {M : BandMatrix (W n) (L n) |
    periodicRadialRankEigenvalue (left i) (s n) (z n) (r n i) M ∉ bulk (δ / 2)}
  have hB n i : MeasurableSet (B n i) := (measurable_periodicRadialRankEigenvalue _ _ _ _)
    (measurableSet_bulk (δ / 2)).compl
  have hBlim i : Tendsto (fun n ↦ (matrixLaw (W n) (L n)).real (B n i)) atTop (𝓝 0) :=
    tendsto_real_radialRankEigenvalue_outside_bulk_of_coupling hCoupling hLower δ hδ hδ' W L hW hL hN hScale
      z hz (q i) (fun n ↦ r n i) (hr.mono fun _ hn ↦ hn i) (left i)
  have hNreal : Tendsto (fun n ↦ (N n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hRate : Tendsto (fun n ↦ C * (N n : ℝ) ^ (-(1 : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using ((tendsto_rpow_neg_atTop one_pos).comp hNreal).const_mul C
  have hSum : Tendsto (fun n ↦ C * (N n : ℝ) ^ (-(1 : ℝ)) +
      ∑ i, (matrixLaw (W n) (L n)).real (B n i)) atTop (𝓝 0) := by
    simpa using hRate.add (tendsto_finsetSum Finset.univ fun i _ ↦ hBlim i)
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) _ hSum
  filter_upwards [hGood] with n hn
  let U := (E n)ᶜ ∪ ⋃ i, B n i
  have hU : MeasurableSet U := (hE n).compl.union (MeasurableSet.iUnion (hB n))
  have hActual := ae_familyLineAnchorLaw_actualEigenlines (hW n)
    (fun j : OrientedLineLabels (W n) (L n) ↦ j.1) (select := fun j _ ↦ j.2) (fun _ ↦ measurable_const)
  have hPos := ae_familyLineAnchorLaw_has_positiveBlockVectors (hW n) (hL n)
    (fun j : OrientedLineLabels (W n) (L n) ↦ j.1) (select := fun j _ ↦ j.2) (fun _ ↦ measurable_const)
  have hSub : ∀ᵐ x ∂μ n, x ∈ (periodicRankCollarEvent left (s n) (z n) (r n) (radius n) (η n))ᶜ →
      x ∈ Prod.fst ⁻¹' U := by
    filter_upwards [hActual, hPos] with x hx hPosX hBad
    by_contra hOutside
    apply hBad
    have hIn : x.1 ∈ E n := by
      by_contra h
      exact hOutside (Or.inl h)
    intro i
    let j : OrientedLineLabels (W n) (L n) :=
      (left i, periodicRadialRankLineIndex (left i) (s n) (z n) (r n i) x.1)
    obtain ⟨v, hv, hPair, hP, hMax⟩ := hx j
    obtain ⟨v', hP', hBlockPos⟩ := hPosX j
    have hProj : (fullRankSelectedEigenpair left (s n) (z n) (r n) x i).2 = lineProjector v := by
      cases hSide : left i <;> simpa [fullRankSelectedEigenpair, indexedOrientedEigenpair,
        indexedLeftEigenpair, indexedRightEigenpair, conjugateSpectralMark, j, hSide] using hP
    have hEq : lineProjector v' = lineProjector v := hP'.symm.trans hProj
    have hV b : 0 < blockMass v b := by
      rw [← markedBlockMass_lineProjector, ← hEq, markedBlockMass_lineProjector]
      exact hBlockPos b
    have hBulk : periodicRadialRankEigenvalue (left i) (s n) (z n) (r n i) x.1 ∈ bulk (δ / 2) := by
      by_contra h
      exact hOutside (Or.inr (mem_iUnion.mpr ⟨i, h⟩))
    let c := (readFullRankAnchorSubfamily left (s n) (z n) (r n) x).2 i
    exact ⟨v, hv, hV, hProj, hMax, hn.2 x.1 hIn (left i) _ v c hv hBulk hPair hMax⟩
  have hMap : (μ n).real (Prod.fst ⁻¹' U) = (matrixLaw (W n) (L n)).real U := by
    rw [measureReal_def, ← Measure.map_apply measurable_fst hU, map_fst_fullOrientedLineAnchorLaw]
    rfl
  calc
    _ ≤ (μ n).real (Prod.fst ⁻¹' U) :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hSub)
    _ = (matrixLaw (W n) (L n)).real U := hMap
    _ ≤ (matrixLaw (W n) (L n)).real (E n)ᶜ + (matrixLaw (W n) (L n)).real (⋃ i, B n i) :=
      measureReal_union_le _ _
    _ ≤ _ := add_le_add hn.1 (measureReal_iUnion_fintype_le _)

end NHBandPoisson
