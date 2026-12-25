module

public import NHBandPoisson.PeriodicNeighborhoodParticipationLimit
public import NHBandPoisson.PeriodicParticipationEnvelopeEvent

/-! Independent Gaussian limits for whole-eigenvector participation at
finitely many distinct spectral ranks in the localized Poisson regime. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal Matrix Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

theorem participationLocalizationError_le (W L : ℕ) (hW : 0 < W) (hL : 0 < L) :
    let N := ((W * L : ℕ) : ℝ)
    3 * (W : ℝ) ^ 3 * (N * (N ^ (-(6 : ℝ))) ^ 2) *
      ((L : ℝ) ^ 2 + (L : ℝ) ^ 4) ≤ 6 * N ^ (-(4 : ℝ)) := by
  intro N
  have hN : 0 < N := by dsimp [N]; exact_mod_cast Nat.mul_pos hW hL
  have hNW : (W : ℝ) ≤ N := by dsimp [N]; exact_mod_cast Nat.le_mul_of_pos_right W hL
  have hNL : (L : ℝ) ≤ N := by dsimp [N]; exact_mod_cast Nat.le_mul_of_pos_left L hW
  have hN₁ : 1 ≤ N := by dsimp [N]; exact_mod_cast (show 1 ≤ W * L from Nat.mul_pos hW hL)
  have hN₂ : N ^ 2 ≤ N ^ 4 := by
    calc
      _ = N ^ 2 * 1 := by ring
      _ ≤ N ^ 2 * N ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hN₁) (sq_nonneg _)
      _ = _ := by ring
  have hSum : (L : ℝ) ^ 2 + (L : ℝ) ^ 4 ≤ 2 * N ^ 4 := by
    have h₁ := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) L) hNL 2
    have h₂ := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) L) hNL 4
    linarith
  calc
    _ ≤ 3 * N ^ 3 * (N * (N ^ (-(6 : ℝ))) ^ 2) * (2 * N ^ 4) := by gcongr
    _ = _ := by
      rw [Real.rpow_neg hN.le, Real.rpow_neg hN.le]
      simp only [Real.rpow_ofNat]
      field_simp
      ring

def BulkPeriodicFullParticipationLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ, ∀ hL : (∀ n, 4 ≤ L n),
    Tendsto W atTop atTop → Tendsto (fun n ↦ (W n + 1) * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n + 1) ((W n + 1) * L n)) atTop (𝓝 0) →
    ∀ z : ℕ → ℂ, (∀ n, z n ∈ bulk δ) → ∀ (k : ℕ) (q : Fin k → ℕ), Injective q →
      ∀ (r : ∀ n, Fin k → Fin (Fintype.card (Site (W n + 1) (L n)))),
        (∀ᶠ n in atTop, ∀ i, (r n i).val = q i) → ∀ left : Fin k → Bool,
          let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
          let : ∀ n, NeZero (Fintype.card (Site (W n + 1) (L n))) :=
            fun n ↦ ⟨by rw [card_site]; exact (Nat.mul_pos (Nat.succ_pos _) (NeZero.pos (L n))).ne'⟩
          let s n := Real.sqrt (((((W n + 1) * L n) : ℕ) : ℝ) * bulkMeanDensityLimit (W n + 1) (z n))
          Tendsto (fun n ↦ observationLaw (fullOrientedLineAnchorLaw (W n + 1) (L n))
            (measurable_periodicRankFullParticipationObservation left (s n) (z n) (r n))) atTop
            (𝓝 ((observationLaw MarkedPoissonSample.law measurable_poissonSampledAnchorProfileJointObservation).prod
              (independentParticipationGaussianLaw (Fin k))))

set_option maxHeartbeats 2400000 in
theorem bulkPeriodicFullParticipationLaw_of_neighborhoodLaw
    (hNeighborhood : BulkPeriodicNeighborhoodParticipationLaw)
    (hCoupling : BulkPeriodicNearestBlockProfileCoupling)
    (hLower : ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ c > 0,
      ∀ W : ℕ, 1 ≤ W → ∀ z ∈ bulk δ, c ≤ bulkMeanDensityLimit W z) :
    BulkPeriodicFullParticipationLaw := by
  intro δ hδ hδ' W L hL hW hN hScale z hz k q hq r hr left _ _ s
  let w n := W n + 1
  let N n := w n * L n
  have hw n : 0 < w n := Nat.succ_pos _
  have hLpos n : 0 < L n := NeZero.pos _
  obtain ⟨C, hC, a, ha, E, hE, hGood⟩ :=
    eventually_exists_ringParticipationEnvelopeEvent (K := 6) (half_pos hδ) (by linarith) (by norm_num)
      w L hw hL hN
  let radius n := poissonCollarBlocks a (w n) (N n)
  obtain ⟨_, hRadius, hSmall⟩ := poissonCollarBlocks_singleCut_scale ha w L hw hL hN
    (singleCutBandwidthScale_of_poisson hN hScale)
  have hR : Tendsto (fun n ↦ 2 * (radius n : ℝ) / (L n : ℝ)) atTop (𝓝 0) := by
    simpa only [← mul_div_assoc, mul_zero] using hRadius.const_mul (2 : ℝ)
  have hS : ∀ᶠ n in atTop, 2 * radius n + 1 ≤ L n := by
    filter_upwards [hSmall] with n hn
    change 2 * radius n + 2 * radius n < L n at hn
    omega
  let X := SampledAnchorProfileJointObservation
  let : MetricSpace X := metrizableSpaceMetric _
  let μ n := fullOrientedLineAnchorLaw (w n) (L n)
  let F n := periodicRankNeighborhoodParticipationObservation left (s n) (z n) (r n) (radius n)
  let G n := periodicRankFullParticipationObservation left (s n) (z n) (r n)
  have hF n : Measurable (F n) := measurable_periodicRankNeighborhoodParticipationObservation left _ _ _ _
  have hG n : Measurable (G n) := measurable_periodicRankFullParticipationObservation left _ _ _
  apply tendsto_observationLaw_of_dist_tendsto_zero μ hF hG
    (hNeighborhood δ hδ hδ' W L hL hW hN hScale z hz k q hq r hr left radius hR hS)
  intro ε hε
  let B n i := {A : BandMatrix (w n) (L n) |
    periodicRadialRankEigenvalue (left i) (s n) (z n) (r n i) A ∉ bulk (δ / 2)}
  have hB n i : MeasurableSet (B n i) := (measurable_periodicRadialRankEigenvalue _ _ _ _)
    (measurableSet_bulk (δ / 2)).compl
  have hBlim i : Tendsto (fun n ↦ (matrixLaw (w n) (L n)).real (B n i)) atTop (𝓝 0) :=
    tendsto_real_radialRankEigenvalue_outside_bulk_of_coupling hCoupling hLower δ hδ hδ' w L hw hL hN hScale
      z hz (q i) (fun n ↦ r n i) (hr.mono fun _ hn ↦ hn i) (left i)
  have hNreal : Tendsto (fun n ↦ (N n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hRate : Tendsto (fun n ↦ C * (N n : ℝ) ^ (-(1 : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using ((tendsto_rpow_neg_atTop one_pos).comp hNreal).const_mul C
  have hErr : Tendsto (fun n ↦ 6 * (N n : ℝ) ^ (-(4 : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 4 by norm_num)).comp hNreal).const_mul 6
  have hSum : Tendsto (fun n ↦ C * (N n : ℝ) ^ (-(1 : ℝ)) +
      ∑ i, (matrixLaw (w n) (L n)).real (B n i)) atTop (𝓝 0) := by
    simpa using hRate.add (tendsto_finsetSum Finset.univ fun i _ ↦ hBlim i)
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) _ hSum
  filter_upwards [hGood, hS, hErr.eventually (gt_mem_nhds hε)] with n hn hSn hεn
  let U := (E n)ᶜ ∪ ⋃ i, B n i
  have hU : MeasurableSet U := (hE n).compl.union (MeasurableSet.iUnion (hB n))
  have hActual := ae_familyLineAnchorLaw_actualEigenlines (hw n)
    (fun j : OrientedLineLabels (w n) (L n) ↦ j.1) (select := fun j _ ↦ j.2) (fun _ ↦ measurable_const)
  have hPos := ae_familyLineAnchorLaw_has_positiveBlockVectors (hw n) (hL n)
    (fun j : OrientedLineLabels (w n) (L n) ↦ j.1) (select := fun j _ ↦ j.2) (fun _ ↦ measurable_const)
  have hSub : ∀ᵐ p ∂μ n, p ∈ {p | ε < dist (F n p) (G n p)} → p ∈ Prod.fst ⁻¹' U := by
    filter_upwards [hActual, hPos] with p hp hPosP hFar
    by_contra hOutside
    have hIn : p.1 ∈ E n := by
      by_contra h
      exact hOutside (Or.inl h)
    have hNear : dist (F n p) (G n p) ≤ ε := by
      rw [Prod.dist_eq, max_le_iff]
      constructor
      · change dist (periodicSampledAnchorProfileJointObservation (s n) (z n) p)
          (periodicSampledAnchorProfileJointObservation (s n) (z n) p) ≤ ε
        rw [dist_self]
        exact hε.le
      · apply (dist_pi_le_iff hε.le).mpr
        intro i
        let j : OrientedLineLabels (w n) (L n) :=
          (left i, periodicRadialRankLineIndex (left i) (s n) (z n) (r n i) p.1)
        obtain ⟨v, hv, hPair, hP, hMax⟩ := hp j
        obtain ⟨v', hP', hBlockPos⟩ := hPosP j
        have hProj : (fullRankSelectedEigenpair left (s n) (z n) (r n) p i).2 = lineProjector v := by
          cases hSide : left i <;> simpa [fullRankSelectedEigenpair, indexedOrientedEigenpair,
            indexedLeftEigenpair, indexedRightEigenpair, conjugateSpectralMark, j, hSide] using hP
        have hEq : lineProjector v' = lineProjector v := hP'.symm.trans hProj
        have hV b : 0 < blockMass v b := by
          rw [← markedBlockMass_lineProjector, ← hEq, markedBlockMass_lineProjector]
          exact hBlockPos b
        have hBulk : periodicRadialRankEigenvalue (left i) (s n) (z n) (r n i) p.1 ∈ bulk (δ / 2) := by
          by_contra h
          exact hOutside (Or.inr (mem_iUnion.mpr ⟨i, h⟩))
        let b := (readFullRankAnchorSubfamily left (s n) (z n) (r n) p).2 i
        have hBall := hn.2 p.1 hIn (left i) _ v b hv hBulk hPair hMax
        have h := abs_periodicRankParticipation_sub_neighborhood_le left (s n) (z n) (r n) p i hSn
          hv hV hProj hMax hBall
        rw [Real.dist_eq, abs_sub_comm]
        have hBound : 3 * ((W n : ℝ) + 1) ^ 3 * ((N n : ℝ) * ((N n : ℝ) ^ (-(6 : ℝ))) ^ 2) *
            ((L n : ℝ) ^ 2 + (L n : ℝ) ^ 4) ≤ 6 * (N n : ℝ) ^ (-(4 : ℝ)) := by
          simpa only [w, Nat.cast_add, Nat.cast_one] using
            participationLocalizationError_le (w n) (L n) (hw n) (hLpos n)
        exact h.trans (hBound.trans hεn.le)
    exact (not_lt_of_ge hNear) hFar
  have hMap : (μ n).real (Prod.fst ⁻¹' U) = (matrixLaw (w n) (L n)).real U := by
    rw [measureReal_def, ← Measure.map_apply measurable_fst hU, map_fst_fullOrientedLineAnchorLaw]
    rfl
  calc
    _ ≤ (μ n).real (Prod.fst ⁻¹' U) :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hSub)
    _ = (matrixLaw (w n) (L n)).real U := hMap
    _ ≤ (matrixLaw (w n) (L n)).real (E n)ᶜ + (matrixLaw (w n) (L n)).real (⋃ i, B n i) :=
      measureReal_union_le _ _
    _ ≤ _ := add_le_add hn.1 (measureReal_iUnion_fintype_le _)

end NHBandPoisson
