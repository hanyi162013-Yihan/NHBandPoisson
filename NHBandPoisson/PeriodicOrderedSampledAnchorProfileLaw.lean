module

public import NHBandPoisson.PeriodicAllAnchorCoordinateControl
public import NHBandPoisson.CountableRareEventExtraction

/-! All radial ranks can be observed jointly with sampled maximizing
blocks and circular profiles centered at their respective anchors. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Metric Function
open scoped ENNReal Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

def BulkPeriodicOrderedSampledAnchorProfileLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ,
    ∀ hW : (∀ n, 1 ≤ W n), ∀ hL : (∀ n, 4 ≤ L n), Tendsto (fun n ↦ W n * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0) →
    ∀ (z : ℕ → ℂ), (∀ n, z n ∈ bulk δ) →
      let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
      let : ∀ n, NeZero (Fintype.card (Site (W n) (L n))) :=
        fun n ↦ ⟨by rw [card_site]; exact (Nat.mul_pos (hW n) (NeZero.pos (L n))).ne'⟩
      let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
      Tendsto (fun n ↦ observationLaw (fullOrientedLineAnchorLaw (W n) (L n))
        (measurable_orderedFullSampledAnchorProfiles (s n) (z n))) atTop
        (𝓝 (observationLaw MarkedPoissonSample.law measurable_poissonOrderedSampledAnchorProfiles))

set_option maxHeartbeats 1400000 in
theorem bulkPeriodicOrderedSampledAnchorProfileLaw_of_nearest_and_centeredLimits
    (hCoupling : BulkPeriodicNearestMarkedCoupling)
    (hLoc : BulkPeriodicEigenvectorMaximizersAgree)
    (hCircle : BulkPeriodicRadialRankCenteredCircleProfileLimit) :
    BulkPeriodicOrderedSampledAnchorProfileLaw := by
  intro δ hδ hδ' W L hW hL hN hScale z hz
  let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
  let : ∀ n, NeZero (Fintype.card (Site (W n) (L n))) :=
    fun n ↦ ⟨by rw [card_site]; exact (Nat.mul_pos (hW n) (NeZero.pos (L n))).ne'⟩
  let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
  let r (q n : ℕ) := rankIndexWithFallback (Fintype.card (Site (W n) (L n))) q
  have hr (q : ℕ) : ∀ᶠ n in atTop, (r q n).val = q := by
    filter_upwards [hN.eventually_gt_atTop q] with n hn
    apply rankIndexWithFallback_val_eq
    rwa [card_site]
  obtain ⟨P, hTarget, hMatrix, hAS⟩ := hCoupling δ hδ hδ' W L hW hL hN hScale z hz
  let S := WholeLocationCouplingSpace W L
  let τ (p : S) := p.1.1
  let π n (p : S) := p.2 n
  have hτ : Measurable τ := measurable_fst.comp measurable_fst
  have hπ n : Measurable (π n) := (measurable_pi_apply n).comp measurable_snd
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hτ.aemeasurable).mp (hTarget.symm ▸ inferInstance)
  let Q := P.prod uniformBlockLocationLaw
  let ξ (p : S × ℝ) := τ p.1
  have hξ : Measurable ξ := hτ.comp measurable_fst
  have hProj : Q.map Prod.fst = P := by
    change (P.prod uniformBlockLocationLaw).map Prod.fst = P
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hMapξ : Q.map ξ = MarkedPoissonSample.law := by
    change Q.map (τ ∘ Prod.fst) = _
    rw [← Measure.map_map hτ measurable_fst, hProj]
    exact hTarget
  let A n (p : S × ℝ) := fullAnchorSeedReadout (W n) (L n) (π n p.1, p.2)
  have hA n : Measurable (A n) := measurable_fullAnchorSeedReadout.comp ((hπ n).prodMap measurable_id)
  let μ n := fullOrientedLineAnchorLaw (W n) (L n)
  have hMap n : Q.map (A n) = μ n :=
    map_lift_fullAnchorSeedReadout P (hπ n) (hMatrix n)
  have hReference : ∀ᵐ p ∂Q, Tendsto (fun n ↦ periodicOrderedMarkedPoints (s n) (z n) (A n p).1) atTop
      (𝓝 (poissonOrderedMarkedPoints (ξ p))) :=
    ae_of_ae_map measurable_fst.aemeasurable (hProj.symm ▸ hAS)
  let F n := orderedFullSampledAnchorProfiles (W := W n) (L := L n) (s n) (z n)
  let G := poissonOrderedSampledAnchorProfiles
  have hF n : Measurable (F n) := measurable_orderedFullSampledAnchorProfiles (s n) (z n)
  have hG : Measurable G := measurable_poissonOrderedSampledAnchorProfiles
  have hLaw n : observationLaw Q ((hF n).comp (hA n)) = observationLaw (μ n) (hF n) := by
    apply ProbabilityMeasure.toMeasure_injective
    change Q.map (F n ∘ A n) = _
    rw [← Measure.map_map (hF n) (hA n), hMap n]
    rfl
  have hModel : observationLaw Q (hG.comp hξ) = observationLaw MarkedPoissonSample.law hG := by
    apply ProbabilityMeasure.toMeasure_injective
    change Q.map (G ∘ ξ) = _
    rw [← Measure.map_map hG hξ, hMapξ]
    rfl
  let B (q : ℕ) (left : Bool) (n : ℕ) (p : FullAnchorInput (W n) (L n)) :=
    (periodicNearestMarkedPoint false left (s n) (z n) p.1 (r q n).val, circleZeroProfileMark)
  let Bad (q : ℕ) (left : Bool) (d : ℝ) (n : ℕ) := {p | d < dist (F n p q left) (B q left n p)}
  have hWeak := bulkPeriodicNearestMarkedLaw_of_coupling hCoupling
  have hBad (q : ℕ) (left : Bool) (d : ℝ) (hd : 0 < d) :
      Tendsto (fun n ↦ (μ n).real (Bad q left d n)) atTop (𝓝 0) := by
    let E n := {p | d < |(F n p q left).1.2 - (B q left n p).1.2|}
    let D n := {p | d < dist (F n p q left).2 circleZeroProfileMark}
    have he (n : ℕ) : Bad q left d n = E n ∪ D n := by
      ext p
      have hSpec : (F n p q left).1.1 = (B q left n p).1.1 := rfl
      change d < dist (F n p q left) (B q left n p) ↔
        d < |(F n p q left).1.2 - (B q left n p).1.2| ∨ d < dist (F n p q left).2 circleZeroProfileMark
      have hInner : dist (F n p q left).1 (B q left n p).1 =
          |(F n p q left).1.2 - (B q left n p).1.2| := by
        rw [Prod.dist_eq, hSpec, dist_self, Real.dist_eq, max_eq_right (abs_nonneg _)]
      rw [Prod.dist_eq, hInner, lt_max_iff]
    have hE : Tendsto (fun n ↦ (μ n).real (E n)) atTop (𝓝 0) :=
      tendsto_real_fullSampledRankAnchor_far hLoc hWeak δ hδ hδ' W L hW hL hN hScale z hz
        q (r q) (hr q) left hd
    have hD : Tendsto (fun n ↦ (μ n).real (D n)) atTop (𝓝 0) :=
      tendsto_real_fullSampledRankProfile_far hCircle δ hδ hδ' W L hW hL hN hScale z hz
        q (r q) (hr q) left hd
    have hPlus : Tendsto (fun n ↦ (μ n).real (E n) + (μ n).real (D n)) atTop (𝓝 0) := by
      simpa only [zero_add] using hE.add hD
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hPlus
    rw [he]
    exact measureReal_union_le _ _
  change Tendsto (fun n ↦ observationLaw (μ n) (hF n)) atTop
    (𝓝 (observationLaw MarkedPoissonSample.law hG))
  simp_rw [← hLaw, ← hModel]
  apply tendsto_of_subseq_tendsto
  intro ψ hψ
  let d (l : ℕ) := 1 / ((l : ℝ) + 1)
  have hd (l : ℕ) : 0 < d l := by dsimp [d]; positivity
  let J := ℕ × Bool × ℕ
  let Fail (j n : ℕ) : Set (S × ℝ) :=
    match Encodable.decode (α := J) j with
    | none => ∅
    | some (q, left, l) => A (ψ n) ⁻¹' Bad q left (d l) (ψ n)
  have hFail (j : ℕ) : Tendsto (fun n ↦ Q.real (Fail j n)) atTop (𝓝 0) := by
    cases he : Encodable.decode (α := J) j with
    | none => simpa only [Fail, he, measureReal_empty] using (tendsto_const_nhds (x := (0 : ℝ)))
    | some p =>
      obtain ⟨q, left, l⟩ := p
      refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) ((hBad q left (d l) (hd l)).comp hψ)
      have hLe := Measure.le_map_apply (μ := Q) (hA (ψ n)).aemeasurable (Bad q left (d l) (ψ n))
      rw [hMap (ψ n)] at hLe
      exact ENNReal.toReal_mono (measure_ne_top _ _) (by simpa only [Fail, he] using hLe)
  obtain ⟨φ, hφ, hAvoid⟩ := exists_strictMono_ae_eventually_avoids_countable_events Q Fail hFail
  refine ⟨φ, tendsto_observationLaw_of_ae_tendsto Q (fun n ↦ (hF (ψ (φ n))).comp (hA (ψ (φ n))))
    (hG.comp hξ) ?_⟩
  filter_upwards [hAvoid, hReference] with p hp hRef
  let m n := ψ (φ n)
  have hM : Tendsto m atTop atTop := hψ.comp hφ.tendsto_atTop
  apply tendsto_pi_nhds.mpr
  intro q
  apply tendsto_pi_nhds.mpr
  intro left
  have hOrig := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hRef q) false) left).comp hM
  have hAnchor : Tendsto (fun n ↦ B q left (m n) (A (m n) p)) atTop
      (𝓝 (G (ξ p) q left)) := by
    apply (hOrig.prodMk_nhds tendsto_const_nhds).congr'
    filter_upwards [hM.eventually (hr q)] with n hn
    change (periodicNearestMarkedPoint false left (s (m n)) (z (m n)) (A (m n) p).1 q,
      circleZeroProfileMark) = _
    simp only [B, hn]
  have hNear : Tendsto (fun n ↦ dist (B q left (m n) (A (m n) p)) (F (m n) (A (m n) p) q left)) atTop
      (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hTiny : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨l, hl⟩ := ((tendsto_order.mp hTiny).2 ε hε).exists
    filter_upwards [hp (Encodable.encode (α := J) (q, left, l))] with n hn
    have hIn : A (m n) p ∉ Bad q left (d l) (m n) := by
      simpa only [Fail, Encodable.encodek, m, mem_preimage] using hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_comm]
    exact (le_of_not_gt hIn).trans_lt hl
  exact hAnchor.congr_dist hNear

abbrev FullAnchorCouplingSpace (W L : ℕ → ℕ) :=
  (MarkedPoissonSample.State × ℝ) × (∀ n, FullAnchorInput (W n) (L n))

def BulkPeriodicOrderedSampledAnchorProfileCoupling : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ,
    ∀ hW : (∀ n, 1 ≤ W n), ∀ hL : (∀ n, 4 ≤ L n), Tendsto (fun n ↦ W n * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0) →
    ∀ (z : ℕ → ℂ), (∀ n, z n ∈ bulk δ) →
      let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
      let : ∀ n, NeZero (Fintype.card (Site (W n) (L n))) :=
        fun n ↦ ⟨by rw [card_site]; exact (Nat.mul_pos (hW n) (NeZero.pos (L n))).ne'⟩
      let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
      ∃ P : Measure (FullAnchorCouplingSpace W L),
        P.map (fun p ↦ p.1.1) = MarkedPoissonSample.law ∧
          (∀ n, P.map (fun p ↦ p.2 n) = fullOrientedLineAnchorLaw (W n) (L n)) ∧
          ∀ᵐ p ∂P, Tendsto (fun n ↦ orderedFullSampledAnchorProfiles (s n) (z n) (p.2 n)) atTop
            (𝓝 (poissonOrderedSampledAnchorProfiles p.1.1))

theorem bulkPeriodicOrderedSampledAnchorProfileCoupling_of_law
    (hLaw : BulkPeriodicOrderedSampledAnchorProfileLaw) : BulkPeriodicOrderedSampledAnchorProfileCoupling := by
  intro δ hδ hδ' W L hW hL hN hScale z hz
  let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
  let : ∀ n, NeZero (Fintype.card (Site (W n) (L n))) :=
    fun n ↦ ⟨by rw [card_site]; exact (Nat.mul_pos (hW n) (NeZero.pos (L n))).ne'⟩
  let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
  exact exists_fullSequenceObservationCoupling_of_pseudometrizable
    (fun n ↦ fullOrientedLineAnchorLaw (W n) (L n)) MarkedPoissonSample.law
    (fun n ↦ orderedFullSampledAnchorProfiles (s n) (z n))
    (fun n ↦ measurable_orderedFullSampledAnchorProfiles (s n) (z n))
    poissonOrderedSampledAnchorProfiles measurable_poissonOrderedSampledAnchorProfiles
    (hLaw δ hδ hδ' W L hW hL hN hScale z hz)

end NHBandPoisson
