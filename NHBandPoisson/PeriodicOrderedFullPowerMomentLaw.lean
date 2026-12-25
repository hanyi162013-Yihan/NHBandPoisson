module

public import NHBandPoisson.PeriodicFullPowerMomentLimit
public import NHBandPoisson.DisjointPowerGaussianProduct
public import NHBandPoisson.PeriodicOrderedAnchorDirectionLaw

/-! The entire ordered sequence of whole-eigenvector site power
marks converges jointly with the sampled spectral and profile geometry. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {W L : ℕ} [NeZero L] [NeZero (Fintype.card (Site (W + 1) L))]

def centeredMarkedSitePowerMoment (j W : ℕ) (P : BandMatrix (W + 1) L) : ℝ :=
  markedSitePowerMomentVector (fun _ : Unit ↦ j) W P ()

theorem measurable_centeredMarkedSitePowerMoment (j W : ℕ) :
    Measurable (centeredMarkedSitePowerMoment (L := L) j W) :=
  (PiLp.continuous_apply 2 (fun _ : Unit ↦ ℝ) ()).measurable.comp
    (measurable_markedSitePowerMomentVector (fun _ : Unit ↦ j) W)

def periodicOrderedFullPowerMomentObservation (j : ℕ) (left : ℕ → Bool) (s : ℝ) (z : ℂ)
    (p : FullAnchorInput (W + 1) L) : SampledAnchorProfileJointObservation × (ℕ → ℝ) :=
  (periodicSampledAnchorProfileJointObservation s z p, fun q ↦
    centeredMarkedSitePowerMoment j W (indexedOrientedEigenpair (left q)
      (periodicRadialRankLineIndex (left q) s z (rankIndexWithFallback _ q) p.1) p.1).2)

theorem measurable_periodicOrderedFullPowerMomentObservation (j : ℕ) (left : ℕ → Bool) (s : ℝ) (z : ℂ) :
    Measurable (periodicOrderedFullPowerMomentObservation (W := W) (L := L) j left s z) :=
  (measurable_periodicSampledAnchorProfileJointObservation s z).prodMk
    (Measurable.of_eval fun q ↦ (measurable_centeredMarkedSitePowerMoment j W).comp
      (measurable_snd.comp ((measurable_selectedReadout
        (measurable_periodicRadialRankLineIndex (left q) s z (rankIndexWithFallback _ q))
        (measurable_indexedOrientedEigenpair (left q))).comp measurable_fst)))

theorem map_periodicOrderedFullPowerMomentLaw_prefix (j : ℕ) (left : ℕ → Bool) (s : ℝ) (z : ℂ) (m : ℕ) :
    (observationLaw (fullOrientedLineAnchorLaw (W + 1) L)
      (measurable_periodicOrderedFullPowerMomentObservation j left s z)).map (readOrderedPrefix m) =
      (observationLaw (fullOrientedLineAnchorLaw (W + 1) L)
        (measurable_periodicRankFullPowerObservation (fun _ : Fin m ↦ j) (fun i ↦ left i.val) s z
          (fun i ↦ rankIndexWithFallback _ i.val))).map
            (Prod.map id (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ))) := by
  apply ProbabilityMeasure.toMeasure_injective
  let R := periodicOrderedFullPowerMomentObservation (W := W) (L := L) j left s z
  let P := readOrderedPrefix (X := SampledAnchorProfileJointObservation) (Y := ℝ) m
  have hP : Measurable P :=
    measurable_fst.prodMk (Measurable.of_eval fun i ↦ (measurable_pi_apply i.val).comp measurable_snd)
  have hF : Measurable (Prod.map (id : SampledAnchorProfileJointObservation → SampledAnchorProfileJointObservation)
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)) :
        EuclideanSpace ℝ (Fin m) → (Fin m → ℝ))) :=
    measurable_id.prodMap (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).continuous.measurable
  change ((fullOrientedLineAnchorLaw (W + 1) L).map R).map P = _
  rw [Measure.map_map hP (measurable_periodicOrderedFullPowerMomentObservation j left s z)]
  change _ = ((fullOrientedLineAnchorLaw (W + 1) L).map
    (periodicRankFullPowerObservation (fun _ : Fin m ↦ j) (fun i ↦ left i.val) s z
      (fun i ↦ rankIndexWithFallback _ i.val))).map _
  rw [Measure.map_map hF (measurable_periodicRankFullPowerObservation _ _ _ _ _)]
  rfl

def BulkPeriodicOrderedFullPowerMomentLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ, ∀ hL : (∀ n, 4 ≤ L n),
    Tendsto W atTop atTop → Tendsto (fun n ↦ (W n + 1) * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n + 1) ((W n + 1) * L n)) atTop (𝓝 0) →
    ∀ z : ℕ → ℂ, (∀ n, z n ∈ bulk δ) → ∀ j : ℕ, j ≠ 0 → ∀ left : ℕ → Bool,
      let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
      let : ∀ n, NeZero (Fintype.card (Site (W n + 1) (L n))) :=
        fun n ↦ ⟨by rw [card_site]; exact (Nat.mul_pos (Nat.succ_pos _) (NeZero.pos (L n))).ne'⟩
      let s n := Real.sqrt (((((W n + 1) * L n) : ℕ) : ℝ) * bulkMeanDensityLimit (W n + 1) (z n))
      Tendsto (fun n ↦ observationLaw (fullOrientedLineAnchorLaw (W n + 1) (L n))
        (measurable_periodicOrderedFullPowerMomentObservation j left (s n) (z n))) atTop
        (𝓝 ((observationLaw MarkedPoissonSample.law measurable_poissonSampledAnchorProfileJointObservation).prod
          (iidOrderedAnchorDirectionLaw (sitePowerMomentGaussianLaw j))))

theorem bulkPeriodicOrderedFullPowerMomentLaw_of_finiteLaw
    (hFinite : BulkPeriodicFullPowerMomentLaw) : BulkPeriodicOrderedFullPowerMomentLaw := by
  intro δ hδ hδ' W L hL hW hN hScale z hz j hj left _ _ s
  apply tendsto_probabilityMeasure_of_orderedPrefixes
  intro m
  simp_rw [map_periodicOrderedFullPowerMomentLaw_prefix, map_poissonFullAnchor_iidOrderedDirectionLaw_prefix]
  have hr : ∀ᶠ n in atTop, ∀ i : Fin m,
      (rankIndexWithFallback (Fintype.card (Site (W n + 1) (L n))) i.val).val = i.val := by
    filter_upwards [hN.eventually_ge_atTop m] with n hn i
    apply rankIndexWithFallback_val_eq
    rw [card_site]
    exact i.isLt.trans_le hn
  have hT := hFinite δ hδ hδ' W L hL hW hN hScale z hz m Fin.val Fin.val_injective
    (fun _ i ↦ rankIndexWithFallback _ i.val) hr (fun _ ↦ j) (fun _ ↦ hj) (fun i ↦ left i.val)
  let E := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)
  let f := Prod.map (id : SampledAnchorProfileJointObservation → SampledAnchorProfileJointObservation)
    (E : EuclideanSpace ℝ (Fin m) → (Fin m → ℝ))
  have hf : Continuous f := continuous_id.prodMap E.continuous
  let Q := observationLaw MarkedPoissonSample.law measurable_poissonSampledAnchorProfileJointObservation
  let G := zeroMeanMultivariateGaussianLaw (disjointPowerMomentCovariance (fun _ : Fin m ↦ j)).val
  have hMap : (Q.prod G).map f = Q.prod (iidAnchorDirectionPrefixLaw m (sitePowerMomentGaussianLaw j)) := by
    have hId : Q.map id = Q := ProbabilityMeasure.toMeasure_injective Measure.map_id
    change (Q.prod G).map (Prod.map id E) = _
    rw [← ProbabilityMeasure.map_prod_map Q G measurable_id E.continuous.measurable,
      hId, map_disjointPowerMomentGaussianLaw]
    rfl
  have h := ((ProbabilityMeasure.continuous_map hf).tendsto (Q.prod G)).comp hT
  rw [hMap] at h
  exact h

end NHBandPoisson
