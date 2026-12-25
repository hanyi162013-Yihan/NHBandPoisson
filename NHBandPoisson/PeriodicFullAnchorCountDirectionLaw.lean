module

public import NHBandPoisson.PeriodicOrderedAnchorDirectionLimits
public import NHBandPoisson.PeriodicSampledAnchorCountConditioning

/-! The whole sampled-anchor profile process and finitely many spectral
window counts converge jointly with the directions at selected radial ranks. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {W L k m : ℕ} {Y : Type*} [MeasurableSpace Y]

local notation "Index" => Fin (Fintype.card (Site W L))

theorem conditionedObservationLaw_univ {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {F : Ω → X} (hF : Measurable F) :
    conditionedObservationLaw μ hF univ = observationLaw μ hF := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [conditionedObservationLaw_toMeasure_of_ne_zero _ _ (show μ univ ≠ 0 by simp), cond_univ]
  rfl

theorem periodicSampledAnchorProfileCountObservation_unitary [NeZero L] [NeZero (Fintype.card (Site W L))]
    (s : ℝ) (z : ℂ) (B : Fin m → Set ℂ) (U : BlockUnitaryFamily W L) (p : FullAnchorInput W L) :
    periodicSampledAnchorProfileCountObservation s z B (unitaryFamilyAnchorInput U p) =
      periodicSampledAnchorProfileCountObservation s z B p := by
  apply Prod.ext
  · exact periodicSampledAnchorProfileJointObservation_unitary s z U p
  · funext i
    change scaledBandWindowCount s z (B i) (unitaryBlockConjugation U p.1) = scaledBandWindowCount s z (B i) p.1
    unfold scaledBandWindowCount
    rw [orderedEigenvalues_eq_of_charpoly_eq (charpoly_unitaryBlockConjugation U p.1)]

def periodicProjectedFullAnchorCountDirectionLaw [NeZero L] [NeZero (Fintype.card (Site W L))]
    (left : Fin k → Bool) (s : ℝ) (z : ℂ) (r : Fin k → Index) {B : Fin m → Set ℂ}
    (hB : ∀ i, MeasurableSet (B i)) {D : (Fin k → Fin W → ℝ) → Y} (hD : Measurable D) :
    ProbabilityMeasure (SampledAnchorProfileCountObservation m × Y) :=
  observationLaw (fullOrientedLineAnchorLaw W L)
    ((measurable_periodicSampledAnchorProfileCountObservation s z hB).prodMk
      (hD.comp (measurable_fullAnchorRankShares left s z r)))

theorem abs_periodicProjectedFullAnchorCountDirectionLaw_sub_product_le
    [NeZero L] [NeZero (Fintype.card (Site W L))]
    (hW : 0 < W) (hL : 4 ≤ L) (left : Fin k → Bool) (s : ℝ) (z : ℂ) (r : Fin k → Index)
    (hr : Injective (fun i ↦ (left i, r i))) {B : Fin m → Set ℂ}
    (hB : ∀ i, MeasurableSet (B i)) {D : (Fin k → Fin W → ℝ) → Y} (hD : Measurable D)
    {C : Set (SampledAnchorProfileCountObservation m × Y)} (hC : MeasurableSet C) :
    |(periodicProjectedFullAnchorCountDirectionLaw left s z r hB hD : Measure _).real C -
      ((observationLaw (fullOrientedLineAnchorLaw W L) (measurable_periodicSampledAnchorProfileCountObservation s z hB)).prod
        (observationLaw (sphericalFamilyCoordinateShareLaw W k) hD) : Measure _).real C| ≤
      (periodicSampledRadialFamilyMarkLaw left s z r : Measure _).real (radialFamilyLocationCollision k) := by
  let μ := fullOrientedLineAnchorLaw W L
  let ρ := sphericalFamilyCoordinateShareLaw W k
  let R := periodicSampledAnchorProfileCountObservation (W := W) (L := L) s z B
  let S := fullAnchorRankShares left s z r
  have hR := measurable_periodicSampledAnchorProfileCountObservation (W := W) (L := L) s z hB
  have hS := measurable_fullAnchorRankShares left s z r
  let T : (SampledAnchorProfileCountObservation m × (Fin k → Fin W → ℝ)) → _ := Prod.map id D
  have hT : Measurable T := measurable_id.prodMap hD
  change |(μ.map (fun p ↦ (R p, D (S p)))).real C - ((μ.map R).prod (ρ.map D)).real C| ≤ _
  have hM : μ.map (fun p ↦ (R p, D (S p))) = (μ.map (fun p ↦ (R p, S p))).map T :=
    (Measure.map_map hT (hR.prodMk hS)).symm
  have hN : (μ.map R).prod (ρ.map D) = ((μ.map R).prod ρ).map T := by
    change _ = ((μ.map R).prod ρ).map (Prod.map id D)
    rw [← Measure.map_prod_map _ _ measurable_id hD, Measure.map_id]
  rw [hM, hN, map_measureReal_apply hT hC, map_measureReal_apply hT hC,
    periodicSampledRadialFamilyMarkLaw_locationCollision_real]
  exact abs_fullAnchorRankDirections_real_law_sub_prod_le_collision hW hL left s z r hr
    hR (periodicSampledAnchorProfileCountObservation_unitary s z B) (hT hC)

set_option maxHeartbeats 1200000 in
theorem tendsto_periodicProjectedFullAnchorCountDirectionLaw
    [MetricSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    (hFull : BulkPeriodicSampledAnchorProfileCountConditionedLaw) (hWeak : BulkPeriodicSampledRadialFamilyMarkLaw)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n * L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ)
    (q : Fin k → ℕ) (hq : Injective q) (r : ∀ n, Fin k → Fin (Fintype.card (Site (W n) (L n))))
    (hr : ∀ᶠ n in atTop, ∀ i, (r n i).val = q i) (left : Fin k → Bool)
    {B : Fin m → Set ℂ} (hB : ∀ i, MeasurableSet (B i)) (hBb : ∀ i, Bornology.IsBounded (B i))
    {D : ∀ n, (Fin k → Fin (W n) → ℝ) → Y} (hD : ∀ n, Measurable (D n)) {Q : ProbabilityMeasure Y}
    (hQ : Tendsto (fun n ↦ observationLaw (sphericalFamilyCoordinateShareLaw (W n) k) (hD n)) atTop (𝓝 Q)) :
    let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
    let : ∀ n, NeZero (Fintype.card (Site (W n) (L n))) :=
      fun n ↦ ⟨by rw [card_site]; exact (Nat.mul_pos (hW n) (NeZero.pos (L n))).ne'⟩
    let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
    Tendsto (fun n ↦ periodicProjectedFullAnchorCountDirectionLaw left (s n) (z n) (r n) hB (hD n)) atTop
      (𝓝 ((observationLaw MarkedPoissonSample.law (measurable_poissonSampledAnchorProfileCountObservation hB)).prod Q)) := by
  intro _ _ s
  let P n := periodicProjectedFullAnchorCountDirectionLaw left (s n) (z n) (r n) hB (hD n)
  let H n := observationLaw (fullOrientedLineAnchorLaw (W n) (L n))
    (measurable_periodicSampledAnchorProfileCountObservation (s n) (z n) hB)
  let K n := observationLaw (sphericalFamilyCoordinateShareLaw (W n) k) (hD n)
  let Hlimit := observationLaw MarkedPoissonSample.law (measurable_poissonSampledAnchorProfileCountObservation hB)
  have hPoissonE : poissonSpectralCountVectorEvent B (univ : Set (Fin m → ℕ)) = univ := by
    ext x
    simp [poissonSpectralCountVectorEvent]
  have hFiniteE n : sampledAnchorProfileCountVectorEvent (W := W n) (L := L n) (s n) (z n) B
      (univ : Set (Fin m → ℕ)) = univ := by
    ext x
    simp [sampledAnchorProfileCountVectorEvent, scaledSpectralCountVectorEvent]
  have hPos : 0 < MarkedPoissonSample.law.real (poissonSpectralCountVectorEvent B univ) := by
    simp [hPoissonE, measureReal_def]
  have hFullT : Tendsto (fun n ↦ conditionedObservationLaw (fullOrientedLineAnchorLaw (W n) (L n))
      (measurable_periodicSampledAnchorProfileCountObservation (s n) (z n) hB)
      (sampledAnchorProfileCountVectorEvent (s n) (z n) B univ)) atTop
      (𝓝 (conditionedObservationLaw MarkedPoissonSample.law (measurable_poissonSampledAnchorProfileCountObservation hB)
        (poissonSpectralCountVectorEvent B univ))) :=
    (hFull δ hδ hδ' W L hW hL hN hScale z hz m B hB hBb univ hPos).2
  have hH : Tendsto H atTop (𝓝 Hlimit) := by
    simpa only [hPoissonE, hFiniteE, conditionedObservationLaw_univ] using hFullT
  have hProd : Tendsto (fun n ↦ (H n).prod (K n)) atTop (𝓝 (Hlimit.prod Q)) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hH.prodMk_nhds hQ)
  have hCollision := tendsto_zero_radialFamilyLocationCollision_of_weak hq
    (hWeak δ hδ hδ' W L hW hL hN hScale z hz k q r hr left)
  apply tendsto_probabilityMeasure_of_tendsto_of_eventVariation P _ _ hProd
  intro ε hε
  filter_upwards [hr, hCollision.eventually (gt_mem_nhds hε)] with n hn hSmall
  have hInj : Injective (fun i ↦ (left i, r n i)) := by
    intro i j hij
    exact hq ((hn i).symm.trans ((congrArg (fun p ↦ p.2.val) hij).trans (hn j)))
  intro C hC
  exact (abs_periodicProjectedFullAnchorCountDirectionLaw_sub_product_le (hW n) (hL n)
    left (s n) (z n) (r n) hInj hB (hD n) hC).trans_lt hSmall

end NHBandPoisson
