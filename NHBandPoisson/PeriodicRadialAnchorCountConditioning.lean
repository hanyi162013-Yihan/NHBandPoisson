module

public import NHBandPoisson.PeriodicAnchorSubfamilyLaw
public import NHBandPoisson.PeriodicRadialAnchorDirectionVariation
public import NHBandPoisson.PeriodicSampledAnchorBorelCoupling
public import NHBandPoisson.ObservationCouplingConditionedLabels

/-! The spectral positions and sampled anchors of a finite family of ranks
converge jointly after conditioning on bounded Borel window counts. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {W L k m : ℕ}

local notation "Index" => Fin (Fintype.card (Site W L))

abbrev RadialAnchorCountGeometry (k m : ℕ) := RadialFamilyMarks k × (Fin m → ℕ)

def familyAnchorWindowCounts (s : ℝ) (z : ℂ) (B : Fin m → Set ℂ)
    (p : FamilyAnchorInput (Fin k) W L) : Fin m → ℕ :=
  fun i ↦ scaledBandWindowCount s z (B i) p.1

theorem measurable_familyAnchorWindowCounts (s : ℝ) (z : ℂ) {B : Fin m → Set ℂ}
    (hB : ∀ i, MeasurableSet (B i)) :
    Measurable (familyAnchorWindowCounts (W := W) (L := L) (k := k) s z B) :=
  Measurable.of_eval fun i ↦ (measurable_scaledBandWindowCount s z (hB i)).comp measurable_fst

theorem familyAnchorWindowCounts_unitary (s : ℝ) (z : ℂ) (B : Fin m → Set ℂ)
    (U : BlockUnitaryFamily W L) (p : FamilyAnchorInput (Fin k) W L) :
    familyAnchorWindowCounts s z B (unitaryFamilyAnchorInput U p) =
      familyAnchorWindowCounts s z B p := by
  funext i
  change scaledBandWindowCount s z (B i) (unitaryBlockConjugation U p.1) =
    scaledBandWindowCount s z (B i) p.1
  rw [scaledBandWindowCount, scaledBandWindowCount,
    orderedEigenvalues_eq_of_charpoly_eq (charpoly_unitaryBlockConjugation U p.1)]

def poissonAnchorWindowCounts (B : Fin m → Set ℂ) (x : MarkedPoissonSample.State) : Fin m → ℕ :=
  fun i ↦ MarkedPoissonSample.spectralWindowCount (B i) x

theorem measurable_poissonAnchorWindowCounts {B : Fin m → Set ℂ} (hB : ∀ i, MeasurableSet (B i)) :
    Measurable (poissonAnchorWindowCounts B) :=
  Measurable.of_eval fun i ↦ MarkedPoissonSample.measurable_spectralWindowCount (hB i)

def periodicRadialAnchorCountGeometry (left : Fin k → Bool) (s : ℝ) (z : ℂ) (r : Fin k → Index)
    (B : Fin m → Set ℂ) (p : FamilyAnchorInput (Fin k) W L) : RadialAnchorCountGeometry k m :=
  (periodicSampledRadialFamilyMarks left s z r p, familyAnchorWindowCounts s z B p)

theorem measurable_periodicRadialAnchorCountGeometry (left : Fin k → Bool) (s : ℝ) (z : ℂ) (r : Fin k → Index)
    {B : Fin m → Set ℂ} (hB : ∀ i, MeasurableSet (B i)) :
    Measurable (periodicRadialAnchorCountGeometry left s z r B) :=
  (measurable_periodicSampledRadialFamilyMarks left s z r).prodMk (measurable_familyAnchorWindowCounts s z hB)

theorem periodicRadialAnchorCountGeometry_unitary (left : Fin k → Bool) (s : ℝ) (z : ℂ) (r : Fin k → Index)
    (B : Fin m → Set ℂ) (U : BlockUnitaryFamily W L) (p : FamilyAnchorInput (Fin k) W L) :
    periodicRadialAnchorCountGeometry left s z r B (unitaryFamilyAnchorInput U p) =
      periodicRadialAnchorCountGeometry left s z r B p :=
  Prod.ext (periodicSampledRadialFamilyMarks_unitary left s z r U p) (familyAnchorWindowCounts_unitary s z B U p)

def poissonRadialAnchorCountGeometry (q : Fin k → ℕ) (B : Fin m → Set ℂ)
    (x : MarkedPoissonSample.State) : RadialAnchorCountGeometry k m :=
  (poissonRadialFamilyMarks q x, poissonAnchorWindowCounts B x)

theorem measurable_poissonRadialAnchorCountGeometry (q : Fin k → ℕ) {B : Fin m → Set ℂ}
    (hB : ∀ i, MeasurableSet (B i)) : Measurable (poissonRadialAnchorCountGeometry q B) :=
  (measurable_poissonRadialFamilyMarks q).prodMk (measurable_poissonAnchorWindowCounts hB)

def periodicCountConditionedRadialAnchorGeometryLaw [NeZero L] (left : Fin k → Bool) (s : ℝ)
    (z : ℂ) (r : Fin k → Index) {B : Fin m → Set ℂ} (hB : ∀ i, MeasurableSet (B i))
    (C : Set (Fin m → ℕ)) : ProbabilityMeasure (RadialAnchorCountGeometry k m) :=
  let select i := periodicRadialRankLineIndex (left i) s z (r i)
  let : IsProbabilityMeasure (familyLineAnchorLaw left select) :=
    isProbabilityMeasure_familyLineAnchorLaw left (fun i ↦ measurable_periodicRadialRankLineIndex (left i) s z (r i))
  conditionedObservationLaw (familyLineAnchorLaw left select)
    (measurable_periodicRadialAnchorCountGeometry left s z r hB) (familyAnchorWindowCounts s z B ⁻¹' C)

def poissonCountConditionedRadialAnchorGeometryLaw (q : Fin k → ℕ) {B : Fin m → Set ℂ}
    (hB : ∀ i, MeasurableSet (B i)) (C : Set (Fin m → ℕ)) : ProbabilityMeasure (RadialAnchorCountGeometry k m) :=
  conditionedObservationLaw MarkedPoissonSample.law (measurable_poissonRadialAnchorCountGeometry q hB)
    (poissonAnchorWindowCounts B ⁻¹' C)

def BulkPeriodicCountConditionedRadialAnchorGeometryLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ,
    ∀ hW : (∀ n, 1 ≤ W n), ∀ hL : (∀ n, 4 ≤ L n), Tendsto (fun n ↦ W n * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0) →
    ∀ (z : ℕ → ℂ), (∀ n, z n ∈ bulk δ) → ∀ (k : ℕ) (q : Fin k → ℕ), Injective q →
      ∀ (r : ∀ n, Fin k → Fin (Fintype.card (Site (W n) (L n)))),
        (∀ᶠ n in atTop, ∀ i, (r n i).val = q i) → ∀ (left : Fin k → Bool)
        (m : ℕ) (B : Fin m → Set ℂ) (hB : ∀ i, MeasurableSet (B i)),
          (∀ i, Bornology.IsBounded (B i)) → ∀ C : Set (Fin m → ℕ),
          0 < MarkedPoissonSample.law.real (poissonAnchorWindowCounts B ⁻¹' C) →
            let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
            let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
            Tendsto (fun n ↦ (familyLineAnchorLaw left
              (fun i ↦ periodicRadialRankLineIndex (left i) (s n) (z n) (r n i))).real
              (familyAnchorWindowCounts (s n) (z n) B ⁻¹' C)) atTop
              (𝓝 (MarkedPoissonSample.law.real (poissonAnchorWindowCounts B ⁻¹' C))) ∧
            Tendsto (fun n ↦ periodicCountConditionedRadialAnchorGeometryLaw left (s n) (z n) (r n) hB C)
              atTop (𝓝 (poissonCountConditionedRadialAnchorGeometryLaw q hB C))

set_option maxHeartbeats 1000000 in
theorem bulkPeriodicCountConditionedRadialAnchorGeometryLaw_of_borelCoupling
    (hCoupling : BulkPeriodicSampledAnchorProfileBorelCoupling) :
    BulkPeriodicCountConditionedRadialAnchorGeometryLaw := by
  intro δ hδ hδ' W L hW hL hN hScale z hz k q hq r hr left m B hB hBb C hPos
  let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
  let : ∀ n, NeZero (Fintype.card (Site (W n) (L n))) :=
    fun n ↦ ⟨by rw [card_site]; exact (Nat.mul_pos (hW n) (NeZero.pos (L n))).ne'⟩
  let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
  let B' (i : ℕ) := if h : i < m then B ⟨i, h⟩ else ∅
  have hB' (i : ℕ) : MeasurableSet (B' i) := by
    dsimp [B']
    split
    · exact hB _
    · exact MeasurableSet.empty
  have hBb' (i : ℕ) : Bornology.IsBounded (B' i) := by
    dsimp [B']
    split
    · exact hBb _
    · exact Bornology.isBounded_empty
  obtain ⟨P, hPoisson, hFull, hAS⟩ := hCoupling δ hδ hδ' W L hW hL hN hScale z hz B' hB' hBb'
  let τ (p : FullAnchorCouplingSpace W L) := p.1.1
  let π n (p : FullAnchorCouplingSpace W L) := p.2 n
  let μ n := fullOrientedLineAnchorLaw (W n) (L n)
  let ν := MarkedPoissonSample.law
  have hτ : MeasurePreserving τ P ν := ⟨measurable_fst.comp measurable_fst, hPoisson⟩
  have hπ n : MeasurePreserving (π n) P (μ n) := ⟨(measurable_pi_apply n).comp measurable_snd, hFull n⟩
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hτ.measurable.aemeasurable).mp
      (hτ.map_eq.symm ▸ inferInstanceAs (IsProbabilityMeasure ν))
  let J n := readFullRankAnchorSubfamily left (s n) (z n) (r n)
  have hJ n : Measurable (J n) := measurable_readFullRankAnchorSubfamily left (s n) (z n) (r n)
  let F n := periodicSampledRadialFamilyMarks left (s n) (z n) (r n)
  let U n := familyAnchorWindowCounts (k := k) (W := W n) (L := L n) (s n) (z n) B
  let G := poissonRadialFamilyMarks q
  let V := poissonAnchorWindowCounts B
  have hF n : Measurable (F n) := measurable_periodicSampledRadialFamilyMarks left (s n) (z n) (r n)
  have hU n : Measurable (U n) := measurable_familyAnchorWindowCounts (s n) (z n) hB
  have hG : Measurable G := measurable_poissonRadialFamilyMarks q
  have hV : Measurable V := measurable_poissonAnchorWindowCounts hB
  have hE : ∀ᵐ p ∂P, ∀ᶠ n in atTop, U n (J n (π n p)) = V (τ p) := by
    filter_upwards [hAS] with p hp
    apply (eventually_all.mpr (fun i : Fin m ↦ ?_)).mono
    · intro n hn
      exact funext hn
    · change ∀ᶠ n in atTop, scaledBandWindowCount (s n) (z n) (B i) (p.2 n).1 =
        MarkedPoissonSample.spectralWindowCount (B i) p.1.1
      simpa only [B', dite_eq_left i.isLt, Fin.eta] using hp.2 i.val
  let read (a : OrderedSampledAnchorProfiles) : RadialFamilyMarks k := fun i ↦ (a (q i) (left i)).1
  have hRead : Continuous read := continuous_pi fun i ↦
    continuous_fst.comp ((continuous_apply (left i)).comp (continuous_apply (q i)))
  have hT : ∀ᵐ p ∂P, Tendsto (fun n ↦ F n (J n (π n p))) atTop (𝓝 (G (τ p))) := by
    filter_upwards [hAS] with p hp
    have hL := (hRead.tendsto _).comp hp.1.fst_nhds
    apply hL.congr'
    filter_upwards [hr] with n hn
    funext i
    have hi : rankIndexWithFallback _ (q i) = r n i :=
      Fin.ext ((rankIndexWithFallback_val_eq ((hn i) ▸ (r n i).isLt)).trans (hn i).symm)
    change (fullSampledRankObservation (left i) (s n) (z n)
      (rankIndexWithFallback _ (q i)) (π n p)).1 = F n (J n (π n p)) i
    rw [hi]
    rfl
  have hAS' := hT.and hE
  let Pn n := familyLineAnchorLaw left (fun i ↦ periodicRadialRankLineIndex (left i) (s n) (z n) (r n i))
  have : ∀ n, IsProbabilityMeasure (Pn n) := fun n ↦
    isProbabilityMeasure_familyLineAnchorLaw left
      (fun i ↦ measurable_periodicRadialRankLineIndex (left i) (s n) (z n) (r n i))
  have hJn : ∀ᶠ n in atTop, MeasurePreserving (J n) (μ n) (Pn n) := by
    filter_upwards [hr] with n hn
    refine ⟨hJ n, map_fullOrientedLineAnchorLaw_readFullRankAnchorSubfamily _ _ _ _ ?_⟩
    intro i j hij
    apply hq
    exact (hn i).symm.trans ((congrArg (fun p ↦ p.2.val) hij).trans (hn j))
  have hC : MeasurableSet C := C.to_countable.measurableSet
  have hMass := (tendstoUniformly_labelLaw_of_ae_eventually_eq P μ ν hπ hτ
    (fun n ↦ (hU n).comp (hJ n)) hV hE).tendsto_at C
  have hCond := (tendsto_conditionedObservation_with_discreteLabel_of_coupling P μ ν hπ hτ
    (fun n ↦ (hF n).comp (hJ n)) hG (fun n ↦ (hU n).comp (hJ n)) hV hAS' C hPos).2
  refine ⟨?_, ?_⟩
  · rw [map_measureReal_apply hV hC] at hMass
    apply hMass.congr'
    filter_upwards [hJn] with n hn
    change ((μ n).map (U n ∘ J n)).real C = (Pn n).real (U n ⁻¹' C)
    rw [← Measure.map_map (hU n) (hJ n), hn.map_eq, map_measureReal_apply (hU n) hC]
  · apply hCond.congr'
    filter_upwards [hJn] with n hn
    exact conditionedObservationLaw_comp_of_measurePreserving hn
      ((hF n).prodMk (hU n)) (hU n hC)

end NHBandPoisson
