module

public import NHBandPoisson.PeriodicSampledAnchorVagueObservation
public import NHBandPoisson.UniformRingBlockGrid
public import NHBandPoisson.PoissonWindowRareEventMass

/-! Each sampled rank keeps an exact uniform finite-grid location
independent of its unfolded eigenvalue. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Function
open scoped Classical ENNReal Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {W L : ℕ} [NeZero L]

local notation "Index" => Fin (Fintype.card (Site W L))

def unfoldedPeriodicRank (left : Bool) (s : ℝ) (z : ℂ) (r : Index) (A : BandMatrix W L) : ℂ :=
  (periodicNearestMarkedPoint false left s z A r.val).1

theorem measurable_unfoldedPeriodicRank (left : Bool) (s : ℝ) (z : ℂ) (r : Index) :
    Measurable (unfoldedPeriodicRank left s z r) :=
  measurable_fst.comp (measurable_periodicNearestMarkedPoint false left s z r.val)

theorem unfoldedPeriodicRank_rotateRingBlocks (left : Bool) (s : ℝ) (z : ℂ) (r : Index)
    (a : Fin L) (A : BandMatrix W L) :
    unfoldedPeriodicRank left s z r (rotateRingBlocks a A) = unfoldedPeriodicRank left s z r A := by
  simp only [unfoldedPeriodicRank, periodicNearestMarkedPoint_eq_radialRankLineIndex,
    periodicRadialRankLineIndex_rotateRingBlocks, periodicLocationPoints_fst_rotateRingBlocks]

theorem map_fullOrientedLineAnchorLaw_rankPoint (left : Bool) (s : ℝ) (z : ℂ) (r : Index) :
    (fullOrientedLineAnchorLaw W L).map (fun p ↦ (fullSampledRankObservation left s z r p).1) =
      ((matrixLaw W L).map (unfoldedPeriodicRank left s z r)).prod
        (uniformRingBlockCoordinateLaw L : Measure ℝ) := by
  have : Nonempty (Fin L) := ⟨0⟩
  let f := unfoldedPeriodicRank left s z r
  let F (p : BandMatrix W L × Fin L) := (f p.1, p.2)
  let G : ℂ × Fin L → ℂ × ℝ := Prod.map id blockCoordinate
  have hF : Measurable F := ((measurable_unfoldedPeriodicRank left s z r).comp measurable_fst).prodMk measurable_snd
  have hBlock : Measurable (blockCoordinate (L := L)) := Measurable.of_discrete
  have hG : Measurable G := measurable_id.prodMap hBlock
  change (fullOrientedLineAnchorLaw W L).map ((G ∘ F) ∘ readFullRankAnchor left s z r) = _
  rw [← Measure.map_map (hG.comp hF) (measurable_readFullRankAnchor left s z r),
    map_fullOrientedLineAnchorLaw_readFullRankAnchor, ← Measure.map_map hG hF]
  have h := map_selectedLineAnchorLaw_eq_product left (measurable_periodicRadialRankLineIndex left s z r)
    (periodicRadialRankLineIndex_rotateRingBlocks left s z r) f (measurable_unfoldedPeriodicRank left s z r)
    (unfoldedPeriodicRank_rotateRingBlocks left s z r)
  change ((periodicRadialRankAnchorLaw left s z r).map F).map G = _
  rw [show (periodicRadialRankAnchorLaw left s z r).map F = ((matrixLaw W L).map f).prod
      (uniformOn (univ : Set (Fin L))) from h, ← Measure.map_prod_map _ _ measurable_id hBlock, Measure.map_id]
  rfl

omit [NeZero L] in
theorem blockCoordinate_mem_rationalRange (b : Fin L) : blockCoordinate b ∈ range ((↑) : ℚ → ℝ) := by
  refine ⟨(b.val : ℚ) / L, ?_⟩
  push_cast
  rfl

theorem uniformBlockLocationLaw_rationalRange :
    uniformBlockLocationLaw (range ((↑) : ℚ → ℝ)) = 0 := by
  rw [uniformBlockLocationLaw, Measure.restrict_apply ((countable_range _).measurableSet)]
  exact measure_mono_null inter_subset_left ((countable_range _).measure_zero _)

theorem fullOrientedLineAnchorLaw_rankAnchor_rational (left : Bool) (s : ℝ) (z : ℂ) (r : Index) :
    (fullOrientedLineAnchorLaw W L) {p | (fullSampledRankObservation left s z r p).1.2 ∈ range ((↑) : ℚ → ℝ)} = 1 := by
  rw [show {p : FullAnchorInput W L | (fullSampledRankObservation left s z r p).1.2 ∈ range ((↑) : ℚ → ℝ)} =
    univ by
      ext p
      exact iff_of_true (blockCoordinate_mem_rationalRange (readFullRankAnchor left s z r p).2) (mem_univ p),
    measure_univ]

def sampledAnchorRectangleCount (s : ℝ) (z : ℂ) (B : Set ℂ) (T : Set ℝ)
    (p : FullAnchorInput W L) : ℝ :=
  ∑ j : Index, (B ×ˢ T).indicator (1 : ℂ × ℝ → ℝ) (fullSampledRankObservation false s z j p).1

theorem integral_sampledAnchorRectangleCount (s : ℝ) (z : ℂ)
    {B : Set ℂ} (hB : MeasurableSet B) {T : Set ℝ} (hT : MeasurableSet T) :
    (∫ p, sampledAnchorRectangleCount s z B T p ∂fullOrientedLineAnchorLaw W L) =
      (∫ A, (scaledBandWindowCount s z B A : ℝ) ∂matrixLaw W L) *
        (uniformRingBlockCoordinateLaw L : Measure ℝ).real T := by
  let x (j : Index) (p : FullAnchorInput W L) := (fullSampledRankObservation false s z j p).1
  let w (j : Index) := unfoldedPeriodicRank false s z j
  have hx (j : Index) : Measurable (x j) := measurable_fst.comp (measurable_fullSampledRankObservation false s z j)
  have hw (j : Index) : Measurable (w j) := measurable_unfoldedPeriodicRank false s z j
  have hIX (j : Index) : Integrable (fun p ↦ (B ×ˢ T).indicator (1 : ℂ × ℝ → ℝ) (x j p))
      (fullOrientedLineAnchorLaw W L) := by
    have h := (integrable_const (μ := fullOrientedLineAnchorLaw W L) (1 : ℝ)).indicator (hx j (hB.prod hT))
    exact h.congr (Filter.Eventually.of_forall fun p ↦ by
      simp only [indicator, mem_preimage, Pi.one_apply])
  have hIW (j : Index) : Integrable (fun A ↦ B.indicator (1 : ℂ → ℝ) (w j A)) (matrixLaw W L) := by
    have h := (integrable_const (μ := matrixLaw W L) (1 : ℝ)).indicator (hw j hB)
    exact h.congr (Filter.Eventually.of_forall fun A ↦ by
      simp only [indicator, mem_preimage, Pi.one_apply])
  have hSum (A : BandMatrix W L) :
      (scaledBandWindowCount s z B A : ℝ) = ∑ j : Index, B.indicator (1 : ℂ → ℝ) (w j A) := by
    rw [scaledBandWindowCount_cast_eq_sum]
    let e := Equiv.ofBijective _ (bijective_periodicRadialRankLineIndex false s z A)
    rw [← e.sum_comp (fun j ↦ B.indicator (1 : ℂ → ℝ) ((s : ℂ) * (orderedEigenvalues A j - z)))]
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (B.indicator (1 : ℂ → ℝ))
      (congrArg Prod.fst (periodicNearestMarkedPoint_eq_radialRankLineIndex false s z j A)).symm
  unfold sampledAnchorRectangleCount
  simp_rw [hSum]
  rw [integral_finsetSum Finset.univ (fun j _ ↦ hIX j), integral_finsetSum Finset.univ (fun j _ ↦ hIW j), Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  change (∫ p, (B ×ˢ T).indicator (1 : ℂ × ℝ → ℝ) (x j p) ∂fullOrientedLineAnchorLaw W L) =
    (∫ A, B.indicator (1 : ℂ → ℝ) (w j A) ∂matrixLaw W L) * _
  have hMX : Measurable ((B ×ˢ T).indicator (1 : ℂ × ℝ → ℝ)) :=
    measurable_const.indicator (hB.prod hT)
  have hMW : Measurable (B.indicator (1 : ℂ → ℝ)) := measurable_const.indicator hB
  rw [← integral_map (hx j).aemeasurable hMX.aestronglyMeasurable,
    ← integral_map (hw j).aemeasurable hMW.aestronglyMeasurable]
  change (∫ y, (B ×ˢ T).indicator (1 : ℂ × ℝ → ℝ) y
    ∂((fullOrientedLineAnchorLaw W L).map (fun p ↦ (fullSampledRankObservation false s z j p).1))) = _
  rw [map_fullOrientedLineAnchorLaw_rankPoint, integral_indicator_one (hB.prod hT),
    integral_indicator_one hB, measureReal_prod_prod]

end NHBandPoisson
