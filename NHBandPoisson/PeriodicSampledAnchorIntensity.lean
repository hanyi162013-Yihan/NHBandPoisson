module

public import NHBandPoisson.PeriodicSampledAnchorRankProduct
public import NHBandPoisson.PeriodicSampledAnchorRectangleCounts
public import NHBandPoisson.PhysicalBarycenterLaplaceObservables

/-! The finite sampled-anchor mean measure is exactly the product
of the mean unfolded spectrum and the uniform normalized ring grid. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Function
open scoped Classical ENNReal Matrix ComplexConjugate

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {W L : ℕ} [NeZero L]

local notation "Index" => Fin (Fintype.card (Site W L))

def periodicSampledAnchorIntensity (b : Bool) (s : ℝ) (z : ℂ) : Measure (ℂ × ℝ) :=
  Measure.sum fun j : Index ↦
    (fullOrientedLineAnchorLaw W L).map (fun p ↦ (fullSampledRankObservation b s z j p).1)

def periodicRankSpectralIntensity (b : Bool) (s : ℝ) (z : ℂ) : Measure ℂ :=
  Measure.sum fun j : Index ↦ (matrixLaw W L).map (unfoldedPeriodicRank b s z j)

instance isFiniteMeasure_periodicRankSpectralIntensity (b : Bool) (s : ℝ) (z : ℂ) :
    IsFiniteMeasure (periodicRankSpectralIntensity (W := W) (L := L) b s z) := by
  unfold periodicRankSpectralIntensity
  rw [Measure.sum_fintype]
  infer_instance

theorem periodicSampledAnchorIntensity_eq_prod (b : Bool) (s : ℝ) (z : ℂ) :
    periodicSampledAnchorIntensity (W := W) (L := L) b s z =
      (periodicRankSpectralIntensity (W := W) (L := L) b s z).prod (uniformRingBlockCoordinateLaw L : Measure ℝ) := by
  rw [periodicRankSpectralIntensity, Measure.prod_sum_left]
  unfold periodicSampledAnchorIntensity
  congr 1
  funext j
  exact map_fullOrientedLineAnchorLaw_rankPoint b s z j

theorem real_periodicRankSpectralIntensity_eq_mean (b : Bool) (s : ℝ) (z : ℂ)
    {B : Set ℂ} (hB : MeasurableSet B) :
    (periodicRankSpectralIntensity (W := W) (L := L) b s z).real B =
      ∫ A, (scaledBandWindowCount s z B A : ℝ) ∂matrixLaw W L := by
  let μ := matrixLaw W L
  let f (j : Index) := unfoldedPeriodicRank b s z j
  let g (j : Index) (A : BandMatrix W L) := (f j ⁻¹' B).indicator (1 : BandMatrix W L → ℝ) A
  have hf (j : Index) : Measurable (f j) := measurable_unfoldedPeriodicRank b s z j
  have hg (j : Index) : Integrable (g j) μ := (integrable_const (1 : ℝ)).indicator (hf j hB)
  have hCount (A : BandMatrix W L) :
      (scaledBandWindowCount s z B A : ℝ) = ∑ j : Index, g j A := by
    let w (j : Index) := (periodicLocationPoints false b s z A j).1
    have hSpec : (scaledBandWindowCount s z B A : ℝ) = ∑ j : Index, B.indicator (1 : ℂ → ℝ) (w j) := by
      cases b
      · exact scaledBandWindowCount_cast_eq_sum s z B A
      · change (scaledBandWindowCount s z B A : ℝ) =
          ∑ j : Index, B.indicator (1 : ℂ → ℝ) ((s : ℂ) * (conj (orderedEigenvalues Aᴴ j) - z))
        simpa only [indicator, Pi.one_apply] using (sum_unfoldedAdjoint_windowIndicator_eq A s z B).symm
    rw [hSpec]
    let e := Equiv.ofBijective _ (bijective_periodicRadialRankLineIndex b s z A)
    rw [← e.sum_comp (fun j ↦ B.indicator (1 : ℂ → ℝ) (w j))]
    apply Finset.sum_congr rfl
    intro j _
    have he : w (e j) = f j A :=
      (congrArg Prod.fst (periodicNearestMarkedPoint_eq_radialRankLineIndex b s z j A)).symm
    rw [he]
    rfl
  change (Measure.sum (fun j : Index ↦ μ.map (f j))).real B = _
  simp_rw [hCount]
  rw [integral_finsetSum Finset.univ (fun j _ ↦ hg j)]
  have hG (j : Index) : (∫ p, g j p ∂μ) = μ.real (f j ⁻¹' B) :=
    integral_indicator_one (hf j hB)
  simp_rw [hG]
  rw [measureReal_def, Measure.sum_fintype, Measure.finsetSum_apply]
  rw [ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
  have hMap (j : Index) : μ.map (f j) B = μ (f j ⁻¹' B) := Measure.map_apply (hf j) hB
  simp_rw [hMap]
  rfl

def periodicSampledAnchorPairCount (b : Bool) (s : ℝ) (z : ℂ) (D : Set (ℂ × ℝ))
    (p : FullAnchorInput W L) : ℕ :=
  markedVagueCount ({b} ×ˢ D) (sampledAnchorSpectralProjection (periodicSampledAnchorProfileObservation s z p))

theorem periodicSampledAnchorPairCount_cast_eq_sum (b : Bool) (s : ℝ) (z : ℂ)
    {D : Set (ℂ × ℝ)} (hD : MeasurableSet D) (p : FullAnchorInput W L) :
    (periodicSampledAnchorPairCount b s z D p : ℝ) =
      ∑ j : Index, D.indicator (1 : ℂ × ℝ → ℝ) (fullSampledRankObservation b s z j p).1 := by
  have hE : MeasurableSet ({b} ×ˢ D) := (measurableSet_singleton _).prod hD
  rw [periodicSampledAnchorPairCount, sampledAnchorSpectralProjection_eq_wholeOriented,
    markedVagueCount_wholeOrientedObservation _ hE]
  unfold FiniteBorelObservation.atomCount
  rw [Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type, Finset.sum_eq_single b]
  · apply Finset.sum_congr rfl
    intro j _
    by_cases hj : (fullSampledRankObservation b s z j p).1 ∈ D <;> simp [sampledAnchorAtoms, hj]
  · intro c _ hc
    exact Finset.sum_eq_zero fun j _ ↦ by simp [sampledAnchorAtoms, hc]
  · simp

theorem real_periodicSampledAnchorIntensity_eq_integral (b : Bool) (s : ℝ) (z : ℂ)
    {D : Set (ℂ × ℝ)} (hD : MeasurableSet D) :
    (periodicSampledAnchorIntensity (W := W) (L := L) b s z).real D =
      ∫ p, (periodicSampledAnchorPairCount b s z D p : ℝ) ∂fullOrientedLineAnchorLaw W L := by
  let μ := fullOrientedLineAnchorLaw W L
  let f (j : Index) (p : FullAnchorInput W L) := (fullSampledRankObservation b s z j p).1
  let g (j : Index) (p : FullAnchorInput W L) := (f j ⁻¹' D).indicator (1 : FullAnchorInput W L → ℝ) p
  have hf (j : Index) : Measurable (f j) := measurable_fst.comp (measurable_fullSampledRankObservation b s z j)
  have hg (j : Index) : Integrable (g j) μ := (integrable_const (1 : ℝ)).indicator (hf j hD)
  change (Measure.sum (fun j : Index ↦ μ.map (f j))).real D = _
  simp_rw [periodicSampledAnchorPairCount_cast_eq_sum b s z hD]
  change _ = ∫ p, ∑ j : Index, g j p ∂μ
  rw [integral_finsetSum Finset.univ (fun j _ ↦ hg j)]
  have hG (j : Index) : (∫ p, g j p ∂μ) = μ.real (f j ⁻¹' D) :=
    integral_indicator_one (hf j hD)
  simp_rw [hG]
  rw [measureReal_def, Measure.sum_fintype, Measure.finsetSum_apply]
  rw [ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
  have hMap (j : Index) : μ.map (f j) D = μ (f j ⁻¹' D) := Measure.map_apply (hf j) hD
  simp_rw [hMap]
  rfl

end NHBandPoisson
