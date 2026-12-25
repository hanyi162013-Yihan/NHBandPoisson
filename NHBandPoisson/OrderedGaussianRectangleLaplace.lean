module

public import NHBandPoisson.OrderedGaussianMarkKernel
public import NHBandPoisson.OrderedMarkedRectangleCountLimit

/-! The transform of counts in marked rectangles factors over the
radial ranks conditional on the geometry and covariance array. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Metric Set
open scoped Classical ENNReal Matrix.Norms.L2Operator Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

open LocallyFiniteBorelObservation

variable {I X : Type*} [Fintype I] [DecidableEq I]
variable [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] {m : ℕ}

def markedRectangleCountTransform (θ : Fin m → ℝ) (c : Fin m → ℕ) : ℝ :=
  Real.exp (-∑ i, θ i * c i)

theorem continuous_markedRectangleCountTransform (θ : Fin m → ℝ) :
    Continuous (markedRectangleCountTransform θ) := continuous_of_discreteTopology

theorem markedRectangleCountTransform_le_one {θ : Fin m → ℝ} (hθ : ∀ i, 0 ≤ θ i) (c : Fin m → ℕ) :
    markedRectangleCountTransform θ c ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hθ i) (Nat.cast_nonneg _)))

def markedRectangleRankEnergy (B : ℕ → Set ℂ) (b : Fin m → ℕ) (U : Fin m → Set (EuclideanSpace ℝ I))
    (θ : Fin m → ℝ) (x : AnchorDirectionPoint (EuclideanSpace ℝ I)) : ℝ :=
  ∑ i : Fin m, if x ∈ anchorMarkedRectangle (B (b i)) (U i) then θ i else 0

theorem measurable_markedRectangleRankEnergy {B : ℕ → Set ℂ} (hB : ∀ i, MeasurableSet (B i))
    (b : Fin m → ℕ) {U : Fin m → Set (EuclideanSpace ℝ I)} (hU : ∀ i, MeasurableSet (U i)) (θ : Fin m → ℝ) :
    Measurable (markedRectangleRankEnergy B b U θ) := by
  apply Finset.measurable_sum
  intro i _
  exact measurable_const.ite (measurableSet_anchorMarkedRectangle (hB (b i)) (hU i)) measurable_const

theorem anchorMarkedRectangleCount_orderedProfile_eq_sum {Y : Type*} [TopologicalSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [T1Space Y]
    (left : Bool) (a : OrderedSampledAnchorProfiles × (ℕ → Y))
    (hEscape : escapesSpectralBalls anchorDirectionSpectrum (orderedProfileMarkPoints left a))
    {B : Set ℂ} (hB : MeasurableSet B) {U : Set Y} (hU : MeasurableSet U)
    (N : ℕ) (hOutside : ∀ q ≥ N, orderedProfileSpectrum left a.1 q ∉ B) :
    anchorMarkedRectangleCount B U (orderedProfileMarkPointProcess left a) =
      ∑ q ∈ Finset.range N, if orderedProfileMarkPoints left a q ∈ anchorMarkedRectangle B U then 1 else 0 := by
  let D := anchorMarkedRectangle B U
  let p := orderedProfileMarkPoints left a
  have hD : MeasurableSet D := measurableSet_anchorMarkedRectangle hB hU
  have hMeasure := measure_orderedAtomObservation_eq_prefix continuous_anchorDirectionSpectrum hEscape hD N
    (fun q hq h ↦ hOutside q hq h.1)
  change ⌊((orderedAtomObservation continuous_anchorDirectionSpectrum p).measure D).toReal⌋₊ = _
  rw [hMeasure]
  have h (q : ℕ) : Measure.dirac (p q) D = ((if p q ∈ D then 1 else 0 : ℕ) : ℝ≥0∞) := by
    by_cases hn : p q ∈ D
    · rw [Measure.dirac_apply_of_mem hn, if_pos hn, Nat.cast_one]
    · rw [Measure.dirac_apply' _ hD, indicator_of_notMem hn, ite_eq_right hn, Nat.cast_zero]
  change ⌊(∑ q ∈ Finset.range N, Measure.dirac (p q) D).toReal⌋₊ =
    ∑ q ∈ Finset.range N, if p q ∈ D then 1 else 0
  simp only [h, ← Nat.cast_sum, ENNReal.toReal_natCast, Nat.floor_natCast]

set_option maxHeartbeats 3000000 in
theorem integral_markedRectangleCountTransform_eq_rank_product
    (Q : ProbabilityMeasure (X × (ℕ → GaussianCovarianceCone I))) (left : Bool)
    {g : X → OrderedSampledAnchorProfiles} (hg : Measurable g)
    (hEscape : ∀ᵐ a ∂(Q : Measure (X × (ℕ → GaussianCovarianceCone I))),
      escapesSpectralBalls id (orderedProfileSpectrum left (g a.1)))
    {B : ℕ → Set ℂ} (hB : ∀ i, MeasurableSet (B i)) (hBb : ∀ i, Bornology.IsBounded (B i))
    (b : Fin m → ℕ) {U : Fin m → Set (EuclideanSpace ℝ I)} (hU : ∀ i, MeasurableSet (U i))
    (θ : Fin m → ℝ) (hθ : ∀ i, 0 ≤ θ i) :
    (∫ y, markedRectangleCountTransform θ
      (markedRectangleCountVector B b U (orderedProfileMarkPointProcess left (g y.1, y.2)))
      ∂(orderedRankGaussianMarkedLaw Q : Measure (X × (ℕ → EuclideanSpace ℝ I)))) =
      ∫ a, (∏' q : ℕ, ∫ u, Real.exp (-markedRectangleRankEnergy B b U θ ((g a.1) q left, u))
        ∂multivariateGaussian (0 : EuclideanSpace ℝ I) (a.2 q).val)
        ∂(Q : Measure (X × (ℕ → GaussianCovarianceCone I))) := by
  let V := EuclideanSpace ℝ I
  let F (y : X × (ℕ → V)) := markedRectangleCountTransform θ
    (markedRectangleCountVector B b U (orderedProfileMarkPointProcess left (g y.1, y.2)))
  have hF : Measurable F := (continuous_markedRectangleCountTransform θ).measurable.comp
    ((measurable_markedRectangleCountVector hB b hU).comp ((measurable_orderedProfileMarkPointProcess left).comp
      ((hg.comp measurable_fst).prodMk measurable_snd)))
  have hInt : Integrable F (orderedRankGaussianMarkedLaw Q : Measure (X × (ℕ → V))) := by
    apply Integrable.of_bound hF.aestronglyMeasurable 1
    exact ae_of_all _ fun y ↦ (Real.norm_of_nonneg (Real.exp_nonneg _)).symm ▸ markedRectangleCountTransform_le_one hθ _
  change (∫ y, F y ∂(orderedRankGaussianMarkedLaw Q : Measure (X × (ℕ → V)))) = _
  rw [integral_orderedRankGaussianMarkedLaw_eq_integral_fibre Q hF hInt]
  let D : Set ℂ := ⋃ i : Fin m, B (b i)
  have hD : Bornology.IsBounded D := Bornology.isBounded_iUnion.mpr (fun i ↦ hBb (b i))
  obtain ⟨R, _, hR⟩ := hD.subset_ball_lt 0 (0 : ℂ)
  obtain ⟨r, hr⟩ := exists_nat_gt R
  apply integral_congr_ae
  filter_upwards [hEscape] with a ha
  obtain ⟨N, hN⟩ := ha r
  have hOut i q (hq : N ≤ q) : orderedProfileSpectrum left (g a.1) q ∉ B (b i) := by
    intro h
    have hIn := hR (mem_iUnion.mpr ⟨i, h⟩)
    rw [mem_ball, dist_zero_right] at hIn
    exact (hN q hq).not_gt (hIn.trans hr)
  let f (q : ℕ) (u : V) := Real.exp (-markedRectangleRankEnergy B b U θ ((g a.1) q left, u))
  have hf q : Measurable (f q) := Real.measurable_exp.comp ((measurable_markedRectangleRankEnergy hB b hU θ).comp
      (measurable_const.prodMk measurable_id)).neg
  have hRep (u : ℕ → V) : F (a.1, u) = ∏ q ∈ Finset.range N, f q (u q) := by
    let y := (g a.1, u)
    have hE : escapesSpectralBalls anchorDirectionSpectrum (orderedProfileMarkPoints left y) := ha
    have hCount i := anchorMarkedRectangleCount_orderedProfile_eq_sum left y hE (hB (b i)) (hU i) N (hOut i · ·)
    have hMul i q : θ i * ((if orderedProfileMarkPoints left y q ∈ anchorMarkedRectangle (B (b i)) (U i) then 1 else 0 : ℕ) : ℝ) =
        if orderedProfileMarkPoints left y q ∈ anchorMarkedRectangle (B (b i)) (U i) then θ i else 0 := by
      split <;> simp [*]
    change Real.exp (-(∑ i : Fin m, θ i * (anchorMarkedRectangleCount (B (b i)) (U i) (orderedProfileMarkPointProcess left y) : ℝ))) = _
    simp_rw [hCount, Nat.cast_sum, Finset.mul_sum, hMul]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib, Real.exp_sum]
    rfl
  rw [show (fun u ↦ F (a.1, u)) = (fun u ↦ ∏ q ∈ Finset.range N, f q (u q)) from funext hRep,
    integral_orderedRankGaussianFibre_prefix_prod _ _ hf]
  change _ = ∏' q : ℕ, ∫ u, f q u ∂multivariateGaussian (0 : V) (a.2 q).val
  rw [tprod_eq_prod (s := Finset.range N)]
  intro q hq
  have hNq : N ≤ q := Nat.le_of_not_gt (fun ht ↦ hq (Finset.mem_range.mpr ht))
  have h0 (u : V) : markedRectangleRankEnergy B b U θ ((g a.1) q left, u) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    exact ite_eq_right (fun h ↦ hOut i q hNq h.1)
  simp [f, h0]

end NHBandPoisson
