module

public import NHBandPoisson.PeriodicEntropyPowerRectangleCountLimit
public import NHBandPoisson.OrderedGaussianRectangleLaplace

/-! Along the same covariance subsequence, count transforms on Borel
spectral windows tend to the conditional Gaussian rank product. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped Topology Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

open LocallyFiniteBorelObservation

variable {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}

def orderedGaussianRectangleTransformExpectation
    (Q : ProbabilityMeasure (OrderedProfileWindowObservation × (ℕ → GaussianCovarianceCone I))) (left : Bool)
    (B : ℕ → Set ℂ) (b : Fin m → ℕ) (U : Fin m → Set (EuclideanSpace ℝ I)) (θ : Fin m → ℝ) : ℝ :=
  ∫ a, (∏' q : ℕ, ∫ u, Real.exp (-markedRectangleRankEnergy B b U θ (a.1.1 q left, u))
    ∂multivariateGaussian (0 : EuclideanSpace ℝ I) (a.2 q).val)
    ∂(Q : Measure (OrderedProfileWindowObservation × (ℕ → GaussianCovarianceCone I)))

set_option maxHeartbeats 1900000 in
theorem ae_escapes_orderedProfileWindowSpectrum_of_poisson_marginal
    (Q : ProbabilityMeasure (OrderedProfileWindowObservation × (ℕ → GaussianCovarianceCone I))) (left : Bool)
    {B : ℕ → Set ℂ} (hB : ∀ i, MeasurableSet (B i))
    (hQ : Q.map Prod.fst = observationLaw MarkedPoissonSample.law
      ((measurable_orderedProfileWindowObservation left hB).comp measurable_poissonOrderedSampledAnchorProfiles)) :
    ∀ᵐ a ∂(Q : Measure (OrderedProfileWindowObservation × (ℕ → GaussianCovarianceCone I))),
      escapesSpectralBalls id (orderedProfileSpectrum left a.1.1) := by
  let A := OrderedProfileWindowObservation × (ℕ → GaussianCovarianceCone I)
  let R := forgetOrderedWindowMembership (Y := GaussianCovarianceCone I)
  have hR : Measurable R := continuous_forgetOrderedWindowMembership.measurable
  let G := orderedProfileWindowObservation left B ∘ poissonOrderedSampledAnchorProfiles
  have hG : Measurable G := (measurable_orderedProfileWindowObservation left hB).comp measurable_poissonOrderedSampledAnchorProfiles
  have hProj : (Q.map R).map Prod.fst = observationLaw MarkedPoissonSample.law measurable_poissonOrderedSampledAnchorProfiles := by
    apply ProbabilityMeasure.toMeasure_injective
    change (((Q : Measure A).map R).map Prod.fst) = _
    rw [Measure.map_map measurable_fst hR, show Prod.fst ∘ R = Prod.fst ∘ Prod.fst from rfl,
      ← Measure.map_map measurable_fst measurable_fst,
      show (Q : Measure A).map Prod.fst = MarkedPoissonSample.law.map G from congrArg ProbabilityMeasure.toMeasure hQ,
      Measure.map_map measurable_fst hG]
    rfl
  have hMP : MeasurePreserving R (Q : Measure A) ((Q.map R) : Measure _) := ⟨hR, rfl⟩
  exact hMP.quasiMeasurePreserving.ae (ae_escapes_orderedProfileMarkPoints_of_poisson_marginal left (Q.map R) hProj)

def BulkPeriodicEntropyPowerRectangleLaplaceSubsequenceLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ, ∀ hL : (∀ n, 4 ≤ L n),
    Tendsto W atTop atTop → Tendsto (fun n ↦ (W n + 1) * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n + 1) ((W n + 1) * L n)) atTop (𝓝 0) →
    ∀ z : ℕ → ℂ, (∀ n, z n ∈ bulk δ) → ∀ left : Bool,
    ∀ (B : ℕ → Set ℂ) (hB : ∀ i, MeasurableSet (B i)), (∀ i, Bornology.IsBounded (B i)) →
    ∀ {J : Type*} [Fintype J] [DecidableEq J], ∀ p : J → ℕ, Injective p → (∀ i, 2 ≤ p i) →
      let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
      let : ∀ n, NeZero (Fintype.card (Site (W n + 1) (L n))) :=
        fun n ↦ ⟨by rw [card_site]; exact (Nat.mul_pos (Nat.succ_pos _) (NeZero.pos (L n))).ne'⟩
      let s n := Real.sqrt (((((W n + 1) * L n) : ℕ) : ℝ) * bulkMeanDensityLimit (W n + 1) (z n))
      ∃ (t : ℕ → ℕ) (Q : ProbabilityMeasure (OrderedProfileWindowObservation × (ℕ → GaussianCovarianceCone (Option J)))),
        StrictMono t ∧
        Q.map Prod.fst = observationLaw MarkedPoissonSample.law
          ((measurable_orderedProfileWindowObservation left hB).comp measurable_poissonOrderedSampledAnchorProfiles) ∧
        ∀ (m : ℕ) (b : Fin m → ℕ) (U : Fin m → Set (EuclideanSpace ℝ (Option J))),
          (∀ i, MeasurableSet (U i)) → (∀ i, volume (frontier (U i)) = 0) →
          ∀ θ : Fin m → ℝ, (∀ i, 0 ≤ θ i) →
            Tendsto (fun n ↦ ∫ x, markedRectangleCountTransform θ
              (markedRectangleCountVector B b U (periodicEntropyPowerPointProcess p left (s (t n)) (z (t n)) x))
              ∂fullOrientedLineAnchorLaw (W (t n) + 1) (L (t n)))
              atTop (𝓝 (orderedGaussianRectangleTransformExpectation Q left B b U θ))

universe u

set_option maxHeartbeats 3000000 in
theorem bulkPeriodicEntropyPowerRectangleLaplaceSubsequenceLaw_of_countLaw
    (hCount : BulkPeriodicEntropyPowerRectangleCountSubsequenceLaw.{u}) :
    BulkPeriodicEntropyPowerRectangleLaplaceSubsequenceLaw.{u} := by
  intro δ hδ hδ' W L hL hW hN hScale z hz left B hB hBb J _ _ p hp hOrder _ _ s
  obtain ⟨t, Q, ht, hQ, _, hJoint⟩ := hCount δ hδ hδ' W L hL hW hN hScale z hz left B hB hBb (I := J) p hp hOrder
  refine ⟨t, Q, ht, hQ, ?_⟩
  intro m b U hU hFront θ hθ
  let V := EuclideanSpace ℝ (Option J)
  let Y := AnchorDirectionPointProcess V × (Fin m → ℕ)
  let Pₙ n := periodicEntropyPowerPointProcess (W := W (t n)) (L := L (t n)) p left (s (t n)) (z (t n))
  let P₀ := orderedProfileMarkPointProcess left ∘ forgetOrderedWindowMembership (Y := V)
  let μ n := fullOrientedLineAnchorLaw (W (t n) + 1) (L (t n))
  let ν := (orderedRankGaussianMarkedLaw Q : Measure (OrderedProfileWindowObservation × (ℕ → V)))
  let R := markedRectangleCountVector B b U
  let hR := measurable_markedRectangleCountVector hB b hU
  have hPₙ n : Measurable (Pₙ n) := measurable_periodicEntropyPowerPointProcess (W := W (t n)) (L := L (t n)) p left (s (t n)) (z (t n))
  have hP₀ : Measurable P₀ := (measurable_orderedProfileMarkPointProcess left).comp
    continuous_forgetOrderedWindowMembership.measurable
  let f (x : Y) := markedRectangleCountTransform θ x.2
  have hf : Continuous f := (continuous_markedRectangleCountTransform θ).comp continuous_snd
  let F := BoundedContinuousFunction.ofNormedAddCommGroup f hf 1 (fun x ↦
    (Real.norm_of_nonneg (Real.exp_nonneg _)).symm ▸ markedRectangleCountTransform_le_one hθ x.2)
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hJoint m b U hU hFront).1) F
  change Tendsto (fun n ↦ ∫ y, F y ∂observationLaw (μ n) ((hPₙ n).prodMk (hR.comp (hPₙ n)))) atTop
    (𝓝 (∫ y, F y ∂observationLaw ν (hP₀.prodMk (hR.comp hP₀)))) at h
  have hTarget : (∫ y, F y ∂observationLaw ν (hP₀.prodMk (hR.comp hP₀))) =
      orderedGaussianRectangleTransformExpectation Q left B b U θ := by
    change (∫ y, f y ∂ν.map (fun x ↦ (P₀ x, R (P₀ x)))) = _
    have hM : Measurable (fun x ↦ (P₀ x, R (P₀ x))) := hP₀.prodMk (hR.comp hP₀)
    rw [integral_map hM.aemeasurable hf.measurable.aestronglyMeasurable]
    exact integral_markedRectangleCountTransform_eq_rank_product Q left measurable_fst
      (ae_escapes_orderedProfileWindowSpectrum_of_poisson_marginal Q left hB hQ) hB hBb b hU θ hθ
  rw [hTarget] at h
  exact h.congr fun n ↦ integral_map ((hPₙ n).prodMk (hR.comp (hPₙ n))).aemeasurable
    hf.measurable.aestronglyMeasurable

end NHBandPoisson
