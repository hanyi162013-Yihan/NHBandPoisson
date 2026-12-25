module

public import NHBandPoisson.AnchorDirectionLaplaceTest

/-! The limiting direction-marked process has the Poisson Laplace
functional with the product of planar area and the independent mark laws. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Classical ENNReal CompactlySupported Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

open LocallyFiniteBorelObservation

namespace MarkedPoissonSample

theorem ae_atoms_eq_sum_nearestMarkedPoint :
    ∀ᵐ x ∂law, atoms x =
      Measure.sum (fun i : Bool × ℕ ↦ Measure.dirac (i.1, nearestMarkedPoint x i.2)) := by
  let π (p : SampledAnchorProfilePoint) : OrientedBarycenterPoint := (p.1, p.2.1)
  have hπ : Measurable π := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hι := isProperMap_sampledAnchorProfilePoint.continuous.measurable
  filter_upwards [ae_sampledAnchorProfileAtoms_eq_sum_radial] with x hx
  have hMap : (sampledAnchorProfileAtoms x).map π = atoms x := by
    rw [sampledAnchorProfileAtoms, Measure.map_map hπ hι]
    exact Measure.map_id
  rw [← hMap, hx, Measure.map_sum hπ.aemeasurable]
  simp_rw [Measure.map_dirac' hπ]
  rfl

theorem testIntegral_configuration_eq_nearestMarkedPrefix (x : State)
    (hAtoms : atoms x = Measure.sum (fun i : Bool × ℕ ↦ Measure.dirac (i.1, nearestMarkedPoint x i.2)))
    (N : ℕ) (f : C_c(OrientedBarycenterPoint, ℝ))
    (hZero : ∀ b j, N ≤ j → f (b, nearestMarkedPoint x j) = 0) :
    testIntegral f (configuration x) =
      ∑ b : Bool, ∑ j ∈ Finset.range N, f (b, nearestMarkedPoint x j) := by
  have hI : Integrable f (atoms x) := f.integrable
  rw [hAtoms] at hI
  change (∫ y, f y ∂atoms x) = _
  rw [hAtoms, integral_sum_measure hI]
  simp_rw [integral_dirac]
  have hOut (i : Bool × ℕ) (hi : i ∉ (Finset.univ : Finset Bool) ×ˢ Finset.range N) :
      f (i.1, nearestMarkedPoint x i.2) = 0 := hZero i.1 i.2 (by simpa using hi)
  rw [tsum_eq_sum hOut, Finset.sum_product]

end MarkedPoissonSample

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [T1Space Y]

private theorem integral_iidOrderedAnchorDirectionLaw_prod_prefix
    (Q : ProbabilityMeasure Y) (N : ℕ) (F : ℕ → Y → ℝ) (hF : ∀ j, Measurable (F j)) :
    (∫ y : ℕ → Y, ∏ j ∈ Finset.range N, F j (y j) ∂(iidOrderedAnchorDirectionLaw Q : Measure (ℕ → Y))) =
      ∏ j ∈ Finset.range N, ∫ y, F j y ∂(Q : Measure Y) := by
  let s := Finset.range N
  let G (y : (j : s) → Y) := ∏ j : s, F j.val (y j)
  have hG : Measurable G := Finset.measurable_fun_prod _ fun j _ ↦ (hF j.val).comp (measurable_pi_apply j)
  have hRep (y : ℕ → Y) : (∏ j ∈ s, F j (y j)) = G (s.restrict y) :=
    (Finset.prod_coe_sort s (fun j ↦ F j (y j))).symm
  calc
    _ = ∫ y, G (s.restrict y) ∂(iidOrderedAnchorDirectionLaw Q : Measure (ℕ → Y)) :=
      integral_congr_ae (ae_of_all _ hRep)
    _ = _ := ?_
  change (∫ y, G (s.restrict y) ∂Measure.infinitePi (fun _ : ℕ ↦ (Q : Measure Y))) = _
  rw [integral_restrict_infinitePi _ hG.aestronglyMeasurable]
  unfold G
  rw [integral_fintype_prod_eq_prod (μ := fun _ : s ↦ (Q : Measure Y))]
  exact Finset.prod_coe_sort s (fun j : ℕ ↦ ∫ y : Y, F j y ∂(Q : Measure Y))

set_option maxHeartbeats 1200000 in
theorem ae_integral_poissonAnchorDirectionPointProcess_laplace (left : Bool)
    (Q : ProbabilityMeasure Y) (f : CompactLaplaceTest (AnchorDirectionPoint Y)) :
    ∀ᵐ x ∂MarkedPoissonSample.law,
      (∫ y : ℕ → Y, (laplace (poissonAnchorDirectionPointProcess left (x, y)) f : ℝ)
        ∂(iidOrderedAnchorDirectionLaw Q : Measure (ℕ → Y))) =
        (laplace (MarkedPoissonSample.configuration x) (anchorDirectionBaseTest left Q f) : ℝ) := by
  obtain ⟨r, hr⟩ := exists_spectral_bound_on_compactTest continuous_anchorDirectionSpectrum f.val
  filter_upwards [ae_escapes_nearestMarkedSpectra, MarkedPoissonSample.ae_atoms_eq_sum_nearestMarkedPoint]
    with x hx hAtoms
  obtain ⟨N, hN⟩ := hx r
  let p j := MarkedPoissonSample.nearestMarkedPoint x j
  let g := anchorDirectionBaseTest left Q f
  let F (j : ℕ) (y : Y) := Real.exp (-f.val ((p j, circleZeroProfileMark), y))
  have hF (j : ℕ) : Measurable (F j) :=
    ((f.val.continuous.comp (continuous_const.prodMk continuous_id)).neg.rexp).measurable
  have hZero (j : ℕ) (hj : N ≤ j) (y : Y) : f.val ((p j, circleZeroProfileMark), y) = 0 :=
    hr _ (hN j hj).le
  have hLap (y : ℕ → Y) : (laplace (poissonAnchorDirectionPointProcess left (x, y)) f : ℝ) =
      ∏ j ∈ Finset.range N, F j (y j) := by
    let a (j : ℕ) : AnchorDirectionPoint Y := ((p j, circleZeroProfileMark), y j)
    have hEsc : escapesSpectralBalls anchorDirectionSpectrum a := hx
    change Real.exp (-testIntegral f.val (orderedAtomObservation continuous_anchorDirectionSpectrum a)) = _
    rw [testIntegral_orderedAtomObservation_eq_prefix continuous_anchorDirectionSpectrum hEsc f.val N
      (fun j hj ↦ hZero j hj (y j)), ← Finset.sum_neg_distrib, Real.exp_sum]
  simp_rw [hLap]
  rw [integral_iidOrderedAnchorDirectionLaw_prod_prefix Q N F hF]
  have hGZero (b : Bool) (j : ℕ) (hj : N ≤ j) : g.val (b, p j) = 0 := by
    rw [anchorDirectionBaseTest_apply, anchorDirectionEffectiveEnergy_eq_zero Q f (p j) (hZero j hj), ite_self]
  change (∏ j ∈ Finset.range N, anchorDirectionMarkLaplaceAverage Q f (p j)) =
    Real.exp (-testIntegral g.val (MarkedPoissonSample.configuration x))
  rw [MarkedPoissonSample.testIntegral_configuration_eq_nearestMarkedPrefix x hAtoms N g.val hGZero]
  have hSum : (∑ b : Bool, ∑ j ∈ Finset.range N, g.val (b, p j)) =
      ∑ j ∈ Finset.range N, anchorDirectionEffectiveEnergy Q f (p j) := by
    cases left <;> simp [g, anchorDirectionBaseTest_apply]
  rw [hSum, ← Finset.sum_neg_distrib, Real.exp_sum]
  simp_rw [exp_neg_anchorDirectionEffectiveEnergy]

set_option maxHeartbeats 1100000 in
theorem integral_poissonAnchorDirectionPointProcess_laplace [T2Space Y] [RegularSpace Y]
    [LocallyCompactSpace Y] [SecondCountableTopology Y]
    (left : Bool) (Q : ProbabilityMeasure Y) (f : CompactLaplaceTest (AnchorDirectionPoint Y)) :
    (∫ p, (laplace (poissonAnchorDirectionPointProcess left p) f : ℝ)
      ∂(MarkedPoissonSample.law.prod (iidOrderedAnchorDirectionLaw Q : Measure (ℕ → Y)))) =
      Real.exp (-(∫ w, ∫ t, 1 - anchorDirectionMarkLaplaceAverage Q f (w, t)
        ∂uniformBlockLocationLaw)) := by
  let G (p : MarkedPoissonSample.State × (ℕ → Y)) := (laplace (poissonAnchorDirectionPointProcess left p) f : ℝ)
  have hG : Measurable G :=
    (continuous_subtype_val.comp ((continuous_apply f).comp continuous_laplace)).measurable.comp
      (measurable_poissonAnchorDirectionPointProcess left)
  have hI : Integrable G (MarkedPoissonSample.law.prod (iidOrderedAnchorDirectionLaw Q : Measure (ℕ → Y))) := by
    apply Integrable.of_bound hG.aestronglyMeasurable 1
    exact ae_of_all _ fun p ↦ by
      have h := (laplace (poissonAnchorDirectionPointProcess left p) f).property
      change ‖(laplace (poissonAnchorDirectionPointProcess left p) f : ℝ)‖ ≤ 1
      rw [Real.norm_of_nonneg h.1]
      exact h.2
  change (∫ p, G p ∂(MarkedPoissonSample.law.prod (iidOrderedAnchorDirectionLaw Q : Measure (ℕ → Y)))) = _
  rw [integral_prod _ hI, integral_congr_ae (ae_integral_poissonAnchorDirectionPointProcess_laplace left Q f),
    MarkedPoissonSample.integral_configuration_laplace]
  simp_rw [markedSpatialLaplaceIntensity_anchorDirectionBaseTest]


theorem one_sub_anchorDirectionMarkLaplaceAverage (Q : ProbabilityMeasure Y)
    (f : CompactLaplaceTest (AnchorDirectionPoint Y)) (p : ℂ × ℝ) :
    1 - anchorDirectionMarkLaplaceAverage Q f p =
      ∫ y, (1 - Real.exp (-f.val ((p, circleZeroProfileMark), y))) ∂(Q : Measure Y) := by
  let u (y : Y) := Real.exp (-f.val ((p, circleZeroProfileMark), y))
  have hU : Continuous u :=
    ((f.val.continuous.comp (continuous_const.prodMk continuous_id)).neg).rexp
  have hI : Integrable u (Q : Measure Y) := by
    apply Integrable.of_bound hU.aestronglyMeasurable 1
    exact ae_of_all _ fun y ↦ by
      change ‖Real.exp (-f.val ((p, circleZeroProfileMark), y))‖ ≤ 1
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (f.property _))
  change _ = ∫ y, ((fun _ : Y ↦ (1 : ℝ)) y - u y) ∂(Q : Measure Y)
  rw [integral_sub (integrable_const 1) hI]
  simp [anchorDirectionMarkLaplaceAverage, u, measureReal_def]

theorem integral_poissonAnchorDirectionPointProcess_productLaplace [T2Space Y] [RegularSpace Y]
    [LocallyCompactSpace Y] [SecondCountableTopology Y]
    (left : Bool) (Q : ProbabilityMeasure Y) (f : CompactLaplaceTest (AnchorDirectionPoint Y)) :
    (∫ p, (laplace (poissonAnchorDirectionPointProcess left p) f : ℝ)
      ∂(MarkedPoissonSample.law.prod (iidOrderedAnchorDirectionLaw Q : Measure (ℕ → Y)))) =
      Real.exp (-(∫ w, ∫ t, ∫ y, (1 - Real.exp (-f.val (((w, t), circleZeroProfileMark), y)))
        ∂(Q : Measure Y) ∂uniformBlockLocationLaw)) := by
  rw [integral_poissonAnchorDirectionPointProcess_laplace]
  simp_rw [one_sub_anchorDirectionMarkLaplaceAverage]

theorem tendsto_integral_anchorDirectionLaplace_of_weak [T2Space Y] [RegularSpace Y]
    [LocallyCompactSpace Y] [SecondCountableTopology Y]
    (P : ℕ → ProbabilityMeasure (AnchorDirectionPointProcess Y))
    (left : Bool) (Q : ProbabilityMeasure Y)
    (h : Tendsto P atTop (𝓝 (observationLaw (MarkedPoissonSample.law.prod
      (iidOrderedAnchorDirectionLaw Q : Measure (ℕ → Y))) (measurable_poissonAnchorDirectionPointProcess left))))
    (f : CompactLaplaceTest (AnchorDirectionPoint Y)) :
    Tendsto (fun n ↦ ∫ p, (laplace p f : ℝ) ∂(P n : Measure (AnchorDirectionPointProcess Y))) atTop
      (𝓝 (Real.exp (-(∫ w, ∫ t, ∫ y, (1 - Real.exp (-f.val (((w, t), circleZeroProfileMark), y)))
        ∂(Q : Measure Y) ∂uniformBlockLocationLaw)))) := by
  let g : BoundedContinuousFunction (AnchorDirectionPointProcess Y) ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun p ↦ (laplace p f : ℝ))
      (continuous_subtype_val.comp ((continuous_apply f).comp continuous_laplace))
      1 (fun p ↦ by rw [Real.norm_of_nonneg (laplace p f).property.1]; exact (laplace p f).property.2)
  have hT := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h g
  have hM : Measurable (poissonAnchorDirectionPointProcess (Y := Y) left) :=
    measurable_poissonAnchorDirectionPointProcess left
  change Tendsto _ atTop (𝓝 (∫ p, (laplace p f : ℝ) ∂(MarkedPoissonSample.law.prod
    (iidOrderedAnchorDirectionLaw Q : Measure (ℕ → Y))).map (poissonAnchorDirectionPointProcess left))) at hT
  have hg : Measurable (fun p : AnchorDirectionPointProcess Y ↦ (laplace p f : ℝ)) := g.continuous.measurable
  rw [integral_map hM.aemeasurable hg.aestronglyMeasurable,
    integral_poissonAnchorDirectionPointProcess_productLaplace] at hT
  exact hT

end NHBandPoisson
