module

public import NHBandPoisson.LocallyFiniteVagueProperMap
public import NHBandPoisson.LocallyFiniteVagueSecondCountable

/-! A varying family of proper changes of coordinates acts
continuously when the maps and their inverses vary continuously. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Function Metric
open scoped CompactlySupported ENNReal Topology

namespace NHBandPoisson.LocallyFiniteBorelObservation

variable {X D : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [LocallyCompactSpace X] [SigmaCompactSpace X] [PseudoMetricSpace D]

private def pullbackCompactTest {Y : Type*} [TopologicalSpace Y] {F : X → Y}
    (hF : IsProperMap F) (f : C_c(Y, ℝ)) : C_c(X, ℝ) :=
  ⟨⟨f ∘ F, f.continuous.comp hF.continuous⟩, by
    apply (hF.isCompact_preimage f.hasCompactSupport).of_isClosed_subset isClosed_closure
    exact closure_minimal (fun _ h ↦ subset_closure h) (isClosed_closure.preimage hF.continuous)⟩

theorem eventually_measureReal_compact_le {p : ℕ → LocallyFiniteBorelObservation X} {q : LocallyFiniteBorelObservation X}
    (hT : Tendsto p atTop (𝓝 q)) {K : Set X} (hK : IsCompact K) :
    ∃ C > (0 : ℝ), ∀ᶠ n in atTop, (p n).measure.real K ≤ C := by
  let E := CompactExhaustion.choice X
  obtain ⟨i, hi⟩ := E.exists_superset_of_isCompact hK
  obtain ⟨f, hOne, _, hCompact, hRange⟩ := exists_continuous_one_zero_of_isCompact hK
    isOpen_interior.isClosed_compl
    (disjoint_compl_right_iff_subset.mpr (hi.trans (E.subset_interior_succ i)))
  let g : C_c(X, ℝ) := ⟨f, hCompact⟩
  have hNonneg : ∀ x, 0 ≤ g x := fun x ↦ (hRange x).1
  have hOne' : ∀ x ∈ K, g x = 1 := fun x hx ↦ hOne hx
  let C := testIntegral g q + 1
  have hC : testIntegral g q < C := lt_add_one _
  have hPos : 0 < C := (integral_nonneg hNonneg).trans_lt hC
  refine ⟨C, hPos, ?_⟩
  filter_upwards [(tendsto_iff_testIntegral.mp hT g).eventually (gt_mem_nhds hC)] with n hn
  exact (measureReal_le_testIntegral_of_eq_one hK (p n) g hNonneg hOne').trans hn.le

theorem tendsto_mapProper_family
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [LocallyCompactSpace Y] [T2Space Y]
    (F : D × X → Y) (G : D × Y → X) (hF : Continuous F) (hG : Continuous G)
    (hInv : ∀ d x, G (d, F (d, x)) = x)
    (hProper : ∀ d, IsProperMap (fun x ↦ F (d, x)))
    {d : D} {dSeq : ℕ → D} (hD : Tendsto dSeq atTop (𝓝 d))
    {p : ℕ → LocallyFiniteBorelObservation X} {q : LocallyFiniteBorelObservation X}
    (hT : Tendsto p atTop (𝓝 q)) :
    Tendsto (fun n ↦ mapProper (hProper (dSeq n)) (p n)) atTop (𝓝 (mapProper (hProper d) q)) := by
  apply tendsto_iff_testIntegral.mpr
  intro f
  let g (v : D) := pullbackCompactTest (hProper v) f
  have hRead (v : D) (z : LocallyFiniteBorelObservation X) :
      testIntegral f (mapProper (hProper v) z) = testIntegral (g v) z :=
    integral_map (hProper v).continuous.measurable.aemeasurable f.continuous.measurable.aestronglyMeasurable
  simp_rw [hRead]
  let J := insert d (range dSeq)
  have hJ : IsCompact J := hD.isCompact_insert_range
  have hd : d ∈ J := mem_insert d _
  have hDJ : ∀ᶠ n in atTop, dSeq n ∈ J := Eventually.of_forall fun n ↦ mem_insert_of_mem _ (mem_range_self n)
  let K := G '' (J ×ˢ tsupport (f : Y → ℝ))
  have hK : IsCompact K := (hJ.prod f.hasCompactSupport).image hG
  have hSupport (v : D) (hv : v ∈ J) : Function.support (g v : X → ℝ) ⊆ K := by
    intro x hx
    exact ⟨(v, F (v, x)), ⟨hv, subset_tsupport _ hx⟩, hInv v x⟩
  let H (r : D × X) := f (F r)
  have hUni : UniformContinuousOn H (J ×ˢ K) :=
    (hJ.prod hK).uniformContinuousOn_of_continuous (f.continuous.comp hF).continuousOn
  obtain ⟨C, hC, hMass⟩ := eventually_measureReal_compact_le hT hK
  have hGap : Tendsto (fun n ↦ testIntegral (g (dSeq n)) (p n) - testIntegral (g d) (p n)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let η := (ε / 2) / C
    have hη : 0 < η := by unfold η; positivity
    obtain ⟨δ, hδ, hNear⟩ := Metric.uniformContinuousOn_iff.mp hUni η hη
    filter_upwards [hDJ, hMass, Metric.tendsto_nhds.mp hD δ hδ] with n hn hMn hδn
    have hBound := abs_testIntegral_sub_le_uniformApprox hK (p n) (g (dSeq n)) (g d)
      (hSupport _ hn) (hSupport _ hd) (ε := η) (fun x hx ↦ by
        have hDist : dist (dSeq n, x) (d, x) < δ := by
          rwa [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        exact (hNear (dSeq n, x) ⟨hn, hx⟩ (d, x) ⟨hd, hx⟩ hDist).le)
    rw [Real.dist_eq, sub_zero]
    have he : η * C = ε / 2 := div_mul_cancel₀ _ hC.ne'
    exact (hBound.trans ((mul_le_mul_of_nonneg_left hMn hη.le).trans_eq he)).trans_lt (by linarith)
  have h := hGap.add (tendsto_iff_testIntegral.mp hT (g d))
  simpa only [sub_add_cancel, zero_add] using h

end NHBandPoisson.LocallyFiniteBorelObservation
