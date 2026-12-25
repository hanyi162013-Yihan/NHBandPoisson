module

public import NHBandPoisson.CompactProbabilityMeasureTestComparison

/-! For a fixed weak limit, convergence in probability of bounded
continuous tests gives convergence in probability of the random
probability measures, also on varying sampling spaces. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology BoundedContinuousFunction

namespace NHBandPoisson

def varyingProbabilityFilter {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsFiniteMeasure (P n)] : Filter (Σ n, Ω n) where
  sets := {S | Tendsto (fun n ↦ (P n).real {x | (⟨n,x⟩ : Σ n, Ω n) ∉ S}) atTop (𝓝 0)}
  univ_sets := by
    change Tendsto (fun n ↦ (P n).real {x | (⟨n,x⟩ : Σ n, Ω n) ∉ univ}) atTop (𝓝 0)
    simpa only [mem_univ,not_true_eq_false,ofPred_false,measureReal_empty] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0:ℝ)) atTop (𝓝 0))
  sets_of_superset := by
    intro S T hS hST
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono ?_) hS
    exact fun x hx hs ↦ hx (hST hs)
  inter_sets := by
    intro S T hS hT
    have h := hS.add hT
    rw [add_zero] at h
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) h
    refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
    intro x hx
    change ¬ ((⟨n,x⟩ : Σ n, Ω n) ∈ S ∧ (⟨n,x⟩ : Σ n, Ω n) ∈ T) at hx
    exact not_and_or.mp hx

theorem mem_varyingProbabilityFilter {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsFiniteMeasure (P n)] (S : Set (Σ n, Ω n)) :
    S ∈ varyingProbabilityFilter P ↔
      Tendsto (fun n ↦ (P n).real {x | (⟨n,x⟩ : Σ n, Ω n) ∉ S}) atTop (𝓝 0) := Iff.rfl

set_option maxHeartbeats 8400000 in
theorem tendsto_measureReal_levyProkhorovDist_gt_of_test_convergence_to_fixed
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsFiniteMeasure (P n)]
    {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    (F : ∀ n, Ω n → ProbabilityMeasure Y) (G : ProbabilityMeasure Y)
    (hTest : ∀ (H : Y →ᵇ ℝ) {a : ℝ}, 0 < a →
      Tendsto (fun n ↦ (P n).real {x | a < |(∫ y, H y ∂(F n x : Measure Y))-
        (∫ y, H y ∂(G : Measure Y))|}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real {x | ε < levyProkhorovDist (F n x : Measure Y) (G : Measure Y)})
       atTop (𝓝 0) := by
  let A (p : Σ n, Ω n) := F p.1 p.2
  let ℱ := varyingProbabilityFilter P
  have hF : Tendsto A ℱ (𝓝 G) := by
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro H
    refine Metric.tendsto_nhds.mpr fun a ha ↦ ?_
    apply (mem_varyingProbabilityFilter P _).mpr
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono ?_)
      (hTest H (half_pos ha))
    intro x hx
    change ¬ dist (∫ y, H y ∂(F n x : Measure Y)) (∫ y, H y ∂(G : Measure Y)) < a at hx
    rw [Real.dist_eq] at hx
    exact (half_lt_self ha).trans_le (le_of_not_gt hx)
  let D (Q : ProbabilityMeasure Y) := levyProkhorovDist (Q : Measure Y) (G : Measure Y)
  have hD : Continuous D :=
    continuous_levyProkhorovDist_probabilityMeasure.comp (continuous_id.prodMk continuous_const)
  have h := (hD.tendsto G).comp hF
  have hZ : D G = 0 := levyProkhorovDist_self _
  rw [hZ] at h
  have hE := (mem_varyingProbabilityFilter P _).mp (h.eventually (Iio_mem_nhds hε))
  exact squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono
    (fun _ hx ↦ not_lt_of_ge (le_of_lt hx))) hE

end NHBandPoisson
