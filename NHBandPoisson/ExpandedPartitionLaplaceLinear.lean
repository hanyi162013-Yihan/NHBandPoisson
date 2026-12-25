module

public import NHBandPoisson.ExpandedPartitionDensityUnfolded
public import NHBandPoisson.ExpandedPartitionGeometry
public import NHBandPoisson.PoissonNearCut
public import Mathlib.MeasureTheory.Integral.Layercake

/-! Section 7.3, Step 4. Apply the bounds on measurable windows to
the super-level sets of a Laplace test. Layer-cake integration gives a
relative bound for its linear statistic before taking a limit. -/

@[expose] public noncomputable section

open MeasureTheory Filter Set Metric
open scoped ENNReal Topology

namespace NHBandPoisson

private theorem expanded_partition_tail_integrable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {g : Ω → ℝ} (hg : Integrable g μ) (hg₀ : ∀ x, 0 ≤ g x) :
    IntegrableOn (fun t : ℝ ↦ μ.real {x | t < g x}) (Ioi 0) := by
  have hm : Antitone (fun t : ℝ ↦ μ {x | t < g x}) :=
    fun _ _ h ↦ measure_mono (fun _ hx ↦ lt_of_le_of_lt h hx)
  refine ⟨hm.measurable.ennreal_toReal.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ measureReal_nonneg)).mpr ?_⟩
  have h := hg.lintegral_lt_top
  rw [lintegral_eq_lintegral_meas_lt μ (ae_of_all _ hg₀) hg.aemeasurable] at h
  exact lt_of_le_of_lt (lintegral_mono fun _ ↦ ENNReal.ofReal_toReal_le) h

theorem expanded_partition_test_of_counts {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (μ : Measure Ω) [IsFiniteMeasure μ] {Y : Ω → J → ℂ} (hY : Measurable Y)
    {g : ℂ → ℝ} (hg : Continuous g) (hc : HasCompactSupport g)
    (hg₀ : ∀ x, 0 ≤ g x) (hg₁ : ∀ x, g x ≤ 1) {R ε : ℝ}
    (hs : tsupport g ⊆ closedBall 0 R)
    (h : ∀ U : Set ℂ, MeasurableSet U → U ⊆ closedBall 0 R →
      |(∫ ω, ∑ j, U.indicator (1:ℂ → ℝ) (Y ω j) ∂μ) - volume.real U| ≤ ε*volume.real U) :
    |(∫ ω, ∑ j, g (Y ω j) ∂μ) - ∫ x, g x| ≤ ε * ∫ x, g x := by
  let A (j : J) (t : ℝ) := {ω | t < g (Y ω j)}
  let S (t : ℝ) := {x | t < g x}
  let F (t : ℝ) := ∑ j, μ.real (A j t)
  let G (t : ℝ) := volume.real (S t)
  have hm (j : J) : Measurable (fun ω ↦ g (Y ω j)) :=
    hg.measurable.comp ((measurable_pi_apply j).comp hY)
  have hi (j : J) : Integrable (fun ω ↦ g (Y ω j)) μ := by
    apply Integrable.of_bound (hm j).aestronglyMeasurable 1
    exact ae_of_all _ fun _ ↦ (Real.norm_of_nonneg (hg₀ _)).trans_le (hg₁ _)
  have ht (j : J) : IntegrableOn (fun t ↦ μ.real (A j t)) (Ioi 0) :=
    expanded_partition_tail_integrable (hi j) (fun _ ↦ hg₀ _)
  have hF : IntegrableOn F (Ioi 0) := integrable_finsetSum _ fun j _ ↦ ht j
  have hI : Integrable g := hg.integrable_of_hasCompactSupport hc
  have hG : IntegrableOn G (Ioi 0) := expanded_partition_tail_integrable hI hg₀
  have he : (∫ ω, ∑ j, g (Y ω j) ∂μ) = ∫ t in Ioi 0, F t := by
    unfold F
    rw [integral_finsetSum _ fun j _ ↦ hi j,integral_finsetSum _ fun j _ ↦ ht j]
    exact Finset.sum_congr rfl fun j _ ↦ (hi j).integral_eq_integral_meas_lt
      (ae_of_all _ fun _ ↦ hg₀ _)
  have he' : (∫ x, g x) = ∫ t in Ioi 0, G t :=
    hI.integral_eq_integral_meas_lt (ae_of_all _ hg₀)
  rw [he,he',← integral_sub hF hG,← integral_const_mul,← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hG.const_mul ε) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
  have hS : MeasurableSet (S t) := measurableSet_lt measurable_const hg.measurable
  have hSub : S t ⊆ closedBall 0 R := by
    intro x hx
    exact hs (subset_tsupport _ (Function.mem_support.mpr (ne_of_gt (lt_trans ht' hx))))
  have heq : (∫ ω, ∑ j, (S t).indicator (1:ℂ → ℝ) (Y ω j) ∂μ) = F t := by
    have hA (j : J) : MeasurableSet (A j t) := measurableSet_lt measurable_const (hm j)
    have ha (j : J) (ω : Ω) :
        (S t).indicator (1:ℂ → ℝ) (Y ω j) = (A j t).indicator (1:Ω → ℝ) ω := by
      by_cases hx : t < g (Y ω j)
      · simp only [indicator_of_mem (show Y ω j ∈ S t from hx),
          indicator_of_mem (show ω ∈ A j t from hx),Pi.one_apply]
      · exact (indicator_of_notMem (show Y ω j ∉ S t from hx) _).trans
          (indicator_of_notMem (show ω ∉ A j t from hx) _).symm
    simp_rw [ha]
    have ha' (j : J) : Integrable ((A j t).indicator (1:Ω → ℝ)) μ :=
      (integrable_const (1:ℝ)).indicator (hA j)
    rw [integral_finsetSum _ (fun j _ ↦ ha' j)]
    exact Finset.sum_congr rfl fun j _ ↦ integral_indicator_one (hA j)
  have hh := h _ hS hSub
  rw [heq] at hh
  exact (Real.norm_eq_abs _).trans_le hh

end NHBandPoisson
