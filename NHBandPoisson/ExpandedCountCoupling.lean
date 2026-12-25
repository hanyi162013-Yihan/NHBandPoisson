module

public import NHBandPoisson.PoissonCountWasserstein
public import NHBandPoisson.ProductProbabilityVariation

/-! An explicit joint realization bounds the expected ℓ¹ discrepancy,
the probability of disagreement and the Wasserstein distance of the laws. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

open scoped Topology

variable {I : Type*} [Fintype I]
local notation "V" => I → ℕ


theorem expanded_count_joint_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {X Y : Ω → V} (hx : Measurable X) (hy : Measurable Y)
    (hi : ∀ i, Integrable (fun ω ↦ |(X ω i:ℝ) - (Y ω i:ℝ)|) μ) :
    let d := ∑ i, ∫ ω, |(X ω i:ℝ) - (Y ω i:ℝ)| ∂μ
    (∫ ω, crossoverCountVectorCost (X ω) (Y ω) ∂μ) = d ∧
    μ.real {ω | X ω ≠ Y ω} ≤ d ∧
    countWassersteinOne (μ.map X) (μ.map Y) ≤ ENNReal.ofReal d := by
  intro d
  have he : (∫ ω, crossoverCountVectorCost (X ω) (Y ω) ∂μ) = d :=
    integral_finsetSum _ (fun i _ ↦ hi i)
  refine ⟨he,?_,?_⟩
  · have hsub : {ω | X ω ≠ Y ω} ⊆ ⋃ i, {ω | X ω i ≠ Y ω i} := by
      intro ω h
      by_contra! h'
      exact h (funext fun i ↦ by
        by_contra hn
        exact h' (mem_iUnion.mpr ⟨i,hn⟩))
    refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le _).trans ?_)
    exact Finset.sum_le_sum fun i _ ↦ measureReal_natDisagreement_le_integral_abs μ
      ((measurable_pi_apply i).comp hx) ((measurable_pi_apply i).comp hy) (hi i)
  · let F (ω : Ω) := (X ω, Y ω)
    have hF : Measurable F := hx.prodMk hy
    refine (countWassersteinOne_le (μ.map F) ?_ ?_).trans_eq ?_
    · rw [Measure.map_map measurable_fst hF]
      rfl
    · rw [Measure.map_map measurable_snd hF]
      rfl
    · have hI : Integrable (fun ω ↦ crossoverCountVectorCost (X ω) (Y ω)) μ :=
        integrable_finsetSum _ fun i _ ↦ hi i
      rw [lintegral_map measurable_crossoverCountTransportCost hF, ← he,
        ofReal_integral_eq_lintegral_ofReal hI
          (ae_of_all _ fun ω ↦ crossoverCountVectorCost_nonneg _ _)]
      rfl

theorem expanded_count_joint_tendsto {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    (X Y : (n : ℕ) → Ω n → V) (hx : ∀ n, Measurable (X n)) (hy : ∀ n, Measurable (Y n))
    (hi : ∀ n i, Integrable (fun ω ↦ |(X n ω i:ℝ) - (Y n ω i:ℝ)|) (μ n))
    (ht : ∀ i, Tendsto (fun n ↦ ∫ ω, |(X n ω i:ℝ) - (Y n ω i:ℝ)| ∂μ n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ ω, crossoverCountVectorCost (X n ω) (Y n ω) ∂μ n) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ (μ n).real {ω | X n ω ≠ Y n ω}) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ countWassersteinOne ((μ n).map (X n)) ((μ n).map (Y n))) atTop (𝓝 0) ∧
    TendstoUniformly (fun n S ↦ |((μ n).map (X n)).real S - ((μ n).map (Y n)).real S|)
      (fun _ ↦ 0) atTop := by
  let d n := ∑ i, ∫ ω, |(X n ω i:ℝ) - (Y n ω i:ℝ)| ∂μ n
  have hd : Tendsto d atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ ↦ ht i)
  have hj n := expanded_count_joint_bound (μ n) (hx n) (hy n) (hi n)
  have hE : Tendsto (fun n ↦ (μ n).real {ω | X n ω ≠ Y n ω}) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ (hj n).2.1) hd
  refine ⟨hd.congr' (Eventually.of_forall fun n ↦ (hj n).1.symm),hE,?_,?_⟩
  · have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hd
    rw [ENNReal.ofReal_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ ↦ bot_le) (fun n ↦ (hj n).2.2)
  · apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [hE.eventually (gt_mem_nhds hε)] with n hn S
    rw [Real.dist_eq, zero_sub, abs_neg, abs_abs]
    exact lt_of_le_of_lt (abs_measureReal_map_sub_le_of_agree_outside (μ n) (hx n) (hy n)
      S.to_countable.measurableSet (B:={ω | X n ω ≠ Y n ω}) (fun _ h ↦ not_not.mp h)) hn

end NHBandPoisson

