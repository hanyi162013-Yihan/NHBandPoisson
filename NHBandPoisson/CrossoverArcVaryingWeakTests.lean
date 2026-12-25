module

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Bounded tests that vary with the mesh may be integrated against a
weakly converging sequence if they converge uniformly on compact sets. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology BoundedContinuousFunction

namespace NHBandPoisson

theorem continuous_crossoverArc_limit_of_moving_paths {X : Type*} [MetricSpace X]
    {g : X→ℂ} {F : ℕ→X→ℂ}
    (hMove : ∀ (a : ℕ→ℕ) (x : ℕ→X) (x₀ : X), Tendsto a atTop atTop →
      Tendsto x atTop (𝓝 x₀) → Tendsto (fun n ↦ F (a n) (x n)) atTop (𝓝 (g x₀))) :
    Continuous g := by
  rw [continuous_iff_seqContinuous]
  intro x x₀ hx
  have hPick (n : ℕ) : ∃ a : ℕ, n≤a ∧ ‖F a (x n)-g (x n)‖<1/(n+1:ℝ) := by
    have h := hMove id (fun _ ↦ x n) (x n) tendsto_id tendsto_const_nhds
    have he : ∀ᶠ a in atTop, ‖F a (x n)-g (x n)‖<1/(n+1:ℝ) := by
      simpa only [id_eq,dist_eq_norm] using (Metric.tendsto_nhds.mp h) _ (by positivity)
    exact ((eventually_ge_atTop n).and he).exists
  choose a ha hErr using hPick
  have hF := hMove a x x₀ (tendsto_atTop_mono ha tendsto_id) hx
  have hDiff : Tendsto (fun n ↦ g (x n)-F (a n) (x n)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [norm_sub_rev]
    exact (hErr n).le
  simpa only [sub_add_cancel,zero_add,Function.comp_def] using hDiff.add hF

theorem eventually_crossoverArc_uniformOn_compact_of_moving_paths {X : Type*}
    [MetricSpace X] {g : X→ℂ} (hg : Continuous g) {F : ℕ→X→ℂ}
    (hMove : ∀ (a : ℕ→ℕ) (x : ℕ→X) (x₀ : X), Tendsto a atTop atTop →
      Tendsto x atTop (𝓝 x₀) → Tendsto (fun n ↦ F (a n) (x n)) atTop (𝓝 (g x₀)))
    {K : Set X} (hK : IsCompact K) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n in atTop, ∀ x∈K, ‖F n x-g x‖<ε := by
  by_contra h
  have hBad : ∀ k : ℕ, ∃ n, ∃ _ : k≤n, ∃ x, ∃ _ : x∈K, ε≤‖F n x-g x‖ := by
    simpa only [Filter.eventually_atTop,not_exists,not_forall,not_imp,not_lt] using h
  choose a ha x hx hErr using hBad
  obtain ⟨y,_,φ,hφ,hxφ⟩ := hK.isSeqCompact hx
  have haTop : Tendsto a atTop atTop := tendsto_atTop_mono ha tendsto_id
  have hF := hMove (a ∘ φ) (x ∘ φ) y (haTop.comp hφ.tendsto_atTop) hxφ
  have hG := hg.continuousAt.tendsto.comp hxφ
  have hDiff := (hF.sub hG).norm
  rw [sub_self,norm_zero] at hDiff
  have hlt : ∀ᶠ n in atTop, ‖F (a (φ n)) (x (φ n))-g (x (φ n))‖<ε :=
    hDiff.eventually (Iio_mem_nhds hε)
  obtain ⟨n,hn⟩ := hlt.exists
  exact (not_lt_of_ge (hErr (φ n))) hn

theorem tendsto_integral_crossoverArc_varyingWeakTests {X : Type*}
    [MetricSpace X] [SecondCountableTopology X] [CompleteSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : ℕ→ProbabilityMeasure X} {μ₀ : ProbabilityMeasure X}
    (hμ : Tendsto μ atTop (𝓝 μ₀)) (g : X→ᵇℂ) (F : ℕ→X→ℂ)
    (hFm : ∀ n, Measurable (F n)) {B : ℝ} (hB : 0≤B) (hBound : ∀ n x,‖F n x‖≤B)
    (hCompact : ∀ K : Set X, IsCompact K → ∀ ε > 0,
      ∀ᶠ n in atTop, ∀ x∈K, ‖F n x-g x‖<ε) :
    Tendsto (fun n ↦ ∫ x,F n x ∂(μ n : Measure X)) atTop
      (𝓝 (∫ x,g x ∂(μ₀:Measure X))) := by
  let S := insert μ₀ (range μ)
  have hS : IsCompact (closure S) := hμ.isCompact_insert_range.closure
  have hTight := isTightMeasureSet_of_isCompact_closure hS
  have hG := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hμ g
  let C := B+‖g‖
  have hC : 0≤C := add_nonneg hB (norm_nonneg g)
  have hDiff : Tendsto (fun n ↦ (∫ x,F n x ∂(μ n : Measure X))-
      (∫ x,g x ∂(μ n:Measure X))) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hδ : 0<ε/(4*(C+1)) := by positivity
    let δ := ENNReal.ofReal (ε/(4*(C+1)))
    obtain ⟨K,hK,hTail⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hTight
      δ (ENNReal.ofReal_pos.mpr hδ)
    have hKm : MeasurableSet Kᶜ := hK.isClosed.measurableSet.compl
    filter_upwards [hCompact K hK (ε/2) (by positivity)] with n hn
    let ν : Measure X := μ n
    have hν : ν∈{((m : ProbabilityMeasure X) : Measure X) | m∈S} :=
      ⟨μ n,mem_insert_of_mem _ (mem_range_self n),rfl⟩
    have hMeasure : ν.real Kᶜ≤ε/(4*(C+1)) :=
      ENNReal.toReal_le_of_le_ofReal hδ.le (hTail ν hν)
    have hCost : C*ν.real Kᶜ≤ε/4 := by
      have h := (le_div_iff₀ (by positivity : 0<4*(C+1))).mp hMeasure
      have hν₀ : 0≤ν.real Kᶜ := ENNReal.toReal_nonneg
      nlinarith
    have hFV : Integrable (F n) ν :=
      (integrable_const B).mono' (hFm n).aestronglyMeasurable (Eventually.of_forall (hBound n))
    have hGV : Integrable g ν :=
      (integrable_const ‖g‖).mono' g.continuous.measurable.aestronglyMeasurable
        (Eventually.of_forall g.norm_coe_le_norm)
    let J := Kᶜ.indicator (fun _ : X ↦ C)
    have hJ : Integrable J ν := (integrable_const C).indicator hKm
    have hDom (x : X) : ‖F n x-g x‖≤ε/2+J x := by
      by_cases hx : x∈K
      · simpa [J,hx] using (hn x hx).le
      · have h := (norm_sub_le (F n x) (g x)).trans (add_le_add (hBound n x) (g.norm_coe_le_norm x))
        simpa [J,hx] using h.trans (le_add_of_nonneg_left (show 0≤ε/2 by positivity))
    rw [dist_zero_right,← integral_sub hFV hGV]
    have hJint : (∫ x,J x ∂ν)=C*ν.real Kᶜ := by
      rw [show J=Kᶜ.indicator (fun _ : X ↦ C) from rfl,integral_indicator hKm,
        integral_const,Measure.real,Measure.restrict_apply_univ,smul_eq_mul,mul_comm]
      rfl
    calc
      _ ≤ ∫ x,ε/2+J x ∂ν :=
        norm_integral_le_of_norm_le ((integrable_const (ε/2)).add hJ) (Eventually.of_forall hDom)
      _ = ε/2+C*ν.real Kᶜ := by
        rw [integral_add (integrable_const (ε/2)) hJ,hJint,integral_const,probReal_univ,one_smul]
      _ < ε := by linarith
  simpa only [sub_add_cancel,zero_add] using hDiff.add hG

end NHBandPoisson
