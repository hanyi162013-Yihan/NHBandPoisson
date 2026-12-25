module

public import NHBandPoisson.IndependentEmpiricalDiscreteLimit

/-! Empirical probabilities of independent discrete observations track the
average of time-varying model probabilities under uniform tail control. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped Topology ENNReal BigOperators

namespace NHBandPoisson

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]

def averageProbabilityLaw (Q : ℕ → Measure X) [∀ i,IsProbabilityMeasure (Q i)]
    (n : ℕ) : ProbabilityMeasure X :=
  ⟨(((n+1:ℕ):ℝ≥0∞)⁻¹) • ∑ i∈Finset.range (n+1),Q i, by
    constructor
    rw [Measure.smul_apply,Measure.finsetSum_apply]
    simp [smul_eq_mul,ENNReal.inv_mul_cancel]⟩

theorem averageProbabilityLaw_real (Q : ℕ → Measure X) [∀ i,IsProbabilityMeasure (Q i)]
    (n : ℕ) (S : Set X) :
    (averageProbabilityLaw Q n : Measure X).real S =
      (((n+1:ℕ):ℝ)⁻¹)*∑ i∈Finset.range (n+1),(Q i).real S := by
  change ((((n+1:ℕ):ℝ≥0∞)⁻¹) • ∑ i∈Finset.range (n+1),Q i).real S=_
  rw [measureReal_def,Measure.smul_apply,Measure.finsetSum_apply,smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.toReal_inv,ENNReal.toReal_natCast,ENNReal.toReal_sum (fun i _ ↦ measure_ne_top (Q i) S)]
  rfl

theorem abs_averageProbabilityLaw_sub_le (P Q : ℕ → Measure X)
    [∀ i,IsProbabilityMeasure (P i)] [∀ i,IsProbabilityMeasure (Q i)]
    (e : ℕ → ℝ) (n : ℕ) (S : Set X)
    (h : ∀ i∈Finset.range (n+1),|(P i).real S-(Q i).real S|≤e i) :
    |(averageProbabilityLaw P n : Measure X).real S-(averageProbabilityLaw Q n : Measure X).real S|≤
      (((n+1:ℕ):ℝ)⁻¹)*∑ i∈Finset.range (n+1),e i := by
  rw [averageProbabilityLaw_real,averageProbabilityLaw_real,← mul_sub,← Finset.sum_sub_distrib,abs_mul,
    abs_of_nonneg (by positivity : 0≤(((n+1:ℕ):ℝ)⁻¹))]
  exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum h)) (by positivity)

theorem tendstoUniformly_averageProbabilityLaw_sub
    (P Q : ℕ → Measure X) [∀ i,IsProbabilityMeasure (P i)] [∀ i,IsProbabilityMeasure (Q i)]
    (h : TendstoUniformly (fun n S ↦ (P n).real S-(Q n).real S) (fun _ ↦ 0) atTop) :
    TendstoUniformly (fun n S ↦ (averageProbabilityLaw P n : Measure X).real S-
      (averageProbabilityLaw Q n : Measure X).real S) (fun _ ↦ 0) atTop := by
  let D (n : ℕ) := range (fun S : Set X ↦ |(P n).real S-(Q n).real S|)
  let e n := sSup (D n)
  have hNonempty n : (D n).Nonempty := ⟨_,mem_range_self (∅ : Set X)⟩
  have hBdd n : BddAbove (D n) := by
    refine ⟨1,?_⟩
    rintro _ ⟨S,rfl⟩
    have hP : (P n).real S≤1 := (measureReal_mono (subset_univ S)).trans_eq probReal_univ
    have hQ : (Q n).real S≤1 := (measureReal_mono (subset_univ S)).trans_eq probReal_univ
    exact abs_le.mpr ⟨by linarith [measureReal_nonneg (μ:=P n) (s:=S)],
      by linarith [measureReal_nonneg (μ:=Q n) (s:=S)]⟩
  have hUpper n (S : Set X) : |(P n).real S-(Q n).real S|≤e n := le_csSup (hBdd n) (mem_range_self S)
  have hE : Tendsto e atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp h (ε/2) (by positivity)] with n hn
    have h₀ := (abs_nonneg _).trans (hUpper n ∅)
    rw [Real.dist_eq,sub_zero,abs_of_nonneg h₀]
    refine (csSup_le (hNonempty n) ?_).trans_lt (half_lt_self hε)
    rintro _ ⟨S,rfl⟩
    have hS := hn S
    rw [dist_comm,Real.dist_eq,sub_zero] at hS
    exact hS.le
  have hAvg := hE.cesaro.comp (tendsto_add_atTop_nat 1)
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [(tendsto_order.mp hAvg).2 ε hε] with n hn S
  rw [dist_comm,Real.dist_eq,sub_zero]
  exact (abs_averageProbabilityLaw_sub_le P Q e n S (fun i _ ↦ hUpper i S)).trans_lt hn

theorem tendstoUniformly_probabilityLaw_sub_of_singletons_of_tight
    [MeasurableSingletonClass X] (P Q : ℕ → Measure X)
    [∀ i,IsProbabilityMeasure (P i)] [∀ i,IsProbabilityMeasure (Q i)]
    (hQ : ∀ ε>0,∃ K : Finset X,∀ᶠ n in atTop,(Q n).real (K:Set X)ᶜ≤ε)
    (h : ∀ x,Tendsto (fun n ↦ (P n).real {x}-(Q n).real {x}) atTop (𝓝 0)) :
    TendstoUniformly (fun n S ↦ (P n).real S-(Q n).real S) (fun _ ↦ 0) atTop := by
  classical
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  let τ := ε/5
  have hτ : 0<τ := by unfold τ; positivity
  obtain ⟨K,hK⟩ := hQ τ hτ
  have hKm : MeasurableSet (K:Set X) := K.finite_toSet.measurableSet
  let M (n : ℕ) := ∑ x∈K,|(P n).real {x}-(Q n).real {x}|
  have hM : Tendsto M atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero,abs_zero] using tendsto_finsetSum K (fun x _ ↦ (h x).abs)
  have hPart (n : ℕ) (S : Set X) : |(P n).real (S∩K)-(Q n).real (S∩K)|≤M n := by
    let J := K.filter fun x ↦ x∈S
    have hJ : (J:Set X)=S∩(K:Set X) := by ext x; simp [J,and_comm]
    rw [← hJ,← sum_measureReal_singleton (μ:=P n) J,← sum_measureReal_singleton (μ:=Q n) J,
      ← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun x _ _ ↦ abs_nonneg _))
  filter_upwards [hK,(tendsto_order.mp hM).2 τ hτ] with n hKn hMn S
  have hKdiff : |(P n).real K-(Q n).real K|≤M n := by simpa only [univ_inter] using hPart n univ
  have hPTail : (P n).real (K:Set X)ᶜ≤τ+M n := by
    rw [probReal_compl_eq_one_sub hKm] at hKn ⊢
    linarith [(abs_le.mp hKdiff).1]
  have hPS := measureReal_inter_add_sdiff (μ:=P n) (s:=S) hKm
  have hQS := measureReal_inter_add_sdiff (μ:=Q n) (s:=S) hKm
  have hPRem : (P n).real (S\(K:Set X))≤(P n).real (K:Set X)ᶜ :=
    measureReal_mono (fun _ hx ↦ hx.2)
  have hQRem : (Q n).real (S\(K:Set X))≤(Q n).real (K:Set X)ᶜ :=
    measureReal_mono (fun _ hx ↦ hx.2)
  have hPN : 0≤(P n).real (S\(K:Set X)) := measureReal_nonneg
  have hQN : 0≤(Q n).real (S\(K:Set X)) := measureReal_nonneg
  have hD := abs_le.mp (hPart n S)
  rw [dist_comm,Real.dist_eq,sub_zero,abs_lt]
  dsimp only [τ] at *
  exact ⟨by linarith [hD.1],by linarith [hD.2]⟩

theorem ae_tendsto_empiricalObservationLaw_sub_average_apply [MeasurableSingletonClass X]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : ℕ → Ω → X)
    (hY : ∀ i,Measurable (Y i)) (hInd : iIndepFun Y μ) {S : Set X} (hS : MeasurableSet S) :
    ∀ᵐ ω ∂μ,Tendsto (fun n ↦
      (empiricalObservationLaw (fun i ↦ Y i ω) n : Measure X).real S-
        (averageProbabilityLaw (fun i ↦ (observationLaw μ (hY i) : Measure X)) n : Measure X).real S)
      atTop (𝓝 0) := by
  let f := S.indicator (1:X→ℝ)
  have hf : Measurable f := measurable_const.indicator hS
  let g (i : ℕ) (ω : Ω) := f (Y i ω)
  have hg i : Measurable (g i) := hf.comp (hY i)
  have hIn i ω : g i ω∈Icc (0:ℝ) 1 := by
    classical
    by_cases h : Y i ω∈S <;> simp [g,f,h]
  have hMean i : (∫ ω,g i ω ∂μ)= (observationLaw μ (hY i) : Measure X).real S := by
    change (∫ ω,f (Y i ω) ∂μ)=(μ.map (Y i)).real S
    rw [← integral_map (hY i).aemeasurable hf.aestronglyMeasurable]
    exact integral_indicator_one hS
  filter_upwards [ae_tendsto_centeredAverage_of_iIndepFun μ g hg hIn
    (hInd.comp (fun _ ↦ f) (fun _ ↦ hf))] with ω hω
  refine (hω.comp (tendsto_add_atTop_nat 1)).congr' (Eventually.of_forall fun n ↦ ?_)
  change centeredAverage μ g (n+1) ω=
    (empiricalObservationLaw (fun i ↦ Y i ω) n : Measure X).real S-
      (averageProbabilityLaw (fun i ↦ (observationLaw μ (hY i) : Measure X)) n : Measure X).real S
  rw [← integral_indicator_one (μ:=(empiricalObservationLaw (fun i ↦ Y i ω) n : Measure X)) hS,
    integral_empiricalObservationLaw,averageProbabilityLaw_real,centeredAverage,Finset.sum_sub_distrib]
  simp only [← hMean,div_eq_mul_inv]
  ring

theorem ae_tendstoUniformly_empiricalObservationLaw_sub_averageModel
    [Countable X] [MeasurableSingletonClass X]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : ℕ → Ω → X)
    (hY : ∀ i,Measurable (Y i)) (hInd : iIndepFun Y μ)
    (Q : ℕ → Measure X) [∀ i,IsProbabilityMeasure (Q i)]
    (hQ : ∀ ε>0,∃ K : Finset X,∀ i,(Q i).real (K:Set X)ᶜ≤ε)
    (hClose : TendstoUniformly (fun n S ↦ (μ.map (Y n)).real S-(Q n).real S) (fun _ ↦ 0) atTop) :
    ∀ᵐ ω ∂μ,TendstoUniformly (fun n S ↦ (empiricalObservationLaw (fun i ↦ Y i ω) n : Measure X).real S-
      (averageProbabilityLaw Q n : Measure X).real S) (fun _ ↦ 0) atTop := by
  let P i := (observationLaw μ (hY i) : Measure X)
  have hAve := tendstoUniformly_averageProbabilityLaw_sub P Q hClose
  have hQT ε (hε : 0<ε) : ∃ K : Finset X,∀ᶠ n in atTop,
      (averageProbabilityLaw Q n : Measure X).real (K:Set X)ᶜ≤ε := by
    obtain ⟨K,hK⟩ := hQ ε hε
    refine ⟨K,Eventually.of_forall fun n ↦ ?_⟩
    rw [averageProbabilityLaw_real]
    have hn : 0<((n+1:ℕ):ℝ) := by positivity
    exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ ↦ hK i))
      (inv_nonneg.mpr hn.le)).trans_eq (by
        rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← mul_assoc,inv_mul_cancel₀ hn.ne',one_mul])
  filter_upwards [ae_all_iff.mpr (fun x : X ↦ ae_tendsto_empiricalObservationLaw_sub_average_apply μ Y hY hInd
    (measurableSet_singleton x))] with ω hω
  apply tendstoUniformly_probabilityLaw_sub_of_singletons_of_tight _ _ hQT
  intro x
  have h := (hω x).add (hAve.tendsto_at {x})
  rw [zero_add] at h
  refine h.congr' (Eventually.of_forall fun n ↦ ?_)
  dsimp only [P]
  ring

end NHBandPoisson
