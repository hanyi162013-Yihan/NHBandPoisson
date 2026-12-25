module

public import Mathlib.Probability.CDF
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Topology.MetricSpace.UniformConvergence

/-! Weak convergence to an atomless real law gives uniform
convergence of its distribution and exceedance probabilities. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

theorem tendstoUniformlyOn_of_monotone_of_pointwise {ι : Type*} {l : Filter ι}
    {F : ι → ℝ → ℝ} {f : ℝ → ℝ} (hF : ∀ n, Monotone (F n)) (hf : Continuous f)
    (h : ∀ x, Tendsto (fun n ↦ F n x) l (𝓝 (f x))) {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn F f l K := by
  classical
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hε' : 0 < ε/3 := by positivity
  choose δ hδ hMod using fun x : ℝ ↦ (Metric.continuousAt_iff.mp hf.continuousAt) (ε/3) hε'
  let L (x : ℝ) := x-δ x/2
  let R (x : ℝ) := x+δ x/2
  let U (x : ℝ) := Ioo (L x) (R x)
  have hSub : K ⊆ ⋃ x, U x := fun x _ ↦ mem_iUnion.mpr ⟨x,by
    change L x < x ∧ x < R x
    dsimp [L,R]
    constructor <;> linarith [hδ x]⟩
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover U (fun _ ↦ isOpen_Ioo) hSub
  have hPoint : ∀ᶠ n in l, ∀ j : s,
      dist (F n (L j)) (f (L j)) < ε/3 ∧ dist (F n (R j)) (f (R j)) < ε/3 :=
    eventually_all.mpr fun j ↦
      ((Metric.tendsto_nhds.mp (h (L j))) (ε/3) hε').and
        ((Metric.tendsto_nhds.mp (h (R j))) (ε/3) hε')
  filter_upwards [hPoint] with n hn y hy
  obtain ⟨x,hxs,hyx⟩ := mem_iUnion₂.mp (hs hy)
  have hLR : L x < y ∧ y < R x := hyx
  have hML : dist (f (L x)) (f x) < ε/3 := hMod x (by
    rw [Real.dist_eq,abs_lt]
    dsimp [L]
    constructor <;> linarith [hδ x])
  have hMR : dist (f (R x)) (f x) < ε/3 := hMod x (by
    rw [Real.dist_eq,abs_lt]
    dsimp [R]
    constructor <;> linarith [hδ x])
  have hMY : dist (f y) (f x) < ε/3 := hMod x (by
    rw [Real.dist_eq,abs_lt]
    dsimp [L,R] at hLR
    constructor <;> linarith [hLR.1,hLR.2,hδ x])
  obtain ⟨hFL,hFR⟩ := hn ⟨x,hxs⟩
  have hL := hF n hLR.1.le
  have hR := hF n hLR.2.le
  simp only [Real.dist_eq,abs_lt] at hML hMR hMY hFL hFR ⊢
  exact ⟨by linarith [hML.1,hMY.2,hFL.1],by linarith [hMR.2,hMY.1,hFR.2]⟩

theorem continuous_cdf_of_singletons_null (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h : ∀ x, μ {x} = 0) : Continuous (cdf μ) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hL : leftLim (cdf μ) x = cdf μ x := by
    have h0 := (cdf μ).measure_singleton x
    rw [measure_cdf,h] at h0
    have hle : leftLim (cdf μ) x ≤ cdf μ x := (monotone_cdf μ).leftLim_le le_rfl
    exact le_antisymm hle (sub_nonpos.mp (ENNReal.ofReal_eq_zero.mp h0.symm))
  rw [(monotone_cdf μ).continuousAt_iff_leftLim_eq_rightLim,hL]
  exact ((cdf μ).rightLim_eq x).symm

theorem tendstoUniformly_cdf_of_pointwise_of_singletons_null {ι : Type*} {l : Filter ι}
    {P : ι → ProbabilityMeasure ℝ} {Q : ProbabilityMeasure ℝ}
    (h : ∀ t : ℝ, Tendsto (fun n ↦ cdf (P n : Measure ℝ) t) l (𝓝 (cdf (Q : Measure ℝ) t)))
    (hNull : ∀ t, (Q : Measure ℝ) {t} = 0) :
    TendstoUniformly (fun n t ↦ cdf (P n : Measure ℝ) t) (cdf (Q : Measure ℝ)) l := by
  let F (n : ι) (t : ℝ) := cdf (P n : Measure ℝ) t
  let f := cdf (Q : Measure ℝ)
  have hF (n : ι) : Monotone (F n) := monotone_cdf _
  have hf : Continuous f := continuous_cdf_of_singletons_null _ hNull
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  have hε' : 0 < ε/2 := half_pos hε
  obtain ⟨a,ha,haF⟩ := ((eventually_le_atBot (0:ℝ)).and
    ((tendsto_order.mp (tendsto_cdf_atBot (Q:Measure ℝ))).2 _ hε')).exists
  obtain ⟨b,hb,hbF⟩ := ((eventually_ge_atTop (0:ℝ)).and
    ((tendsto_order.mp (tendsto_cdf_atTop (Q:Measure ℝ))).1 (1-ε/2) (by linarith))).exists
  have ha' : ∀ᶠ n in l, F n a < ε := (tendsto_order.mp (h a)).2 _ (haF.trans (half_lt_self hε))
  have hb' : ∀ᶠ n in l, 1-ε < F n b := (tendsto_order.mp (h b)).1 _ (by linarith)
  have hC := Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_of_monotone_of_pointwise hF hf h (isCompact_Icc (a:=a) (b:=b))) ε hε
  filter_upwards [hC,ha',hb'] with n hn hnL hnR x
  change dist (f x) (F n x) < ε
  by_cases hx : x ∈ Icc a b
  · exact hn x hx
  · rcases lt_or_ge x a with hxL | hxL
    · have h₁ : F n x < ε := (hF n hxL.le).trans_lt hnL
      have h₂ : f x < ε := ((monotone_cdf _) hxL.le).trans_lt (haF.trans (half_lt_self hε))
      rw [Real.dist_eq,abs_lt]
      have hp : 0 ≤ F n x := cdf_nonneg _ _
      have hq : 0 ≤ f x := cdf_nonneg _ _
      exact ⟨by linarith,by linarith⟩
    · have hxR : b < x := lt_of_not_ge fun hxb ↦ hx ⟨hxL,hxb⟩
      have h₁ : 1-ε < F n x := hnR.trans_le (hF n hxR.le)
      have h₂ : 1-ε < f x := (show 1-ε < f b by linarith).trans_le ((monotone_cdf _) hxR.le)
      rw [Real.dist_eq,abs_lt]
      have hp : F n x ≤ 1 := cdf_le_one _ _
      have hq : f x ≤ 1 := cdf_le_one _ _
      exact ⟨by linarith,by linarith⟩

theorem tendstoUniformly_cdf_of_tendsto_of_singletons_null {ι : Type*} {l : Filter ι}
    {P : ι → ProbabilityMeasure ℝ} {Q : ProbabilityMeasure ℝ}
    (hWeak : Tendsto P l (𝓝 Q)) (hNull : ∀ t, (Q:Measure ℝ) {t} = 0) :
    TendstoUniformly (fun n t ↦ cdf (P n:Measure ℝ) t) (cdf (Q:Measure ℝ)) l := by
  let F (n : ι) (t : ℝ) := cdf (P n:Measure ℝ) t
  let f := cdf (Q:Measure ℝ)
  have h (t : ℝ) : Tendsto (fun n ↦ F n t) l (𝓝 (f t)) := by
    have hB : (Q:Measure ℝ) (frontier (Iic t)) = 0 := by rw [frontier_Iic,hNull]
    have h' := (ENNReal.tendsto_toReal (measure_ne_top (Q:Measure ℝ) (Iic t))).comp
      (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hWeak hB)
    simpa only [F,f,cdf_eq_real,measureReal_def,Function.comp_def] using h'
  exact tendstoUniformly_cdf_of_pointwise_of_singletons_null h hNull

private theorem measureReal_Ioi_eq_one_sub_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    μ.real (Ioi t) = 1-cdf μ t := by
  have hC := measureReal_add_measureReal_compl (μ:=μ) (measurableSet_Iic (a:=t))
  rw [compl_Iic,probReal_univ] at hC
  rw [cdf_eq_real]
  linarith

theorem tendstoUniformly_measureReal_Ioi_of_pointwise_of_singletons_null
    {ι : Type*} {l : Filter ι} {P : ι → ProbabilityMeasure ℝ} {Q : ProbabilityMeasure ℝ}
    (hTail : ∀ t : ℝ, Tendsto (fun n ↦ (P n : Measure ℝ).real (Ioi t)) l (𝓝 ((Q : Measure ℝ).real (Ioi t))))
    (hNull : ∀ t, (Q : Measure ℝ) {t} = 0) :
    TendstoUniformly (fun n t ↦ (P n : Measure ℝ).real (Ioi t))
      (fun t ↦ (Q : Measure ℝ).real (Ioi t)) l := by
  have h (t : ℝ) : Tendsto (fun n ↦ cdf (P n : Measure ℝ) t) l (𝓝 (cdf (Q : Measure ℝ) t)) := by
    simpa only [measureReal_Ioi_eq_one_sub_cdf,sub_sub_cancel] using (hTail t).const_sub 1
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp (tendstoUniformly_cdf_of_pointwise_of_singletons_null h hNull) ε hε]
    with n hn t
  rw [measureReal_Ioi_eq_one_sub_cdf,measureReal_Ioi_eq_one_sub_cdf,Real.dist_eq]
  have hh := hn t
  rw [Real.dist_eq] at hh
  simpa only [sub_sub_sub_cancel_left,abs_sub_comm] using hh

theorem tendstoUniformly_measureReal_Ioi_of_tendsto_of_singletons_null {ι : Type*} {l : Filter ι}
    {P : ι → ProbabilityMeasure ℝ} {Q : ProbabilityMeasure ℝ}
    (hWeak : Tendsto P l (𝓝 Q)) (hNull : ∀ t, (Q:Measure ℝ) {t} = 0) :
    TendstoUniformly (fun n t ↦ (P n:Measure ℝ).real (Ioi t))
      (fun t ↦ (Q:Measure ℝ).real (Ioi t)) l := by
  have h := Metric.tendstoUniformly_iff.mp (tendstoUniformly_cdf_of_tendsto_of_singletons_null hWeak hNull)
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [h ε hε] with n hn t
  rw [measureReal_Ioi_eq_one_sub_cdf,measureReal_Ioi_eq_one_sub_cdf,Real.dist_eq]
  have hh := hn t
  rw [Real.dist_eq] at hh
  simpa only [sub_sub_sub_cancel_left,abs_sub_comm] using hh

end NHBandPoisson
