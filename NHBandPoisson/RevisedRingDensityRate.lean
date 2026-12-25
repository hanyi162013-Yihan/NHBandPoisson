module

public import NHBandPoisson.RevisedRingComparison
public import NHBandPoisson.FixedWidthBulkDensity

/-! The infinite-volume estimate (1.2) and its finite periodic version.
The latter is uniform over all block counts at least the bandwidth.
It also yields uniform finite-volume approximation when the bandwidth
can oscillate between bounded and growing values. -/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace NHBandPoisson

variable {δ : ℝ}

/-- The rate in (1.2) for the limiting density. -/
theorem expandedBulkDensityRate : ExpandedBulkDensityRate bulkMeanDensityLimit :=
  expandedBulkDensityRate_of_column RevisedRing.ringColumnComparison

/-- The quantitative bound is independent of the choice of representative
of the infinite-volume mean density. -/
theorem expandedBulkDensityRate_of_isBulkMeanDensity {ν : ℕ → ℂ → ℝ} (hν : IsBulkMeanDensity ν) :
    ExpandedBulkDensityRate ν := by
  intro δ hδ hδ'
  obtain ⟨C,hC,h⟩ := expandedBulkDensityRate δ hδ hδ'
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with W hW hw z hz
  have he := tendsto_nhds_unique ((hν W hw δ hδ hδ').tendsto_at hz)
    ((isBulkMeanDensity_bulkMeanDensityLimit W hw δ hδ hδ').tendsto_at hz)
  rw [he]
  exact hW z hz

/-- A common constant works for (1.2) and every periodic volume n ≥ W. -/
theorem expandedRing_uniform_rate (hδ : 0<δ) (hδ' : δ<1) :
    ∃ C>0, ∀ᶠ W : ℕ in atTop, ∀ z∈bulk δ,
      |Real.pi * bulkMeanDensityLimit W z - 1| ≤
        C*((W:ℝ)^(-(1/2:ℝ)) * Real.log (2*(W:ℝ))^(5/2:ℝ)) ∧
      ∀ n : ℕ, W≤n → |Real.pi*(finiteRingDensity W n z).toReal - 1| ≤
        C*((W:ℝ)^(-(1/2:ℝ)) * Real.log (2*(W:ℝ))^(5/2:ℝ)) := by
  obtain ⟨D,hD,h⟩ := columnRing_uniform_rate RevisedRing.ringColumnComparison hδ hδ'
  refine ⟨Real.pi * D,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with W hW hw z hz
  have hpi (u : ℝ) (hu : |u-Real.pi⁻¹| ≤ D*columnDensityRate W) :
      |Real.pi*u - 1| ≤ Real.pi*D*((W:ℝ)^(-(1/2:ℝ)) * Real.log (2*(W:ℝ))^(5/2:ℝ)) := by
    rw [← columnDensityRate_eq hw,mul_assoc,← mul_inv_cancel₀ Real.pi_pos.ne',← mul_sub,
      abs_mul,abs_of_pos Real.pi_pos]
    exact mul_le_mul_of_nonneg_left hu Real.pi_pos.le
  exact ⟨hpi _ (hW z hz).1,fun n hn ↦ hpi _ ((hW z hz).2 n hn)⟩

/-- The large-width estimates cover every periodic length at least W. -/
theorem expandedRing_uniform_lower (hδ : 0<δ) (hδ' : δ<1) :
    ∃ c>0, ∀ W : ℕ, 1≤W → ∀ n : ℕ, 4≤n → W≤n → ∀ z∈bulk δ,
      c≤(finiteRingDensity W n z).toReal := by
  obtain ⟨D,hD,hr⟩ := columnRing_uniform_rate RevisedRing.ringColumnComparison hδ hδ'
  have ht : Tendsto (fun W ↦ D*columnDensityRate W) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_columnDensityRate.const_mul D
  obtain ⟨M,hM⟩ := eventually_atTop.mp
    (hr.and (ht.eventually (gt_mem_nhds (by positivity : 0 < Real.pi⁻¹ / 2))))
  have hfinite (N : ℕ) : ∃ c>0, ∀ W : ℕ, 1≤W → W<N → ∀ n : ℕ, 4≤n → ∀ z∈bulk δ,
      c≤(finiteRingDensity W n z).toReal := by
    induction N with
    | zero => exact ⟨1,zero_lt_one,fun _ _ h ↦ by omega⟩
    | succ N ih =>
      obtain ⟨c,hc,h⟩ := ih
      by_cases hn : 0<N
      · obtain ⟨d,hd,hl⟩ := exists_finiteRingDensity_lower_fixedWidth N hn hδ hδ'
        refine ⟨min c d,lt_min hc hd,?_⟩
        intro W hw hw' n h₄ z hz
        rcases (Nat.le_of_lt_succ hw').eq_or_lt with rfl|hlt
        · exact (min_le_right _ _).trans (hl _ h₄ z hz)
        · exact (min_le_left _ _).trans (h W hw hlt n h₄ z hz)
      · exact ⟨1,zero_lt_one,fun _ _ _ ↦ by omega⟩
  obtain ⟨c,hc,hl⟩ := hfinite M
  refine ⟨min c (Real.pi⁻¹ / 2),lt_min hc (by positivity),?_⟩
  intro W hw n h₄ hn z hz
  rcases lt_or_ge W M with hW|hW
  · exact (min_le_left _ _).trans (hl W hw hW n h₄ z hz)
  · have h := ((hM W hW).1 z hz).2 n hn
    exact (min_le_right _ _).trans (by linarith only [(abs_le.mp h).1,(hM W hW).2])

theorem expandedBulkDensity_lower (hδ : 0<δ) (hδ' : δ<1) :
    ∃ c>0, ∀ W : ℕ, 1≤W → ∀ z∈bulk δ, c≤bulkMeanDensityLimit W z := by
  obtain ⟨c,hc,h⟩ := expandedRing_uniform_lower hδ hδ'
  refine ⟨c,hc,?_⟩
  intro W hw z hz
  apply ge_of_tendsto ((isBulkMeanDensity_bulkMeanDensityLimit W hw δ hδ hδ').tendsto_at hz)
  filter_upwards [eventually_ge_atTop 4,eventually_ge_atTop W] with n h₄ hn
  exact h W hw n h₄ hn z hz

theorem expandedBulkDensity_tendstoUniformlyOn (hδ : 0<δ) (hδ' : δ<1) :
    TendstoUniformlyOn bulkMeanDensityLimit (fun _ ↦ Real.pi⁻¹) atTop (bulk δ) := by
  obtain ⟨D,_,hr⟩ := columnRing_uniform_rate RevisedRing.ringColumnComparison hδ hδ'
  have ht : Tendsto (fun W ↦ D*columnDensityRate W) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_columnDensityRate.const_mul D
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [hr,ht.eventually (gt_mem_nhds hε)] with W hW he z hz
  rw [dist_comm,Real.dist_eq]
  exact ((hW z hz).1).trans_lt he

theorem expandedRing_tendstoUniformlyOn (hδ : 0<δ) (hδ' : δ<1)
    {ι : Type*} {l : Filter ι} {W n : ι → ℕ}
    (hw : Tendsto W l atTop) (hn : ∀ᶠ i in l, W i ≤ n i) :
    TendstoUniformlyOn (fun i z ↦ (finiteRingDensity (W i) (n i) z).toReal)
      (fun _ ↦ Real.pi⁻¹) l (bulk δ) := by
  obtain ⟨D,_,hr⟩ := columnRing_uniform_rate RevisedRing.ringColumnComparison hδ hδ'
  have ht : Tendsto (fun W ↦ D*columnDensityRate W) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_columnDensityRate.const_mul D
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [hw.eventually hr,hn,(ht.comp hw).eventually (gt_mem_nhds hε)] with i hi hn he z hz
  rw [dist_comm,Real.dist_eq]
  exact ((hi z hz).2 _ hn).trans_lt he

/-- Approximation by the density at the actual bandwidth, simultaneously
for all widths from one up to the number of blocks. -/
theorem expandedRing_uniform_approximation (hδ : 0<δ) (hδ' : δ<1) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ W : ℕ, 1≤W → W≤n → ∀ z∈bulk δ,
      |(finiteRingDensity W n z).toReal - bulkMeanDensityLimit W z| < ε := by
  obtain ⟨D,_,hr⟩ := columnRing_uniform_rate RevisedRing.ringColumnComparison hδ hδ'
  have ht : Tendsto (fun W ↦ 2*D*columnDensityRate W) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_columnDensityRate.const_mul (2*D)
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hr.and (ht.eventually (gt_mem_nhds hε)))
  have hs (W : ℕ) : ∀ᶠ n in atTop, 1≤W → ∀ z∈bulk δ,
      |(finiteRingDensity W n z).toReal - bulkMeanDensityLimit W z| < ε := by
    by_cases hw : 1≤W
    · filter_upwards [(Metric.tendstoUniformlyOn_iff.mp
        (isBulkMeanDensity_bulkMeanDensityLimit W hw δ hδ hδ')) ε hε] with n hn _ z hz
      simpa only [Real.dist_eq,abs_sub_comm] using hn z hz
    · exact Eventually.of_forall fun _ hw' ↦ (hw hw').elim
  filter_upwards [(eventually_all_finset (Finset.range M)).mpr (fun W _ ↦ hs W)]
    with n hn W hw hW z hz
  rcases lt_or_ge W M with h|h
  · exact hn W (Finset.mem_range.mpr h) hw z hz
  · obtain ⟨hν,hf⟩ := (hM W h).1 z hz
    have ht' : 2*D*columnDensityRate W < ε := (hM W h).2
    refine (abs_sub_le _ Real.pi⁻¹ _).trans_lt ?_
    rw [abs_sub_comm Real.pi⁻¹]
    linarith only [hν,hf n hW,ht']

theorem poissonColumnOnePoint_ring : PoissonColumnOnePoint finiteRingDensity :=
  poissonColumnOnePoint_ring_of_comparison RevisedRing.ringColumnComparison

theorem poissonNearOnePoint : PoissonNearOnePoint :=
  poissonNearOnePoint_of_column poissonColumnOnePoint_ring

end NHBandPoisson
