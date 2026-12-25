module

public import NHBandPoisson.RingDensityComparison
public import NHBandPoisson.PoissonStatement
public import Mathlib.Topology.UniformSpace.UniformApproximation

/-! The mean density has the uniform bulk limit and exponential finite
size error of Lemma 4.3. -/

@[expose] public section

open Filter
open scoped Topology

namespace NHBandPoisson

noncomputable def bulkMeanDensityLimit (W : ℕ) (z : ℂ) : ℝ :=
  limUnder atTop (fun ℓ ↦ (finiteRingDensity W ℓ z).toReal)

private theorem tendsto_exponential_box_rate {W : ℕ} (hW : 0<W) (C : ℝ) {c : ℝ} (hc : 0<c) :
    Tendsto (fun ℓ : ℕ ↦ C*(W:ℝ)^636*Real.exp (-c*(ℓ:ℝ)/W)) atTop (𝓝 0) := by
  have h : Tendsto (fun ℓ : ℕ ↦ (c/(W:ℝ))*(ℓ:ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop
  have h' := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h)
  have he (ℓ : ℕ) : -c*(ℓ:ℝ)/W = -((c/(W:ℝ))*(ℓ:ℝ)) := by ring
  simpa only [Function.comp_apply,he,mul_zero] using h'.const_mul (C*(W:ℝ)^636)

theorem exists_bulkMeanDensityLimit_rate {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) :
    ∃ C>0, ∃ c>0, ∀ W : ℕ, 0<W → ∀ ℓ : ℕ, 6≤ℓ → ∀ z∈bulk δ,
      |(finiteRingDensity W ℓ z).toReal-bulkMeanDensityLimit W z|≤
        C*(W:ℝ)^636*Real.exp (-c*(ℓ:ℝ)/W) := by
  obtain ⟨C,hC,c,hc,hCmp⟩ := exists_finiteRingDensity_comparison hδ hδ'
  refine ⟨C,hC,c,hc,?_⟩
  intro W hW ℓ hℓ z hz
  let u (L : ℕ) := (finiteRingDensity W L z).toReal
  have hCa : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.mp
      ((tendsto_exponential_box_rate hW C hc).eventually (gt_mem_nhds hε))
    refine ⟨max N 6,fun L hL M hM ↦ ?_⟩
    have hNL := (le_max_left N 6).trans hL
    have hNM := (le_max_left N 6).trans hM
    have h6L := (le_max_right N 6).trans hL
    have h6M := (le_max_right N 6).trans hM
    rw [Real.dist_eq]
    obtain h | h := le_total L M
    · exact (hCmp W hW L M h6L h z hz).trans_lt (hN L hNL)
    · rw [abs_sub_comm]
      exact (hCmp W hW M L h6M h z hz).trans_lt (hN M hNM)
  have hLim : Tendsto u atTop (𝓝 (bulkMeanDensityLimit W z)) :=
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hCa)
  have hDiff : Tendsto (fun L ↦ |u ℓ-u L|) atTop (𝓝 |u ℓ-bulkMeanDensityLimit W z|) :=
    continuous_abs.continuousAt.tendsto.comp (tendsto_const_nhds.sub hLim)
  apply le_of_tendsto hDiff
  filter_upwards [eventually_ge_atTop ℓ] with L hL
  exact hCmp W hW ℓ L hℓ hL z hz

/-- The uniform bulk convergence in the mean density part of Theorem 1.4. -/
theorem isBulkMeanDensity_bulkMeanDensityLimit : IsBulkMeanDensity bulkMeanDensityLimit := by
  intro W hW δ hδ hδ'
  obtain ⟨C,hC,c,hc,hRate⟩ := exists_bulkMeanDensityLimit_rate hδ hδ'
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(tendsto_exponential_box_rate hW C hc).eventually (gt_mem_nhds hε),eventually_ge_atTop 6]
    with ℓ hℓ h6 z hz
  rw [Real.dist_eq,abs_sub_comm]
  exact (hRate W hW ℓ h6 z hz).trans_lt hℓ

theorem continuousOn_bulkMeanDensityLimit {W : ℕ} (hW : 0<W) {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) :
    ContinuousOn (bulkMeanDensityLimit W) (bulk δ) := by
  apply (isBulkMeanDensity_bulkMeanDensityLimit W hW δ hδ hδ').continuousOn
  apply Filter.Eventually.frequently
  filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
  exact (continuous_finiteRingDensity_toReal hW hℓ).continuousOn

end NHBandPoisson
