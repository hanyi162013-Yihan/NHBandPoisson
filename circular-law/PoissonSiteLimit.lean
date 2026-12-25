module

public import PoissonUniform

/-! Theorem 1.3 with the matrix size as the index. Only admissible
sizes need be considered. The filter may, for example, run through the
multiples of a fixed width or an arbitrary sequence of factorizations.
No hypothesis on the separate growth of the number of blocks is used. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Asymptotics
open scoped ENNReal Topology NNReal

namespace NHBandPoisson

/-- A single aspect-ratio threshold works for all sites and widths,
including widths below every fixed large-width threshold. -/
theorem poisson_uniform_laplace {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1)
    {f : ℂ → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) (hp : ∀ w, 0 ≤ f w)
    {ε : ℝ} (hε : 0<ε) :
    ∃ M : ℕ, 0<M ∧ ∀ W L : ℕ, 1≤W → 1≤L → (M:ℝ)*W ≤ Real.sqrt ((W*L:ℕ):ℝ) →
      ∀ z ∈ bulk δ, |ringSpectralLaplace bulkMeanDensityLimit W L z f -
        unitPlanarPoissonLaplace f| < ε := by
  by_contra! hbad
  choose W L hw hl hsize z hz hfail using fun n : ℕ ↦ hbad (n+1) (Nat.succ_pos n)
  have hratio : Tendsto (fun n ↦ (W n:ℝ)/Real.sqrt ((W n*L n:ℕ):ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ by positivity) ?_ tendsto_one_div_add_atTop_nhds_zero_nat
    intro n
    have h₁ := hw n
    have h₂ := hl n
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
    simpa using hsize n
  have h := Metric.tendstoUniformlyOn_iff.mp
    (poisson_full_range_laplace δ hδ hδ' W L hw hl hratio f hf hc hp) ε hε
  obtain ⟨n,hn⟩ := h.exists
  have hn' := hn (z n) (hz n)
  rw [dist_comm,Real.dist_eq] at hn'
  exact (hfail n).not_gt hn'

variable {ι : Type*} {l : Filter ι} {N W : ι → ℕ} {δ : ℝ}

private theorem poisson_sites_eventually (hN : Tendsto N l atTop)
    (hw : ∀ᶠ i in l, 1 ≤ W i ∧ W i ∣ N i)
    (h : (fun i ↦ (W i : ℝ)) =o[l] (fun i ↦ Real.sqrt (N i : ℝ))) {M : ℕ} (hM : 0 < M) :
    ∀ᶠ i in l, 1 ≤ W i ∧ 1 ≤ N i / W i ∧ W i * (N i / W i) = N i ∧
      (M:ℝ)*W i ≤ Real.sqrt ((W i * (N i / W i) : ℕ):ℝ) := by
  have hr := h.tendsto_div_nhds_zero.eventually_lt_const
    (show (0:ℝ) < 1 / (M:ℝ) by positivity)
  filter_upwards [hN.eventually_ge_atTop 1,hw,hr] with i hNi hwi hi
  have he := Nat.mul_div_cancel' hwi.2
  refine ⟨hwi.1,Nat.div_pos (Nat.le_of_dvd hNi hwi.2) hwi.1,he,?_⟩
  rw [he,mul_comm]
  rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul] at hi
  exact hi.le

/-- Literal real supremum of the errors in the Laplace functional. -/
theorem poisson_laplace_site_sup (hδ : 0 < δ) (hδ' : δ < 1)
    (hN : Tendsto N l atTop) (hw : ∀ᶠ i in l, 1 ≤ W i ∧ W i ∣ N i)
    (h : (fun i ↦ (W i : ℝ)) =o[l] (fun i ↦ Real.sqrt (N i : ℝ)))
    {f : ℂ → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) (hp : ∀ w, 0 ≤ f w) :
    Tendsto (fun i ↦ ⨆ z : bulk δ,
      |ringSpectralLaplace bulkMeanDensityLimit (W i) (N i / W i) z f -
        unitPlanarPoissonLaplace f|) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨M,hM,hb⟩ := poisson_uniform_laplace hδ hδ' hf hc hp (half_pos hε)
  filter_upwards [poisson_sites_eventually hN hw h hM] with i hi
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (Real.iSup_nonneg fun z ↦ abs_nonneg _)]
  exact lt_of_le_of_lt (Real.iSup_le
    (fun z ↦ (hb _ _ hi.1 hi.2.1 hi.2.2.2 z z.prop).le) (half_pos hε).le) (half_lt_self hε)

/-- Both normalizations in Theorem 1.3 for an arbitrary net of admissible
site numbers. Only an eventual bulk condition is imposed on the centers. -/
theorem poisson_process_site_limit (hδ : 0 < δ) (hδ' : δ < 1)
    (hN : Tendsto N l atTop) (hw : ∀ᶠ i in l, 1 ≤ W i ∧ W i ∣ N i)
    (h : (fun i ↦ (W i : ℝ)) =o[l] (fun i ↦ Real.sqrt (N i : ℝ)))
    {z : ι → ℂ} (hz : ∀ᶠ i in l, z i ∈ bulk δ) :
    Tendsto (fun i ↦ scaledBandSpectralPointProcessLaw (matrixLaw (W i) (N i / W i))
      (Real.sqrt ((N i:ℝ)*bulkMeanDensityLimit (W i) (z i))) (z i)) l (𝓝 unitPlanarPoissonLaw) ∧
    (Tendsto W l atTop → Tendsto (fun i ↦ scaledBandSpectralPointProcessLaw
      (matrixLaw (W i) (N i / W i)) (Real.sqrt (N i:ℝ)) (z i)) l (𝓝 piInversePlanarPoissonLaw)) := by
  constructor
  · apply tendsto_def.mpr
    intro U hU
    obtain ⟨M,hM,hb⟩ := poisson_uniform_process hδ hδ' hU univ_mem
    refine Filter.mem_of_superset ((poisson_sites_eventually hN hw h hM).and hz) ?_
    rintro i ⟨hi,hz'⟩
    have hs := (hb _ _ hi.1 hi.2.1 hi.2.2.2 _ hz').1
    rw [ringSpectralPointProcessLaw,hi.2.2.1] at hs
    exact hs
  · intro hg
    apply tendsto_def.mpr
    intro U hU
    obtain ⟨M,hM,hb⟩ := poisson_uniform_process hδ hδ' univ_mem hU
    refine Filter.mem_of_superset
      (((poisson_sites_eventually hN hw h hM).and hz).and (hg.eventually_ge_atTop M)) ?_
    rintro i ⟨⟨hi,hz'⟩,hi'⟩
    have hs := (hb _ _ hi.1 hi.2.1 hi.2.2.2 _ hz').2 hi'
    rw [hi.2.2.1] at hs
    exact hs

variable {I : Type} [Fintype I]

/-- The supremum controls both the transport distance of count vectors
and the absolute probability error for all count events. -/
def poissonSiteCountError (δ : ℝ) (N W : ℕ) (B : I → Set ℂ) (r : ℂ → ℝ)
    (c : ℝ) : ℝ≥0∞ :=
  ⨆ z : bulk δ,
    let μ := scaledBandWindowCountVectorLaw (matrixLaw W (N/W)) (r z) z B
    let ν : Measure (I → ℕ) := Measure.pi (fun i ↦ poissonMeasure
      (c.toNNReal * (volume (B i)).toNNReal))
    max (countWassersteinOne μ ν) (countTotalVariation μ ν)

theorem poisson_counts_site_sup (hδ : 0 < δ) (hδ' : δ < 1)
    (hN : Tendsto N l atTop) (hw : ∀ᶠ i in l, 1 ≤ W i ∧ W i ∣ N i)
    (h : (fun i ↦ (W i : ℝ)) =o[l] (fun i ↦ Real.sqrt (N i : ℝ)))
    {B : I → Set ℂ} (hB : ∀ i,MeasurableSet (B i)) (hb : ∀ i,Bornology.IsBounded (B i))
    (hNull : ∀ i, volume (frontier (B i)) = 0)
    (hDis : ∀ i j, i ≠ j → volume (B i ∩ B j) = 0) :
    Tendsto (fun i ↦ poissonSiteCountError δ (N i) (W i) B
      (fun z ↦ Real.sqrt ((N i:ℝ)*bulkMeanDensityLimit (W i) z)) 1) l (𝓝 0) ∧
    (Tendsto W l atTop → Tendsto (fun i ↦ poissonSiteCountError δ (N i) (W i) B
      (fun _ ↦ Real.sqrt (N i:ℝ)) Real.pi⁻¹) l (𝓝 0)) := by
  constructor
  · refine ENNReal.tendsto_nhds_zero.mpr fun ε hε ↦ ?_
    obtain ⟨r,_,hr,hr'⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
    obtain ⟨M,hM,hu⟩ := poisson_uniform_counts hδ hδ' hB hb hNull hDis
      (ENNReal.ofReal_pos.mp hr)
    filter_upwards [poisson_sites_eventually hN hw h hM] with i hi
    apply iSup_le
    intro z
    have hs := (hu _ _ hi.1 hi.2.1 hi.2.2.2 z z.prop).1
    rw [hi.2.2.1] at hs
    simpa only [Real.toNNReal_one,one_mul] using
      (max_le (hs.1.le.trans hr'.le) (hs.2.le.trans hr'.le))
  · intro hg
    refine ENNReal.tendsto_nhds_zero.mpr fun ε hε ↦ ?_
    obtain ⟨r,_,hr,hr'⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
    obtain ⟨M,hM,hu⟩ := poisson_uniform_counts hδ hδ' hB hb hNull hDis
      (ENNReal.ofReal_pos.mp hr)
    filter_upwards [poisson_sites_eventually hN hw h hM,hg.eventually_ge_atTop M] with i hi hi'
    apply iSup_le
    intro z
    have hs := (hu _ _ hi.1 hi.2.1 hi.2.2.2 z z.prop).2 hi'
    rw [hi.2.2.1] at hs
    exact max_le (hs.1.le.trans hr'.le) (hs.2.le.trans hr'.le)

end NHBandPoisson

