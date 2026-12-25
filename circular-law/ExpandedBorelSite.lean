module

public import ExpandedBorelCounts
public import ExpandedBorelLaplace

/-! Theorem 1.3 without boundary regularity, indexed by the total
number of sites. Admissible sizes may run through any filter. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Metric Set Asymptotics
open scoped ENNReal Topology NNReal

namespace NHBandPoisson

open PlanarPoissonSample

variable {I : Type} [Fintype I] {δ : ℝ}

variable {ι : Type*} {l : Filter ι} {N W : ι → ℕ}

def expandedBorelCountError (δ : ℝ) (N W : ℕ) (B : I → Set ℂ)
    (r : ℂ → ℝ) (p : ℝ) : ℝ≥0∞ :=
  ⨆ z : bulk δ,
    let μ := scaledBandWindowCountVectorLaw (matrixLaw W (N/W)) (r z) z B
    let ν := expandedPoissonRegionLaw p B
    max (countWassersteinOne μ ν) (countTotalVariation μ ν)

private theorem expanded_borel_count_site_limit (hN : Tendsto N l atTop)
    (hw : ∀ᶠ i in l, 1 ≤ W i ∧ W i ∣ N i)
    (h : (fun i ↦ (W i : ℝ)) =o[l] (fun i ↦ Real.sqrt (N i : ℝ)))
    {G : Prop} (hg : G → Tendsto W l atTop)
    {B : I → Set ℂ} {r : ℕ → ℕ → ℂ → ℝ} {p : ℝ}
    (hs : ∀ w m : ℕ → ℕ, (∀ n, 1 ≤ w n) → (∀ n, 1 ≤ m n) →
      Tendsto (fun n ↦ (w n:ℝ) / Real.sqrt ((w n*m n:ℕ):ℝ)) atTop (𝓝 0) →
      (G → Tendsto w atTop atTop) → ∀ z : ℕ → ℂ, (∀ n, z n ∈ bulk δ) →
      Tendsto (fun n ↦ countWassersteinOne
        (scaledBandWindowCountVectorLaw (matrixLaw (w n) (m n))
          (r (w n) (w n*m n) (z n)) (z n) B) (expandedPoissonRegionLaw p B)) atTop (𝓝 0)) :
    Tendsto (fun i ↦ expandedBorelCountError δ (N i) (W i) B (r (W i) (N i)) p) l (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε ↦ ?_
  let E (w n : ℕ) (z : ℂ) := countWassersteinOne
    (scaledBandWindowCountVectorLaw (matrixLaw w (n/w)) (r w n z) z B) (expandedPoissonRegionLaw p B)
  have he : ∀ᶠ i in l, ∀ z ∈ bulk δ, E (W i) (N i) z < ε := by
    refine expanded_poisson_site_lift hN hw h hg (P:=fun w n z ↦ E w n z < ε) ?_
    intro w m hw' hm hr hg' z hz
    filter_upwards [(hs w m hw' hm hr hg' z hz).eventually_lt_const hε] with n hn
    unfold E
    rw [Nat.mul_div_cancel_left _ (hw' n)]
    exact hn
  filter_upwards [he] with i hi
  exact iSup_le fun z ↦ max_le (hi z z.prop).le
    ((countTotalVariation_le_wasserstein _ _).trans (hi z z.prop).le)

/-- Both normalizations and both distances, with a supremum over all
bulk centers and arbitrary intersections between the windows. -/
theorem expanded_borel_counts_site_sup (hδ : 0 < δ) (hδ' : δ < 1)
    (hN : Tendsto N l atTop) (hw : ∀ᶠ i in l, 1 ≤ W i ∧ W i ∣ N i)
    (h : (fun i ↦ (W i : ℝ)) =o[l] (fun i ↦ Real.sqrt (N i : ℝ)))
    {B : I → Set ℂ} (hB : ∀ i, MeasurableSet (B i)) (hb : ∀ i, Bornology.IsBounded (B i)) :
    Tendsto (fun i ↦ expandedBorelCountError δ (N i) (W i) B
      (fun z ↦ Real.sqrt ((N i:ℝ)*bulkMeanDensityLimit (W i) z)) 1) l (𝓝 0) ∧
    (Tendsto W l atTop → Tendsto (fun i ↦ expandedBorelCountError δ (N i) (W i) B
      (fun _ ↦ Real.sqrt (N i:ℝ)) Real.pi⁻¹) l (𝓝 0)) := by
  constructor
  · exact expanded_borel_count_site_limit hN hw h (G:=False) False.elim
      (r:=fun w n z ↦ Real.sqrt ((n:ℝ)*bulkMeanDensityLimit w z)) fun w m hw' hm hr _ z hz ↦
      (expanded_partition_borel_counts hδ hδ' hw' hm hr hz hB hb).1
  · intro hg
    exact expanded_borel_count_site_limit hN hw h (G:=True) (fun _ ↦ hg)
      (r:=fun _ n _ ↦ Real.sqrt (n:ℝ)) fun w m hw' hm hr hg' z hz ↦
      (expanded_partition_borel_counts hδ hδ' hw' hm hr hz hB hb).2 (hg' trivial)

/-- Measurable nonnegative tests with bounded support. Heights may be
arbitrarily large on the support. -/
theorem expanded_borel_laplace_site_sup (hδ : 0 < δ) (hδ' : δ < 1)
    (hN : Tendsto N l atTop) (hw : ∀ᶠ i in l, 1 ≤ W i ∧ W i ∣ N i)
    (h : (fun i ↦ (W i : ℝ)) =o[l] (fun i ↦ Real.sqrt (N i : ℝ)))
    {f : ℂ → ℝ} (hf : Measurable f) (hb : Bornology.IsBounded (Function.support f))
    (hp : ∀ w, 0 ≤ f w) :
    Tendsto (fun i ↦ ⨆ z : bulk δ,
      |ringSpectralLaplace bulkMeanDensityLimit (W i) (N i/W i) z f - unitPlanarPoissonLaplace f|)
      l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let E (w n : ℕ) (z : ℂ) :=
    |ringSpectralLaplace bulkMeanDensityLimit w (n/w) z f - unitPlanarPoissonLaplace f|
  have he : ∀ᶠ i in l, ∀ z ∈ bulk δ, E (W i) (N i) z < ε/2 := by
    refine expanded_poisson_site_lift hN hw h (G:=False) False.elim
      (P:=fun w n z ↦ E w n z < ε/2) ?_
    intro w m hw' hm hr _ z hz
    have ht := expanded_partition_uniform_borel_laplace δ hδ hδ' w m hw' hm hr f hf hb hp
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht _ (half_pos hε)] with n hn
    unfold E
    rw [Nat.mul_div_cancel_left _ (hw' n), ← Real.dist_eq, dist_comm]
    exact hn _ (hz n)
  filter_upwards [he] with i hi
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (Real.iSup_nonneg fun z ↦ abs_nonneg _)]
  exact lt_of_le_of_lt (Real.iSup_le (fun z ↦ (hi z z.prop).le) (half_pos hε).le) (half_lt_self hε)

end NHBandPoisson

