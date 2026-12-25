module

public import ExpandedMovingLift
public import ExpandedMovingTransport

/-! Physical-scale counts under the sole bandwidth assumption W=o(√N).
Dependence between windows is given by their disjoint membership regions
and the current intensity ν_W(z), even when this intensity oscillates. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Metric Set Asymptotics
open scoped ENNReal Topology NNReal

namespace NHBandPoisson

variable {I : Type} [Fintype I] {δ : ℝ}

/-- The maximum of the Wasserstein error and total variation, followed
by the supremum over every possible choice of bulk center. -/
def expandedPhysicalCountError (δ : ℝ) (N W : ℕ) (B : I → Set ℂ) : ℝ≥0∞ :=
  ⨆ z : bulk δ,
    let μ := scaledBandWindowCountVectorLaw (matrixLaw W (N/W)) (Real.sqrt (N:ℝ)) z B
    let ν := expandedPoissonRegionLaw (bulkMeanDensityLimit W z) B
    max (countWassersteinOne μ ν) (countTotalVariation μ ν)

theorem expanded_physical_counts_site_sup {ι : Type*} {l : Filter ι} {N W : ι → ℕ}
    (hδ : 0 < δ) (hδ' : δ < 1)
    (hN : Tendsto N l atTop) (hw : ∀ᶠ i in l, 1 ≤ W i ∧ W i ∣ N i)
    (h : (fun i ↦ (W i : ℝ)) =o[l] (fun i ↦ Real.sqrt (N i : ℝ)))
    {B : I → Set ℂ} (hB : ∀ i, MeasurableSet (B i)) (hb : ∀ i, Bornology.IsBounded (B i)) :
    Tendsto (fun i ↦ expandedPhysicalCountError δ (N i) (W i) B) l (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε ↦ ?_
  let E (w n : ℕ) (z : ℂ) := countWassersteinOne
    (scaledBandWindowCountVectorLaw (matrixLaw w (n/w)) (Real.sqrt (n:ℝ)) z B)
    (expandedPoissonRegionLaw (bulkMeanDensityLimit w z) B)
  have he : ∀ᶠ i in l, ∀ z ∈ bulk δ, E (W i) (N i) z < ε := by
    refine expanded_moving_site_lift hδ hδ' hN hw h (P:=fun w n z ↦ E w n z < ε) ?_
    intro w m hw' hm hr z hz p hp
    let q (k : ℕ) : Ioi (0:ℝ) :=
      ⟨bulkMeanDensityLimit (w k) (z k),expanded_moving_positive hδ hδ' (hw' k) (hz k)⟩
    have hq : Tendsto q atTop (𝓝 p) := tendsto_subtype_rng.mpr hp
    obtain ⟨hx,hy⟩ := expanded_moving_process_means hδ hδ' hw' hm hr hz p hp
    have ht := scaledBand_poissonCountWasserstein_moving (W:=w) (L:=m)
      (fun n ↦ Real.sqrt ((w n*m n:ℕ):ℝ)) z p q hq hx hB hb hy
    filter_upwards [ht.eventually_lt_const hε] with n hn
    unfold E
    rw [Nat.mul_div_cancel_left _ (hw' n)]
    exact hn
  filter_upwards [he] with i hi
  exact iSup_le fun z ↦ max_le (hi z z.prop).le
    ((countTotalVariation_le_wasserstein _ _).trans (hi z z.prop).le)

end NHBandPoisson

