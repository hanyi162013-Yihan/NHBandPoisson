module

public import NHBandPoisson.ColumnPathEnds
public import NHBandPoisson.OpenShortPathSecondMoment

/-! Restore the bounded end layers before applying the radial comparison
to the entire ordinary path. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson

theorem column_densityBallMean_limit {d : ℂ → ℝ} (hd : Continuous d) (z : ℂ) :
    Tendsto (densityBallMean d z) (𝓝[>] 0) (𝓝 (d z)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨ρ,hρ,h⟩ := Metric.continuousAt_iff.mp (hd.continuousAt (x := z)) (ε / 2) (by positivity)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hρ)] with r hr hlt
  rw [Real.dist_eq]
  exact (abs_densityBallMean_sub_le hd z (show 0 < r from hr)
    (fun w hw ↦ by simpa [Real.dist_eq] using (h (lt_trans (mem_ball.mp hw) hlt)).le)).trans_lt
      (half_lt_self hε)

/-- Active-block comparison in shrinking spectral disks. The set may
exclude a fixed number of blocks at the ends, uniformly in n and W. -/
def OpenActiveColumnComparison : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ C > 0, ∃ J : ℕ, ∀ᶠ W : ℕ in atTop,
    ∀ n : ℕ, W ≤ n → n ≤ W^2 → ∀ z ∈ bulk δ, ∃ I : Finset (Fin n), Iᶜ.card ≤ J ∧
      ∀ᶠ r : ℝ in 𝓝[>] 0, |pathColumnMean W I z r -
        (columnOpenMarked W n z).toReal / (1 - ‖z‖ ^ 2)| ≤
          C * (columnEta W + (n : ℝ)⁻¹)

theorem column_restore_ends {W n : ℕ} (hW : 0 < W) (hn : W ≤ n)
    (I : Finset (Fin n)) (z : ℂ) (a E : ℝ)
    (he : ∀ᶠ r : ℝ in 𝓝[>] 0, |pathColumnMean W I z r - a| ≤ E) :
    |(finiteOpenDensity W n z).toReal - a| ≤
      ((finiteOpenDensity W n z).toReal + 2 * (3 / Real.pi * (Iᶜ.card : ℝ) ^ 2)) *
        Real.sqrt ((W : ℝ) / n) + E := by
  let d := fun w ↦ (finiteOpenDensity W n w).toReal
  have ht : Tendsto (densityBallMean d z) (𝓝[>] 0) (𝓝 (d z)) :=
    column_densityBallMean_limit (continuous_finiteOpenDensity_toReal hW (hW.trans_le hn)) z
  apply le_of_tendsto_of_tendsto (ht.sub_const a).abs
    (((ht.add_const (2 * (3 / Real.pi * (Iᶜ.card : ℝ) ^ 2))).mul_const
      (Real.sqrt ((W : ℝ) / n))).add_const E)
  filter_upwards [self_mem_nhdsWithin,he] with r hr h
  exact (abs_sub_le _ (pathColumnMean W I z r) _).trans
    (add_le_add (pathColumnMean_difference hW hn I z hr) h)

theorem openColumnComparison_of_active (h : OpenActiveColumnComparison) : OpenColumnComparison := by
  intro δ hδ hδ'
  obtain ⟨C,hC,J,hcmp⟩ := h δ hδ hδ'
  obtain ⟨D,hD,_,_,_,_,M,_,hden,_⟩ := exists_poissonDensityAndMultipleHitEstimates hδ hδ'
  let K := D + 2 * (3 / Real.pi * (J : ℝ) ^ 2)
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨C + K,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop M,hcmp] with W hW hM hc n hn hn' z hz
  obtain ⟨I,hI,he⟩ := hc n hn hn' z hz
  have hz' : z ∈ bulk (δ / 2) := by
    change ‖z‖ ^ 2 ≤ 1 - δ / 2
    linarith [show ‖z‖ ^ 2 ≤ 1 - δ from hz]
  have hd := ENNReal.toReal_le_of_le_ofReal hD (hden W n hW (hM.trans hn) z hz')
  have hbound : (finiteOpenDensity W n z).toReal + 2 * (3 / Real.pi * (Iᶜ.card : ℝ) ^ 2) ≤ K := by
    unfold K
    gcongr
  have hη : 0 ≤ columnEta W := Real.sqrt_nonneg _
  refine (column_restore_ends hW hn I z _ _ he).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_right hbound (Real.sqrt_nonneg _)) le_rfl).trans ?_
  linarith only [mul_nonneg hK (show 0 ≤ columnEta W + (n : ℝ)⁻¹ by positivity),
    mul_nonneg hC.le (Real.sqrt_nonneg ((W : ℝ) / n))]

theorem poissonColumnOnePoint_open_of_active (h : OpenActiveColumnComparison) :
    PoissonColumnOnePoint finiteOpenDensity :=
  poissonColumnOnePoint_open_of_comparison (openColumnComparison_of_active h)

end NHBandPoisson
