module

public import NHBandPoisson.ExpandedDensityVariation
public import NHBandPoisson.ExpandedMeanLimit
public import NHBandPoisson.RevisedRingDensityRate

/-! Lemma 5.2 for every admissible ring, including four and five blocks.
Comparison with a six-block box for the two short lengths only changes
the constant in front of the exponential. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson



private theorem expanded_short_absorb {w m c : ℝ} (hw : 1 ≤ w) (hm : m ≤ 6*w) (hc : 0<c) :
    6*expandedDensityScale*w ≤ (6*expandedDensityScale * Real.exp (6*c)) *
      w^636 * Real.exp (-c*m/w^2) := by
  have hw' : 0 < w := by linarith
  have ht : c*m ≤ 6*c*w^2 := by
    calc
      _ ≤ c*(6*w) := mul_le_mul_of_nonneg_left hm hc.le
      _ = 6*c*w := by ring
      _ ≤ 6*c*w^2 := by gcongr; nlinarith
  have hp : w ≤ w^636 := by
    simpa using (pow_le_pow_right₀ hw (by decide : 1 ≤ (636:ℕ)))
  have he : 1 ≤ Real.exp (6*c)*Real.exp (-c*m/w^2) := by
    rw [← Real.exp_add,Real.one_le_exp_iff]
    rw [neg_mul,neg_div,← sub_eq_add_neg,sub_nonneg]
    exact (div_le_iff₀ (by positivity)).mpr ht
  have hD := expandedDensityScale_pos
  calc
    _ ≤ 6*expandedDensityScale*w^636 * 1 := by rw [mul_one]; gcongr
    _ ≤ 6*expandedDensityScale*w^636 * (Real.exp (6*c)*Real.exp (-c*m/w^2)) := by gcongr
    _ = _ := by ring

theorem expanded_mean_limit_rate_all {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ C > 0, ∃ c > 0, ∀ W m : ℕ, 0 < W → W ∣ m → 4*W ≤ m → ∀ z ∈ bulk δ,
      |(finiteRingDensity W (m/W) z).toReal - bulkMeanDensityLimit W z| ≤
        C * (W:ℝ)^636 * Real.exp (-c * (m:ℝ) / (W:ℝ)^2) := by
  obtain ⟨A,hA,c,hc,H⟩ := exists_expanded_mean_limit_rate hδ hδ'
  have hD := expandedDensityScale_pos
  refine ⟨6*expandedDensityScale * Real.exp (6*c) + A,by positivity,c,hc,?_⟩
  intro W m hw hd hm z hz
  rw [add_mul,add_mul]
  by_cases h : 6*W ≤ m
  · exact (H W m hw hd h z hz).trans (le_add_of_nonneg_left (by positivity))
  have hw' : 1 ≤ (W:ℝ) := by exact_mod_cast hw
  have hm' : (m:ℝ) ≤ 6*W := by exact_mod_cast (by omega : m ≤ 6*W)
  have hd' : W ∣ 6*W := dvd_mul_left _ _
  let F (k : ℕ) := (finiteRingDensity W (k/W) z).toReal
  have hu : F m ≤ 6*expandedDensityScale*W := by
    refine (expanded_density_bound_sites hw hd hm z).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left hm' hD.le]
  have hv : F (6*W) ≤ 6*expandedDensityScale*W := by
    refine (expanded_density_bound_sites hw hd' (by omega) z).trans_eq ?_
    push_cast
    ring
  have hf : |F m - F (6*W)| ≤ 6*expandedDensityScale*W := by
    have hp (k) : 0 ≤ F k := ENNReal.toReal_nonneg
    exact abs_sub_le_iff.mpr ⟨by linarith [hp (6*W)],by linarith [hp m]⟩
  refine (abs_sub_le _ (F (6*W)) _).trans
    (add_le_add (hf.trans (expanded_short_absorb hw' hm' hc)) ?_)
  refine (H W (6*W) hw hd' le_rfl z hz).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonpos_left _ (by linarith)
  exact_mod_cast (by omega : m ≤ 6*W)

/-- The version of Lemma 5.2 valid for any choice of continuous finite
densities obeying the Borel-set count identity (1.1). -/
theorem expanded_lemma5_2 {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ C > 0, ∃ c > 0, ∃ b > 0, ∀ W : ℕ, 0 < W → ∀ f : ℕ → ℂ → ℝ,
      IsContinuousRingDensityFamily W f →
      TendstoUniformlyOn f (bulkMeanDensityLimit W) (atTop ⊓ 𝓟 {m : ℕ | W ∣ m}) (bulk δ) ∧
      ContinuousOn (bulkMeanDensityLimit W) (bulk δ) ∧
      (∀ z ∈ bulk δ, b ≤ bulkMeanDensityLimit W z) ∧
      ∀ m : ℕ, W ∣ m → 4*W ≤ m → ∀ z ∈ bulk δ,
        |f m z - bulkMeanDensityLimit W z| ≤
          C * (W:ℝ)^636 * Real.exp (-c * (m:ℝ) / (W:ℝ)^2) := by
  obtain ⟨C,hC,c,hc,h⟩ := expanded_mean_limit_rate_all hδ hδ'
  obtain ⟨b,hb,hpos⟩ := expandedBulkDensity_lower hδ hδ'
  refine ⟨C,hC,c,hc,b,hb,fun W hw f hf ↦ ⟨hf.tendstoUniformlyOn hw hδ hδ',
    continuousOn_bulkMeanDensityLimit hw hδ hδ',hpos W hw,?_⟩⟩
  intro m hd hm z hz
  rw [hf.eq_finite hw hd hm]
  exact h W m hw hd hm z hz

end NHBandPoisson

