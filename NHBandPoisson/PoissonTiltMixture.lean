module

public import NHBandPoisson.PoissonScoreSet

/-! The good event of Step 2 is large for the measured tilted law.
We integrate over the missing coordinate before summing the two
branches. No bound on the omitted share is needed. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}

theorem probeTiltTest_mixture (k : ℕ) (hW : 45≤k+2) (hn : 0<n)
    (r j : Fin (n+1)) (b : Bool) {δ q p : ℝ}
    (hδ : 0<δ) (hq : q ∈ Icc 0 (1-δ)) (hw : 12≤δ*((k+2:ℕ):ℝ)) (hp : |p|≤1) :
    let μ := probeBranchMixture k r b q
    let G := probeScoreSet (k+2) r q
    (∫⁻ y,probeTiltTest r j p y ∂μ) ≤ 2 * ∫⁻ y,G.indicator (probeTiltTest r j p) y ∂μ := by
  intro μ G
  have hG : MeasurableSet G := (isClosed_probeScoreSet _ _ _).measurableSet
  have hK := measurable_probeBranchKernel k r b hδ hq hW hw
  have hT := measurable_probeTiltTest r j p
  unfold μ probeBranchMixture
  rw [Measure.lintegral_bind hK.aemeasurable hT.aemeasurable,
    Measure.lintegral_bind hK.aemeasurable (hT.indicator hG).aemeasurable,
    ← lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞) ≠ ∞)]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  have hu' := Ioo_subset_Icc_self hu
  have he := probeTiltTest_branch hW hn r j b hδ hq hw hp hu' hG (fun _ hy ↦ ⟨u,hu',hy⟩)
  rw [probeBranchKernel,lintegral_smul_measure,lintegral_smul_measure,smul_eq_mul,
    smul_eq_mul,mul_left_comm (2:ℝ≥0∞)]
  exact mul_le_mul_right he _

theorem probeMarginal_eq_mixtures (k : ℕ) (hW : 45≤k+2) (r : Fin (n+1))
    {δ q : ℝ} (hδ : 0<δ) (hq : q ∈ Icc 0 (1-δ)) (hw : 12≤δ*((k+2:ℕ):ℝ)) :
    growingDensityPinnedMarginalBase k r q = ((k+1:ℕ):ℝ≥0∞) •
      (probeBranchMixture k r false q + probeBranchMixture k r true q) := by
  ext S hS
  rw [Measure.smul_apply,Measure.add_apply,probeBranchMixture_apply k r false hδ hq hW hw hS,
    probeBranchMixture_apply k r true hδ hq hW hw hS,smul_eq_mul]
  exact growingDensityPinnedMarginalBase_eq_branchMass k r hδ hq (by exact_mod_cast hw) hS

/-- Section 4.1 Step 2, with the tilt retained on both sides. -/
theorem probeTiltTest_half_mass (k : ℕ) (hW : 45≤k+2) (hn : 0<n)
    (r j : Fin (n+1)) {δ q p : ℝ}
    (hδ : 0<δ) (hq : q ∈ Icc 0 (1-δ)) (hw : 12≤δ*((k+2:ℕ):ℝ)) (hp : |p|≤1) :
    (∫⁻ y,probeTiltTest r j p y ∂growingDensityPinnedMarginalBase k r q) ≤
      2 * ∫⁻ y in probeScoreSet (k+2) r q,probeTiltTest r j p y ∂growingDensityPinnedMarginalBase k r q := by
  have hG := (isClosed_probeScoreSet (k+2) r q).measurableSet
  rw [← lintegral_indicator hG,probeMarginal_eq_mixtures k hW r hδ hq hw,
    lintegral_smul_measure,lintegral_smul_measure,smul_eq_mul,smul_eq_mul,
    lintegral_add_measure,lintegral_add_measure,mul_left_comm (2:ℝ≥0∞),mul_add (2:ℝ≥0∞)]
  exact mul_le_mul_right (add_le_add (probeTiltTest_mixture k hW hn r j false hδ hq hw hp)
    (probeTiltTest_mixture k hW hn r j true hδ hq hw hp)) _

end NHBandPoisson

