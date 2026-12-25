module

public import NHBandPoisson.PoissonRatioBranchShift
public import NHBandPoisson.PoissonRatioBranchLaw

/-! Compare the tilted integral to the partition function in one branch.
All comparisons are uniform in the share, including both endpoints. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}


theorem measurableSet_probe_branch_score (W : ℕ) (r : Fin (n+1)) (q u : ℝ) :
    MeasurableSet {y | ProbeScoreSmall W r q u y} := by
  unfold ProbeScoreSmall
  rw [ofPred_forall]
  exact MeasurableSet.iInter fun i ↦ measurableSet_le
    (continuous_abs.measurable.comp (measurable_openPathEdgeScore _ i)) measurable_const

set_option maxHeartbeats 950000 in
theorem probe_branch_integral_bound (hW : 45≤W) (hn : 0<n) (r j : Fin (n+1)) (b : Bool)
    {δ q p u D : ℝ} (hδ : 0<δ) (hq : q ∈ Icc 0 (1-δ)) (hw : 12≤δ*(W:ℝ))
    (hp : |p|≤1) (hu : u ∈ Icc (0:ℝ) 1)
    (h : ∀ y, ProbeScoreSmall W r q u y →
      -p*probeLogRatio r j y + D ≤
        branchLogDensity W r b q u (y+probeRatioShift r j W q p) -
          branchLogDensity W r b q u y) :
    let μ := growingDensityPinnedBranchTiltedMeasure W r b q u
    (∫⁻ y, probeTiltTest r j p y ∂μ) ≤ ENNReal.ofReal (2*Real.exp (-D)) * μ univ := by
  intro μ
  let ρ (y : Fin n → ℝ) := Real.exp (branchLogDensity W r b q u y)
  let H (y : Fin n → ℝ) := Real.log (growingDensityPinnedBranchPrefactor W r b q y)
  let Q := growingDensityPinEnergyCoefficient r q u
  let F := openPathGibbsWeight Q W H
  let T := probeTiltTest r j p
  let G := {y | ProbeScoreSmall W r q u y}
  let c := ENNReal.ofReal (Real.exp ((W:ℝ)*u*q))
  have hG : MeasurableSet G := measurableSet_probe_branch_score W r q u
  have hH : Measurable H := (continuous_log_growingDensityPinnedBranchPrefactor (by omega)
    r b hq.1 hδ hq.2 hw).measurable
  have hμ : μ = c • volume.withDensity F := growingDensityPin_withDensity_exp_eq r q u W volume hH
  have hm : Measurable F := measurable_openPathGibbsWeight Q W hH
  have ht : Measurable T := measurable_probeTiltTest r j p
  have he : F*T = openPathGibbsWeight Q W (probeTiltLog W r j b q p) := by
    funext y
    simp only [Pi.mul_apply,F,H,T,probeTiltTest,probeTiltLog,openPathGibbsWeight]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,add_assoc]
  have hgood : (∫⁻ y,F y*T y) ≤ 2 * ∫⁻ y in G,F y*T y := by
    change (∫⁻ y,(F*T) y) ≤ 2 * ∫⁻ y in G,(F*T) y
    rw [he]
    exact probeTiltLog_good hW hn r j b hδ hq hw hp hu hG fun _ hy ↦ hy
  have hbound : (∫⁻ y,F y*T y) ≤ ENNReal.ofReal (2*Real.exp (-D)) * ∫⁻ y,F y := by
    apply probeTranslate_mean (ρ:=ρ) (F:=fun y ↦ -p * probeLogRatio r j y)
      (fun y ↦ Real.exp_pos _) (probeRatioShift r j W q p) G hgood _ hG
    intro y hy
    simpa only [ρ,Real.log_exp] using h y hy
  change (∫⁻ y,T y ∂μ) ≤ _
  rw [hμ,lintegral_smul_measure,Measure.smul_apply,smul_eq_mul,smul_eq_mul,
    withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    lintegral_withDensity_eq_lintegral_mul _ hm ht,mul_left_comm _ c]
  exact mul_le_mul' le_rfl hbound

theorem probe_branch_gain {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ D > 0, ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, 0<n → n+1 ≤ W^2 →
    ∀ q ∈ Icc (0:ℝ) (1-δ), ∀ r j : Fin (n+1), ∀ u ∈ Icc (0:ℝ) 1,
    ∀ b : Bool, ∀ p : ℝ, |p| ≤ 1 →
    let μ := growingDensityPinnedBranchTiltedMeasure W r b q u
    let ν := (μ univ)⁻¹ • μ
    let F := fun y ↦ Real.exp (-p * probeLogRatio r j y)
    IsProbabilityMeasure ν ∧ Integrable F ν ∧ (∫ y, F y ∂ν) ≤
      2 * Real.exp (-probeRatioGain W q p D (openBlockDistance r j)) := by
  obtain ⟨D,hD,h⟩ := probe_branch_shift_lower hδ hδ'
  obtain ⟨M,hM⟩ := probeRatio_width hδ D
  refine ⟨D,hD,?_⟩
  filter_upwards [h,eventually_ge_atTop 45,eventually_ge_atTop M]
    with W hW hw hM₀ n hn hn' q hq r j u hu b p hp
  have hwide := (hM W hM₀).2.1
  exact probe_branch_moment_normalized _ r j (probe_branch_mass hw r b hδ hq hwide hu)
    (by positivity) (probe_branch_integral_bound hw hn r j b hδ hq hwide hp hu
      (fun y hy ↦ hW n hn hn' q hq r j u hu y hy p hp b))


end NHBandPoisson

