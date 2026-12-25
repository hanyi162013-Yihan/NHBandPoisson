module

public import NHBandPoisson.PoissonTiltScore

/-! Rewrite the tilted Gibbs estimate as an inequality between
integrals under the two actual conditional branch laws. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}

theorem probeTiltTest_branch (hW : 45≤W) (hn : 0<n) (r j : Fin (n+1)) (b : Bool)
    {δ q p u : ℝ} (hδ : 0<δ) (hq : q ∈ Icc 0 (1-δ)) (hw : 12≤δ*(W:ℝ))
    (hp : |p|≤1) (hu : u ∈ Icc (0:ℝ) 1)
    {G : Set (Fin n → ℝ)} (hG : MeasurableSet G) (hg : ∀ y,ProbeScoreSmall W r q u y → y ∈ G) :
    let ν := growingDensityPinnedBranchTiltedMeasure W r b q u
    (∫⁻ y,probeTiltTest r j p y ∂ν) ≤ 2 * ∫⁻ y,G.indicator (probeTiltTest r j p) y ∂ν := by
  intro ν
  let H (y : Fin n → ℝ) := Real.log (growingDensityPinnedBranchPrefactor W r b q y)
  let Q := growingDensityPinEnergyCoefficient r q u
  let F := openPathGibbsWeight Q W H
  let T := probeTiltTest r j p
  have hH : Measurable H := (continuous_log_growingDensityPinnedBranchPrefactor (by omega)
    r b hq.1 hδ hq.2 hw).measurable
  have hν : ν = ENNReal.ofReal (Real.exp ((W:ℝ)*u*q)) • volume.withDensity F :=
    growingDensityPin_withDensity_exp_eq r q u (W:ℝ) volume hH
  have hm : Measurable F := measurable_openPathGibbsWeight Q W hH
  have ht : Measurable T := measurable_probeTiltTest r j p
  have he : F*T = openPathGibbsWeight Q W (probeTiltLog W r j b q p) := by
    funext y
    simp only [Pi.mul_apply,F,H,T,probeTiltTest,probeTiltLog,openPathGibbsWeight]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,add_assoc]
  change (∫⁻ y,T y ∂ν) ≤ 2 * ∫⁻ y,G.indicator T y ∂ν
  rw [lintegral_indicator hG,hν,Measure.restrict_smul,lintegral_smul_measure,
    lintegral_smul_measure,smul_eq_mul,smul_eq_mul,lintegral_withDensity_eq_lintegral_mul _ hm ht,
    setLIntegral_withDensity_eq_setLIntegral_mul _ hm ht hG,he,mul_left_comm (2:ℝ≥0∞)]
  exact mul_le_mul_right (probeTiltLog_good hW hn r j b hδ hq hw hp hu hG hg) _

def probeBranchKernel (k : ℕ) (r : Fin (n+1)) (b : Bool) (q u : ℝ) :
    Measure (Fin n → ℝ) :=
  ENNReal.ofReal (u^(if b then 0 else 1)*(1-u)^(k+(if b then 1 else 0))) •
    growingDensityPinnedBranchTiltedMeasure (k+2) r b q u

theorem measurable_probeBranchKernel (k : ℕ) (r : Fin (n+1)) (b : Bool)
    {δ q : ℝ} (hδ : 0<δ) (hq : q ∈ Icc 0 (1-δ))
    (hW : 45 ≤ k+2) (hw : 12≤δ*((k+2:ℕ):ℝ)) :
    Measurable (probeBranchKernel k r b q) := by
  have : IsFiniteMeasure (growingDensityPinnedBranchBaseMeasure (k+2) r b q) :=
    isFiniteMeasure_growingDensityPinnedBranchBaseMeasure (by omega) r b hδ hq hw
  apply Measure.measurable_of_measurable_coe
  intro S hS
  simp only [probeBranchKernel,Measure.smul_apply,smul_eq_mul]
  exact Measurable.mul (by fun_prop) (measurable_growingDensityPinnedBranchTiltedMeasure_apply r b q hS)

def probeBranchMixture (k : ℕ) (r : Fin (n+1)) (b : Bool) (q : ℝ) : Measure (Fin n → ℝ) :=
  (volume.restrict (Ioo (0:ℝ) 1)).bind (probeBranchKernel k r b q)

theorem probeBranchMixture_apply (k : ℕ) (r : Fin (n+1)) (b : Bool)
    {δ q : ℝ} (hδ : 0<δ) (hq : q ∈ Icc 0 (1-δ))
    (hW : 45 ≤ k+2) (hw : 12≤δ*((k+2:ℕ):ℝ))
    {S : Set (Fin n → ℝ)} (hS : MeasurableSet S) :
    probeBranchMixture k r b q S = growingDensityPinnedBranchMass k r b q S := by
  rw [probeBranchMixture,Measure.bind_apply hS (measurable_probeBranchKernel k r b hδ hq hW hw).aemeasurable]
  rfl

end NHBandPoisson

