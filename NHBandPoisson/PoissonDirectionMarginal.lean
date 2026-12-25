module

public import NHBandPoisson.PoissonDirectionBad

/-! Integrate the conditional score bound over the missing share and both
determinant branches. The resulting exceptional probability is for the
actual distribution of the deleted-row mass increments. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}


theorem direction_bad_mass (k : ℕ) (hW : 41 ≤ k+2) (r : Fin (n+1)) (b : Bool)
    {δ q U L c ε : ℝ} {E : ℝ≥0∞} (hδ : 0 < δ) (hq : q ∈ Icc 0 (1-δ))
    (hWide : 12 ≤ δ*((k:ℝ)+2)) (hL : 0 ≤ L)
    (hg : 20/((k:ℝ)+2)+Real.sqrt (44*L/((k:ℝ)+2))+6*U ≤ ε)
    (hmargin : DirectionScoreMargin n q ε c)
    (ht : probeShareBranchMass k r b q (Ioi U) ≤ E * probeShareBranchMass k r b q univ) :
    growingDensityPinnedBranchMass k r b q (directionBad n q c) ≤
      (E + n * ENNReal.ofReal (2*Real.exp (-L))) *
        growingDensityPinnedBranchMass k r b q univ := by
  let I := Ioo (0:ℝ) 1
  let ν := growingDensityPinnedBranchTiltedMeasure (k+2) r b q
  let B (u : ℝ) := ENNReal.ofReal (u^(if b then 0 else 1)*(1-u)^(k+(if b then 1 else 0)))
  let D : ℝ≥0∞ := n * ENNReal.ofReal (2*Real.exp (-L))
  let f (u : ℝ) := B u * ν u univ
  have hwide : 12 ≤ δ*((k+2:ℕ):ℝ) := by push_cast; exact hWide
  have : IsFiniteMeasure (growingDensityPinnedBranchBaseMeasure (k+2) r b q) :=
    isFiniteMeasure_growingDensityPinnedBranchBaseMeasure hW r b hδ hq hwide
  have hB : Measurable B := by unfold B; fun_prop
  have hf : Measurable f := hB.mul
    (measurable_growingDensityPinnedBranchTiltedMeasure_apply r b q MeasurableSet.univ)
  have hp : Measurable (fun u ↦ (Ioi U).indicator f u + D*f u) :=
    (hf.indicator measurableSet_Ioi).add (measurable_const.mul hf)
  have he : probeShareBranchMass k r b q univ = growingDensityPinnedBranchMass k r b q univ := by
    rw [probeShareBranchMass,inter_univ]
    rfl
  rw [he] at ht
  calc
    _ ≤ ∫⁻ u in I, (Ioi U).indicator f u + D*f u := by
      apply setLIntegral_mono hp
      intro u hu
      by_cases huU : u ∈ Ioi U
      · rw [indicator_of_mem huU]
        exact (mul_le_mul' le_rfl (measure_mono (subset_univ _))).trans le_self_add
      · rw [indicator_of_notMem huU,zero_add]
        have h := direction_bad_branch (show 2 ≤ k+2 by omega) r b hδ hq hwide
          (Ioo_subset_Icc_self hu) (le_of_not_gt huU) hL (by push_cast; exact hg) hmargin
        exact (mul_le_mul' (le_refl (B u)) h).trans_eq (by unfold f D ν; ac_rfl)
    _ = probeShareBranchMass k r b q (Ioi U) +
        D * growingDensityPinnedBranchMass k r b q univ := by
      rw [lintegral_add_left (hf.indicator measurableSet_Ioi),lintegral_const_mul _ hf,
        lintegral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,inter_comm]
      rfl
    _ ≤ _ := by rw [add_mul]; exact add_le_add_left ht _

theorem direction_bad_marginal (k : ℕ) (hW : 41 ≤ k+2) (r : Fin (n+1))
    (z : ℂ) {δ U L c ε : ℝ} {E : ℝ≥0∞} (hδ : 0 < δ) (hq : ‖z‖^2 ∈ Icc 0 (1-δ))
    (hWide : 12 ≤ δ*((k:ℝ)+2)) (hL : 0 ≤ L)
    (hg : 20/((k:ℝ)+2)+Real.sqrt (44*L/((k:ℝ)+2))+6*U ≤ ε)
    (hmargin : DirectionScoreMargin n (‖z‖^2) ε c)
    (ht : ∀ b,probeShareBranchMass k r b (‖z‖^2) (Ioi U) ≤ E * probeShareBranchMass k r b (‖z‖^2) univ) :
    growingDensityPinnedMarginalMeasure k r (‖z‖^2) (directionBad n (‖z‖^2) c) ≤
      E + n * ENNReal.ofReal (2*Real.exp (-L)) := by
  have h b := direction_bad_mass k hW r b hδ hq hWide hL hg hmargin (ht b)
  obtain ⟨h0,h1⟩ := growingDensityPinnedMarginalBase_ne_zero_ne_top k z r hδ hq hWide
  unfold growingDensityPinnedMarginalMeasure
  rw [Measure.smul_apply,smul_eq_mul,mul_comm,← div_eq_mul_inv]
  apply (ENNReal.div_le_iff_le_mul (Or.inl h0) (Or.inl h1)).mpr
  rw [growingDensityPinnedMarginalBase_eq_branchMass k r hδ hq hWide (measurableSet_directionBad _ _ _),
    growingDensityPinnedMarginalBase_eq_branchMass k r hδ hq hWide MeasurableSet.univ]
  exact (mul_le_mul' (le_refl ((k+1:ℕ):ℝ≥0∞)) (add_le_add (h false) (h true))).trans_eq
    (by rw [← mul_add,mul_left_comm])

end NHBandPoisson

