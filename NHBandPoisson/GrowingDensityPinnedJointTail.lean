module

public import NHBandPoisson.GrowingDensityPinnedIncrementTail

/-! Integrating the conditional increment estimate over the pinned share.
The bad increment mass is bounded by the large-share part and the uniform
score tail on the remaining share range. -/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

namespace NHBandPoisson

def growingDensityPinnedBranchBaseMeasure {n : ℕ} (W : ℕ) (r : Fin (n+1))
    (transverse : Bool) (q : ℝ) : Measure (Fin n → ℝ) :=
  volume.withDensity (openPathGibbsWeight (fun _ ↦ q) W
    (fun y ↦ Real.log (growingDensityPinnedBranchPrefactor W r transverse q y)))

def growingDensityPinnedBranchTiltedMeasure {n : ℕ} (W : ℕ) (r : Fin (n+1))
    (transverse : Bool) (q u : ℝ) : Measure (Fin n → ℝ) :=
  (growingDensityPinnedBranchBaseMeasure W r transverse q).withDensity
    (fun y ↦ ENNReal.ofReal (Real.exp (u*(W:ℝ)*growingDensityIncrementTilt r q y)))

theorem isFiniteMeasure_growingDensityPinnedBranchBaseMeasure {W n : ℕ}
    (hW : 41 ≤ W) (r : Fin (n+1)) (transverse : Bool)
    {q δ : ℝ} (hδ : 0 < δ) (hq : q ∈ Icc 0 (1-δ)) (hWide : 12 ≤ δ*(W:ℝ)) :
    IsFiniteMeasure (growingDensityPinnedBranchBaseMeasure W r transverse q) := by
  have hHalf : 20 < (W:ℝ)/2 := by
    have h : (41:ℝ) ≤ (W:ℝ) := by exact_mod_cast hW
    linarith
  apply isFiniteMeasure_withDensity
  apply openPathGibbsWeight_lintegral_ne_top _ (fun _ ↦ hq.1)
    (fun _ ↦ hq.2.trans (by linarith)) (by positivity) hHalf
  intro y
  simpa only [Pi.zero_apply, sub_zero] using
    log_growingDensityPinnedBranchPrefactor_sub_le (show 2 ≤ W by omega) r transverse
      hq.1 hδ hq.2 hWide y 0

theorem measurable_growingDensityPinnedBranchTiltedMeasure_apply {W n : ℕ}
    (r : Fin (n+1)) (transverse : Bool) (q : ℝ)
    [IsFiniteMeasure (growingDensityPinnedBranchBaseMeasure W r transverse q)]
    {S : Set (Fin n → ℝ)} (hS : MeasurableSet S) :
    Measurable (fun u ↦ growingDensityPinnedBranchTiltedMeasure W r transverse q u S) := by
  let t := growingDensityIncrementTilt r q
  have ht : Measurable t := measurable_growingDensityIncrementTilt r q
  have hF : Measurable (fun p : ℝ × (Fin n → ℝ) ↦ ENNReal.ofReal (Real.exp (p.1*(W:ℝ)*t p.2))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      ((measurable_fst.mul_const (W:ℝ)).mul (ht.comp measurable_snd)))
  simp only [growingDensityPinnedBranchTiltedMeasure, withDensity_apply _ hS]
  exact hF.lintegral_prod_right'

theorem growingDensityPinnedBranchTiltedMeasure_increment_tail_le {W n : ℕ} (hW : 2 ≤ W)
    (r : Fin (n+1)) (transverse : Bool) {δ q u U k : ℝ} (hδ : 0 < δ)
    (hq : q ∈ Icc 0 (1-δ)) (hWide : 12 ≤ δ*(W:ℝ)) (hu : u ∈ Icc 0 1)
    (huMax : u ≤ U) (hk : 0 ≤ k)
    (hSmall : 20/(W:ℝ)+Real.sqrt (44*k/W)+6*q*U ≤ 1/4) :
    let g := 20/(W:ℝ)+Real.sqrt (44*k/W)
    let A : Set (Fin n → ℝ) := {y | ∃ i, max ((1000/δ)*(g+6*q*U))
      (Real.log 20*(14/(14+δ/1000))^pathBondDepth i) < |y i|}
    let ν := growingDensityPinnedBranchTiltedMeasure W r transverse q u
    ν A ≤ (n*ENNReal.ofReal (2*Real.exp (-k)))*ν univ := by
  intro g A ν
  have hA : MeasurableSet A := by
    rw [show A = ⋃ i : Fin n, {y : Fin n → ℝ | max ((1000/δ)*(g+6*q*U))
      (Real.log 20*(14/(14+δ/1000))^pathBondDepth i) < |y i|} by ext y; simp [A]]
    exact MeasurableSet.iUnion fun i ↦ measurableSet_lt measurable_const
      (continuous_abs.measurable.comp (measurable_pi_apply i))
  have hm := (continuous_log_growingDensityPinnedBranchPrefactor hW r transverse hq.1 hδ hq.2 hWide).measurable
  have he := growingDensityPin_withDensity_exp_eq r q u (W:ℝ) volume hm
  have hEq : ν = _ := he
  rw [hEq, Measure.smul_apply, Measure.smul_apply, withDensity_apply _ hA,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simp only [smul_eq_mul]
  have h := growingDensityPinnedBranch_increment_tail_le hW r transverse hδ hq hWide hu huMax hk hSmall
  exact (mul_le_mul' (le_refl (ENNReal.ofReal (Real.exp ((W:ℝ)*u*q)))) h).trans_eq (by ac_rfl)

/-- The integrated Step 2 bound under any nonnegative share weight, in
particular the Beta weight of either determinant branch. -/
theorem growingDensityPinnedBranch_joint_increment_tail_le {W n : ℕ} (hW : 41 ≤ W)
    (r : Fin (n+1)) (transverse : Bool) {δ q U k : ℝ} (hδ : 0 < δ)
    (hq : q ∈ Icc 0 (1-δ)) (hWide : 12 ≤ δ*(W:ℝ)) (hk : 0 ≤ k)
    (hSmall : 20/(W:ℝ)+Real.sqrt (44*k/W)+6*q*U ≤ 1/4)
    {B : ℝ → ℝ≥0∞} (hB : Measurable B) :
    let g := 20/(W:ℝ)+Real.sqrt (44*k/W)
    let A : Set (Fin n → ℝ) := {y | ∃ i, max ((1000/δ)*(g+6*q*U))
      (Real.log 20*(14/(14+δ/1000))^pathBondDepth i) < |y i|}
    let ν := growingDensityPinnedBranchTiltedMeasure W r transverse q
    let I := Ioo (0:ℝ) 1
    (∫⁻ u in I, B u*ν u A) ≤ (∫⁻ u in I ∩ Ioi U, B u*ν u univ)+
      (n*ENNReal.ofReal (2*Real.exp (-k)))*(∫⁻ u in I, B u*ν u univ) := by
  intro g A ν I
  let c : ℝ≥0∞ := n*ENNReal.ofReal (2*Real.exp (-k))
  let f (u : ℝ) := B u*ν u univ
  have : IsFiniteMeasure (growingDensityPinnedBranchBaseMeasure W r transverse q) :=
    isFiniteMeasure_growingDensityPinnedBranchBaseMeasure hW r transverse hδ hq hWide
  have hf : Measurable f := hB.mul
    (measurable_growingDensityPinnedBranchTiltedMeasure_apply r transverse q MeasurableSet.univ)
  have hp : Measurable (fun u ↦ (Ioi U).indicator f u + c*f u) :=
    (hf.indicator measurableSet_Ioi).add (measurable_const.mul hf)
  calc
    _ ≤ ∫⁻ u in I, (Ioi U).indicator f u+c*f u := by
      apply setLIntegral_mono hp
      intro u hu
      by_cases huU : u ∈ Ioi U
      · rw [indicator_of_mem huU]
        exact (mul_le_mul' le_rfl (measure_mono (subset_univ A))).trans le_self_add
      · rw [indicator_of_notMem huU, zero_add]
        have hu' : u ∈ Icc (0:ℝ) 1 := Ioo_subset_Icc_self hu
        have hs : u ≤ U := le_of_not_gt huU
        have h := growingDensityPinnedBranchTiltedMeasure_increment_tail_le (show 2 ≤ W by omega)
          r transverse hδ hq hWide hu' hs hk hSmall
        exact (mul_le_mul' (le_refl (B u)) h).trans_eq (by unfold f c; ac_rfl)
    _ = _ := by
      rw [lintegral_add_left (hf.indicator measurableSet_Ioi), lintegral_const_mul _ hf,
        lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi, inter_comm]

end NHBandPoisson
