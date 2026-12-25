module

public import NHBandPoisson.GrowingDensityPinnedJointTail

/-! The normalized increment law combines the Beta tail and the uniform
conditional score bound. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

theorem growingDensityPinnedBranchTiltedMeasure_univ {W n : ℕ}
    (r : Fin (n+1)) (transverse : Bool) {q : ℝ} (hq : 0 ≤ q)
    [IsFiniteMeasure (growingDensityPinnedBranchBaseMeasure W r transverse q)] (u : ℝ) :
    growingDensityPinnedBranchTiltedMeasure W r transverse q u univ = ENNReal.ofReal
      (growingDensityPinPartition (growingDensityPinnedBranchBaseMeasure W r transverse q) W
        (growingDensityIncrementTilt r q) u) := by
  let μ := growingDensityPinnedBranchBaseMeasure W r transverse q
  let t := growingDensityIncrementTilt r q
  have hI := integrable_growingDensityPinPartition_exp μ (Nat.cast_nonneg W)
    (measurable_growingDensityIncrementTilt r q)
    (.of_forall (growingDensityIncrementTilt_mem_Icc r hq)) u
  unfold growingDensityPinnedBranchTiltedMeasure growingDensityPinPartition
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ofReal_integral_eq_lintegral_ofReal hI (.of_forall fun _ ↦ Real.exp_nonneg _)]

theorem growingDensityPinnedBranchBeta_normalized_tail_le {W n : ℕ}
    (hW : 41 ≤ W) (r : Fin (n+1)) (transverse : Bool) {δ q U k : ℝ}
    (hδ : 0 < δ) (hq : q ∈ Icc 0 (1-δ)) (hWide : 12 ≤ δ*(W:ℝ)) (hk : 0 ≤ k)
    (hSmall : 20/(W:ℝ)+Real.sqrt (44*k/W)+6*q*U ≤ 1/4)
    (a m : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hBeta :
      let μ := growingDensityPinnedBranchBaseMeasure W r transverse q
      let Z := growingDensityPinPartition μ W (growingDensityIncrementTilt r q)
      let f := growingDensityPinnedBetaWeight a m (fun u ↦ Z u/Z 0)
      0 < Z 0 ∧ ((∫ u in Ioo (0:ℝ) 1 ∩ Ioi U, f u)/(∫ u in Ioo (0:ℝ) 1, f u)) ≤ C)
    (hMass :
      let ν := growingDensityPinnedBranchTiltedMeasure W r transverse q
      let g := ∫⁻ u in Ioo (0:ℝ) 1, ENNReal.ofReal (u^a*(1-u)^m)*ν u univ
      g ≠ 0 ∧ g ≠ ∞) :
    let g := 20/(W:ℝ)+Real.sqrt (44*k/W)
    let A : Set (Fin n → ℝ) := {y | ∃ i, max ((1000/δ)*(g+6*q*U))
      (Real.log 20*(14/(14+δ/1000))^pathBondDepth i) < |y i|}
    let ν := growingDensityPinnedBranchTiltedMeasure W r transverse q
    let I := Ioo (0:ℝ) 1
    ((∫⁻ u in I, ENNReal.ofReal (u^a*(1-u)^m)*ν u A)/
      (∫⁻ u in I, ENNReal.ofReal (u^a*(1-u)^m)*ν u univ)) ≤
        ENNReal.ofReal C+n*ENNReal.ofReal (2*Real.exp (-k)) := by
  intro g A ν I
  let μ := growingDensityPinnedBranchBaseMeasure W r transverse q
  let Z := growingDensityPinPartition μ W (growingDensityIncrementTilt r q)
  let B (u : ℝ) := u^a*(1-u)^m
  let F (u : ℝ) := B u*Z u
  let G (u : ℝ) := ENNReal.ofReal (B u)*ν u univ
  let S := I ∩ Ioi U
  let M := ∫⁻ u in I, G u
  let T := ∫⁻ u in S, G u
  have : IsFiniteMeasure μ := isFiniteMeasure_growingDensityPinnedBranchBaseMeasure hW r transverse hδ hq hWide
  have hM : M≠0 ∧ M≠∞ := hMass
  have hT : T≠∞ := ne_top_of_le_ne_top hM.2 (lintegral_mono_set inter_subset_left)
  have hTDiv : T/M≠∞ := ENNReal.div_ne_top hT hM.1
  have hZ₀ (u : ℝ) : 0 ≤ Z u := integral_nonneg fun _ ↦ Real.exp_nonneg _
  have hB : Measurable B := by unfold B; fun_prop
  have hZ : Measurable Z := (continuous_iff_continuousAt.mpr fun u ↦
    (hasDerivAt_growingDensityPinPartition μ (Nat.cast_nonneg W) (mul_nonneg (by norm_num) hq.1)
      (measurable_growingDensityIncrementTilt r q)
      (.of_forall (growingDensityIncrementTilt_mem_Icc r hq.1)) u).2.continuousAt).measurable
  have hF : Measurable F := hB.mul hZ
  have hPoint (u : ℝ) (hu : u ∈ I) : G u = ENNReal.ofReal (F u) := by
    have hu₀ : 0 ≤ u := hu.1.le
    have hu₁ : 0 ≤ 1-u := sub_nonneg.mpr hu.2.le
    have hB₀ : 0 ≤ B u := by unfold B; positivity
    unfold G F
    rw [growingDensityPinnedBranchTiltedMeasure_univ r transverse hq.1]
    exact (ENNReal.ofReal_mul hB₀).symm
  have hInt (s : Set ℝ) (hs : MeasurableSet s) (hsub : s ⊆ I) :
      (∫⁻ u in s, G u).toReal = ∫ u in s, F u := by
    have hAE : ∀ᵐ u ∂volume.restrict s, u ∈ I := (ae_restrict_mem hs).mono hsub
    rw [lintegral_congr_ae (hAE.mono hPoint), ← integral_eq_lintegral_of_nonneg_ae _ hF.aestronglyMeasurable]
    apply hAE.mono
    intro u hu
    have hu₀ : 0 ≤ u := hu.1.le
    have hu₁ : 0 ≤ 1-u := sub_nonneg.mpr hu.2.le
    unfold F B
    positivity [hZ₀ u]
  have hBeta' : T/M ≤ ENNReal.ofReal C := by
    apply (ENNReal.toReal_le_toReal hTDiv ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_div, ENNReal.toReal_ofReal hC]
    change (∫⁻ u in S, G u).toReal/(∫⁻ u in I, G u).toReal ≤ C
    rw [hInt S (measurableSet_Ioo.inter measurableSet_Ioi) inter_subset_left,
      hInt I measurableSet_Ioo (Subset.rfl)]
    obtain ⟨hZpos, hBeta⟩ := hBeta
    change 0 < Z 0 at hZpos
    have hF_eq (u : ℝ) : F u = Z 0*growingDensityPinnedBetaWeight a m (fun v ↦ Z v/Z 0) u := by
      unfold F B growingDensityPinnedBetaWeight
      field_simp [hZpos.ne']
    simp_rw [hF_eq, integral_const_mul]
    rw [mul_div_mul_left _ _ hZpos.ne']
    exact hBeta
  have h := growingDensityPinnedBranch_joint_increment_tail_le hW r transverse hδ hq hWide hk hSmall
    (ENNReal.measurable_ofReal.comp hB)
  have hDiv := ENNReal.div_le_div_right h M
  change _ ≤ (T+(n*ENNReal.ofReal (2*Real.exp (-k)))*M)/M at hDiv
  rw [ENNReal.add_div, ENNReal.mul_div_cancel_right hM.1 hM.2] at hDiv
  exact hDiv.trans (add_le_add hBeta' le_rfl)

end NHBandPoisson
