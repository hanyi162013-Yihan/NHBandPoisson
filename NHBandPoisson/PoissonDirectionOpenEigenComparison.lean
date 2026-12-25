module

public import NHBandPoisson.OpenRightIrregularTail
public import NHBandPoisson.OpenPointwiseProfileLaw

/-! The ordinary open right-eigenline weight lies between two polynomial
multiples of a Gibbs weight whose log prefactor has coordinate slopes
bounded by 18. We keep the deviation parameter free in the score estimate
so it can be chosen on a logarithmic scale. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

variable {k n : ℕ} {z : ℂ}

theorem openRightIncrement_partition (k n : ℕ) (z : ℂ) :
    (∫⁻ y,openRightUnmarkedIncrementWeight k n z y)=openPinnedProfilePartition k n z := by
  have hm : Measurable (openRightUnmarkedLogWeight k n z) := by
    change Measurable ((fun p : ℂ × (Fin n → ℝ) ↦ openRightUnmarkedLogWeight k n p.1 p.2) ∘
      (fun y ↦ (z,y)))
    exact (measurable_openRightUnmarkedLogWeight k n).comp (measurable_const.prodMk measurable_id)
  exact (measurePreserving_openPathCumulativeLog n).lintegral_comp hm

/-- The partition is strictly positive, so comparison with a single
vanishing reference value would force a contradiction. -/
theorem openRightComparisonReference_pos (k : ℕ) (z : ℂ) (x : Fin n → ℝ) :
    0<openRightComparisonReference (0:Fin (k+1)) z x := by
  let a : Fin (k+1) := 0
  refine lt_of_le_of_ne (openRightComparisonReference_nonneg a z x) fun hx ↦ ?_
  have hzero (y : Fin n → ℝ) : openRightUnmarkedIncrementWeight k n z y=0 := by
    let μ := pinnedProfileMass (openPathCumulativeLog y)
    have hy := openRightComparisonReference_le a z y x
    rw [← hx,mul_zero] at hy
    have hr := expectedOpenInvariantJacobian_le_openRightComparisonJacobian a z μ
      (pinnedProfileMass_pos _)
    rw [openRightComparisonJacobian_eq_reference (Nat.succ_pos k),
      le_antisymm hy (openRightComparisonReference_nonneg a z y),zero_div,
      ENNReal.ofReal_zero,mul_zero] at hr
    unfold openRightUnmarkedIncrementWeight openRightUnmarkedLogWeight
    exact mul_eq_zero.mpr (.inr (bot_unique hr))
  have hp := (openPinnedProfilePartition_pos_ne_top k n z).1
  rw [← openRightIncrement_partition] at hp
  simp_rw [hzero,lintegral_zero] at hp
  exact hp.false

set_option maxHeartbeats 1000000 in
theorem openRightIncrement_gibbs_comparison (k n : ℕ) (hz : ‖z‖≤1) :
    ∃ H : (Fin n → ℝ) → ℝ, Measurable H ∧
      (∀ e x t,H x-H (openPathCoordinateShift x e t)≤18*|t|) ∧
      ∀ y, openRightUnmarkedIncrementWeight k n z y ≤
        (n+1:ℕ)*openPathGibbsWeight (fun _ ↦ ‖z‖^2) (k+1:ℕ) H y ∧
        openPathGibbsWeight (fun _ ↦ ‖z‖^2) (k+1:ℕ) H y ≤
          ENNReal.ofReal (8*(k+1:ℕ))*openRightUnmarkedIncrementWeight k n z y := by
  let W := k+1
  let a : Fin W := 0
  let F := openRightComparisonReference a z (n:=n)
  let S := openRightStandardization a n
  let C := openFullActionConstant W (n+1) z
  let H (y : Fin n → ℝ) := Real.log (C*(F y/S))
  have hW : 0<W := Nat.succ_pos k
  have hS : 0<S := openRightStandardization_pos hW a n
  have hC : 0<C := openFullActionConstant_pos hW (n+1) z
  have hp (y : Fin n → ℝ) : 0<C*(F y/S) :=
    mul_pos hC (div_pos (openRightComparisonReference_pos k z y) hS)
  have hm : Measurable H := Real.measurable_log.comp
    (measurable_const.mul ((measurable_openRightComparisonReference hW a z).div_const S))
  refine ⟨H,hm,?_,?_⟩
  · intro e x t
    let y := openPathCoordinateShift x e t
    have hxy := openRightComparisonReference_le a z x y
    rw [sum_abs_openPathCoordinateShift] at hxy
    have hu : C*(F x/S)≤Real.exp (18*|t|)*(C*(F y/S)) := by
      rw [mul_left_comm (Real.exp _),← mul_div_assoc (Real.exp _)]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hxy hS.le) hC.le
    apply sub_le_iff_le_add.mpr
    rw [← Real.log_exp (18*|t|)]
    exact (Real.log_le_log (hp x) hu).trans_eq (Real.log_mul (Real.exp_pos _).ne' (hp y).ne')
  intro y
  let μ := pinnedProfileMass (openPathCumulativeLog y)
  let E := ENNReal.ofReal (C*Real.exp (-(W:ℝ)*openPathPotential (fun _ ↦ ‖z‖^2) y))
  have hU : openRightUnmarkedIncrementWeight k n z y=E*expectedOpenInvariantJacobian z
      (alignedVector a μ) := by
    unfold openRightUnmarkedIncrementWeight openRightUnmarkedLogWeight
    dsimp only
    rw [pathLogMassIncrements_pinnedProfileMass]
  have hG : openPathGibbsWeight (fun _ ↦ ‖z‖^2) (k+1:ℕ) H y =
      E*openRightComparisonJacobian a z μ := by
    unfold openPathGibbsWeight H E
    rw [Real.exp_add,Real.exp_log (hp y),openRightComparisonJacobian_eq_reference hW,
      ← ENNReal.ofReal_mul (mul_nonneg hC.le (Real.exp_nonneg _))]
    apply congrArg ENNReal.ofReal
    unfold F W S
    ring
  rw [hU,hG,mul_left_comm ((n+1:ℕ):ℝ≥0∞),mul_left_comm (ENNReal.ofReal (8*(k+1:ℕ)))]
  exact ⟨mul_le_mul' le_rfl (expectedOpenInvariantJacobian_le_openRightComparisonJacobian
    a z μ (pinnedProfileMass_pos _)),mul_le_mul' le_rfl
    (openRightComparisonJacobian_le_expectedOpenInvariantJacobian hW a z hz μ (pinnedProfileMass_pos _))⟩

set_option maxHeartbeats 650000 in
/-- The measurable score event has a Gaussian tail with a polynomial
prefactor, uniformly in the spectral parameter. -/
theorem openRightIncrement_score_tail (k n : ℕ) (hz : ‖z‖≤1) {u : ℝ} (hu : 0≤u) :
    (∫⁻ y in {y | ∃ e, 18/(k+1:ℕ)+Real.sqrt (44*u/(k+1:ℕ)) <
      |openPathEdgeScore (fun _ ↦ ‖z‖^2) y e|},openRightUnmarkedIncrementWeight k n z y) ≤
      ((n+1:ℕ)*ENNReal.ofReal (8*(k+1:ℕ))*(n*ENNReal.ofReal (2*Real.exp (-u))))*
        openPinnedProfilePartition k n z := by
  obtain ⟨H,hH,hLip,h⟩ := openRightIncrement_gibbs_comparison k n hz
  let q := fun _ : Fin (n+1) ↦ ‖z‖^2
  let V := openPathGibbsWeight q (k+1:ℕ) H
  let U := openRightUnmarkedIncrementWeight k n z
  let A := ((n+1:ℕ):ℝ≥0∞)
  let B := ENNReal.ofReal (8*(k+1:ℕ))
  let T := n*ENNReal.ofReal (2*Real.exp (-u))
  have hU : Measurable U := by
    change Measurable ((fun p : ℂ × (Fin n → ℝ) ↦ openRightUnmarkedIncrementWeight k n p.1 p.2) ∘
      (fun y ↦ (z,y)))
    exact (measurable_openRightUnmarkedIncrementWeight k n).comp (measurable_const.prodMk measurable_id)
  have hV : Measurable V := measurable_openPathGibbsWeight q _ hH
  have hq : ‖z‖^2≤1 := by nlinarith [norm_nonneg z]
  have ht := openPathGibbs_anyTail_le (q:=q) (fun _ ↦ sq_nonneg _) (fun _ ↦ hq)
    (show (0:ℝ)<(k+1:ℕ) by positivity) volume hH hLip hu
  have hc : (∫⁻ y,V y)≤B*openPinnedProfilePartition k n z := by
    rw [← openRightIncrement_partition,← lintegral_const_mul _ hU]
    exact lintegral_mono fun y ↦ (h y).2
  let S := {y | ∃ e, 18/(k+1:ℕ)+Real.sqrt (44*u/(k+1:ℕ)) < |openPathEdgeScore q y e|}
  change (∫⁻ y in S, U y)≤A*B*T*openPinnedProfilePartition k n z
  calc
    _ ≤ ∫⁻ y in S,A*V y := lintegral_mono fun y ↦ (h y).1
    _ = A*(∫⁻ y in S,V y) := lintegral_const_mul _ hV
    _ ≤ A*(T*(B*openPinnedProfilePartition k n z)) :=
      mul_le_mul' le_rfl (ht.trans (mul_le_mul' le_rfl hc))
    _ = _ := by ac_rfl

end NHBandPoisson
