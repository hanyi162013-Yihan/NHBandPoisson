module

public import PeriodicBands.PrincipalOutsideEnergy
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The entropy-free principal replacement rate vanishes in long-ring limits -/

@[expose] public section
noncomputable section
open MeasureTheory EllipticLaw Filter
open scoped Topology
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

def principalSchurGeometry (s : Set ℂ) (V : ℝ) : ℝ :=
  volume.real s * (V + Real.log 2) + (∫ z in s, ‖z‖ ^ 2) + Real.sqrt (2 * Real.pi * volume.real s)

def principalReplacementEnvelope (c : ℝ) (s : Set ℂ) (V : ℝ) (w N : ℕ) : ℝ :=
  volume.real s * c * ((w : ℝ) / N) + (c * (1 + Real.log w) / w) * principalSchurGeometry s V +
    volume.real s / N + Real.sqrt (volume.real s * (2 * min 1 (c / Real.sqrt w)) * (4 * potentialAreaSquareBudget s V))

theorem principal_schur_geometry_linear_bound (s : Set ℂ) (V T : ℝ) (w m : ℕ)
    (hT : T ≤ V * (w + m : ℕ)) :
    volume.real s * (T + (w : ℝ) * Real.log 2) +
      ((w : ℝ) / 2 + m) * (∫ z in s, ‖z‖ ^ 2) + (m : ℝ) * Real.sqrt (2 * Real.pi * volume.real s) ≤
      (w + m : ℕ) * principalSchurGeometry s V := by
  have hArea := measureReal_nonneg (μ := volume) (s := s)
  have hLog : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
  have hZ : 0 ≤ ∫ z in s, ‖z‖ ^ 2 := integral_nonneg (fun _ => sq_nonneg _)
  have hSqrt := Real.sqrt_nonneg (2 * Real.pi * volume.real s)
  have hW : (0 : ℝ) ≤ w := Nat.cast_nonneg _
  have hM : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hMean := mul_le_mul_of_nonneg_left hT hArea
  have hLogExtra := mul_nonneg (mul_nonneg hArea hM) hLog
  have hZExtra := mul_nonneg (hW) hZ
  have hSqrtExtra := mul_nonneg hW hSqrt
  simp only [Nat.cast_add] at hT hMean ⊢
  unfold principalSchurGeometry
  nlinarith

theorem principal_replacement_envelope_tendsto
    (c : ℝ) (s : Set ℂ) (V : ℝ) (w N : ℕ → ℕ)
    (hw : Tendsto w atTop atTop) (hN : Tendsto N atTop atTop)
    {r : ℝ} (hRatio : Tendsto (fun n => (w n : ℝ) / N n) atTop (nhds r)) :
    Tendsto (fun n => principalReplacementEnvelope c s V (w n) (N n)) atTop (nhds (volume.real s * c * r)) := by
  have hW : Tendsto (fun n => (w n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hw
  have hSqrt : Tendsto (fun n => Real.sqrt (w n : ℝ)) atTop atTop := Real.tendsto_sqrt_atTop.comp hW
  have hFail : Tendsto (fun n => c / Real.sqrt (w n : ℝ)) atTop (nhds 0) := tendsto_const_nhds.div_atTop hSqrt
  have hOne : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 1) := tendsto_const_nhds
  have hMin : Tendsto (fun n => min 1 (c / Real.sqrt (w n : ℝ))) atTop (nhds 0) := by
    simpa only [min_eq_right (by norm_num : (0 : ℝ) ≤ 1)] using hOne.min hFail
  have hBad := (((hMin.const_mul 2).const_mul (volume.real s)).mul_const (4 * potentialAreaSquareBudget s V)).sqrt
  have hLog : Tendsto (fun n => Real.log (w n : ℝ) / w n) atTop (nhds 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hW
  have hInv : Tendsto (fun n => (1 : ℝ) / w n) atTop (nhds 0) := tendsto_const_nhds.div_atTop hW
  have hCoefficient : Tendsto (fun n => c * (1 + Real.log (w n : ℝ)) / w n) atTop (nhds 0) := by
    have h := (hInv.add hLog).const_mul c
    simpa only [zero_add, mul_zero, ← add_div, mul_div_assoc] using h
  have hSmall : Tendsto (fun n => volume.real s / N n) atTop (nhds 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (volume.real s)).comp hN
  have hAll := (((hRatio.const_mul (volume.real s * c)).add (hCoefficient.mul_const (principalSchurGeometry s V))).add hSmall).add hBad
  simpa only [principalReplacementEnvelope, mul_zero, zero_mul, add_zero, Real.sqrt_zero] using hAll

theorem principal_replacement_envelope_tendsto_zero
    (c : ℝ) (s : Set ℂ) (V : ℝ) (w N : ℕ → ℕ)
    (hw : Tendsto w atTop atTop) (hN : Tendsto N atTop atTop)
    (hRatio : Tendsto (fun n => (w n : ℝ) / N n) atTop (nhds 0)) :
    Tendsto (fun n => principalReplacementEnvelope c s V (w n) (N n)) atTop (nhds 0) := by
  simpa only [mul_zero] using principal_replacement_envelope_tendsto c s V w N hw hN hRatio

theorem principal_replacement_envelope_uniform_long_ring
    {c : ℝ} (hc : 0 ≤ c) (s : Set ℂ) (V : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ᶠ w : ℕ in atTop, ∀ N : ℕ, A * w ≤ N →
      principalReplacementEnvelope c s V w N < δ := by
  have hRatio : Tendsto (fun n : ℕ => (n : ℝ) / n) atTop (nhds 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp [ne_of_gt (Nat.cast_pos.mpr (by omega : 0 < n))]
  have hDiag := principal_replacement_envelope_tendsto c s V (fun n => n) (fun n => n) tendsto_id tendsto_id hRatio
  have hRemainder : Tendsto (fun n : ℕ => principalReplacementEnvelope c s V n n - volume.real s * c) atTop (nhds 0) := by
    simpa only [mul_one, sub_self] using hDiag.sub_const (volume.real s * c)
  obtain ⟨A, hA⟩ := exists_nat_gt (max (2 : ℝ) (volume.real s * c / (δ / 2)))
  have hA2 : (2 : ℝ) < A := (le_max_left _ _).trans_lt hA
  have hANat : 2 ≤ A := by exact_mod_cast hA2.le
  have hApos : (0 : ℝ) < A := by linarith
  have hACost : volume.real s * c / A < δ / 2 := by
    apply (div_lt_iff₀ hApos).mpr
    have h := (div_lt_iff₀ (half_pos hδ)).mp ((le_max_right _ _).trans_lt hA)
    nlinarith
  refine ⟨A, hANat, ?_⟩
  filter_upwards [hRemainder.eventually (eventually_lt_nhds (half_pos hδ)), eventually_ge_atTop 1] with w hSmall hw1
  intro N hN
  have hwPos : 0 < w := by omega
  have hW : (0 : ℝ) < w := Nat.cast_pos.mpr hwPos
  have hWN : w ≤ N := (by nlinarith : w ≤ A * w).trans hN
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr (hwPos.trans_le hWN)
  have hRatioBound : (w : ℝ) / N ≤ 1 / (A : ℝ) := by
    apply (div_le_div_iff₀ hNR hApos).mpr
    have hCast : (A : ℝ) * w ≤ N := by exact_mod_cast hN
    nlinarith
  have hLeading := mul_le_mul_of_nonneg_left hRatioBound
    (mul_nonneg (measureReal_nonneg (μ := volume) (s := s)) hc)
  have hAreaInv : volume.real s / N ≤ volume.real s / w :=
    div_le_div_of_nonneg_left (measureReal_nonneg (μ := volume) (s := s)) hW (by exact_mod_cast hWN)
  have hWne : (w : ℝ) ≠ 0 := ne_of_gt hW
  unfold principalReplacementEnvelope at hSmall ⊢
  rw [div_self hWne, mul_one] at hSmall
  have hLeadingSmall : volume.real s * c * ((w : ℝ) / N) < δ / 2 := by
    calc
      _ ≤ volume.real s * c * (1 / (A : ℝ)) := hLeading
      _ = volume.real s * c / A := by ring
      _ < _ := hACost
  linarith

end PeriodicBands
