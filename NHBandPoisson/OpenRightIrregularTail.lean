module

public import NHBandPoisson.OpenRightComparisonProfile
public import NHBandPoisson.OpenRightIncrementLaw
public import NHBandPoisson.KernelTransmissionDensity

/-! Appendix A.2 for the actual ordinary right-profile intensity.
The comparison factor is polynomial in the width and path length. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

set_option maxHeartbeats 1800000 in
theorem exists_openRightActual_irregularTail_le {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) :
    ∃ d : ℕ, ∃ c η W₀ : ℝ, 0<c ∧ 0<η ∧ 0<W₀ ∧
      ∀ k n, 2*d+2≤n → W₀≤((k+1:ℕ):ℝ) → ∀ z∈bulk δ,
      (∫⁻ y in {y | ¬OpenPathScoreRegular (fun _ ↦ ‖z‖^2) c y}, openRightUnmarkedIncrementWeight k n z y)≤
        (((n+1:ℕ):ℝ≥0∞)*ENNReal.ofReal (8*(k+1:ℕ))*
          (n*ENNReal.ofReal (2*Real.exp (-η*(k+1:ℕ)))))*(∫⁻ y, openRightUnmarkedIncrementWeight k n z y) := by
  obtain ⟨d,c,η,W₀,hc,hη,hW₀,hTail⟩ :=
    exists_openRightUnmarkedWeight_irregularTail_le hδ hδ' (show (0:ℝ)≤18 by norm_num)
  refine ⟨d,c,η,W₀,hc,hη,hW₀,?_⟩
  intro k n hn hW z hz
  let W := k+1
  let a : Fin W := 0
  let μ (y : Fin n → ℝ) := pinnedProfileMass (openPathCumulativeLog y)
  let q : Fin (n+1) → ℝ := fun _ ↦ ‖z‖^2
  let F := openRightComparisonReference a z (n:=n)
  let S := openRightStandardization a n
  let C := openFullActionConstant W (n+1) z
  let J (y : Fin n → ℝ) := expectedOpenInvariantJacobian z (alignedVector a (μ y))
  let E (y : Fin n → ℝ) := ENNReal.ofReal (C*Real.exp (-(W:ℝ)*openPathPotential q y))
  let U := openRightUnmarkedIncrementWeight k n z
  let R (y : Fin n → ℝ) := openRightComparisonJacobian a z (μ y)
  let A := ((n+1:ℕ):ℝ≥0∞)
  let B := ENNReal.ofReal (8*(W:ℝ))
  have hWp : 0<W := Nat.succ_pos _
  have hS : 0<S := openRightStandardization_pos hWp a n
  have hC : 0<C := openFullActionConstant_pos hWp (n+1) z
  have hU (y : Fin n → ℝ) : U y=E y*J y := by
    unfold U openRightUnmarkedIncrementWeight openRightUnmarkedLogWeight
    dsimp only
    rw [pathLogMassIncrements_pinnedProfileMass]
  have hR (y : Fin n → ℝ) : R y=ENNReal.ofReal (F y/S) :=
    openRightComparisonJacobian_eq_reference hWp a z y
  have hμ (y : Fin n → ℝ) (b : Fin (n+1)) : 0<μ y b := pinnedProfileMass_pos _ _
  have hA (y : Fin n → ℝ) : J y≤A*R y :=
    expectedOpenInvariantJacobian_le_openRightComparisonJacobian a z (μ y) (hμ y)
  have hB (y : Fin n → ℝ) : R y≤B*J y :=
    openRightComparisonJacobian_le_expectedOpenInvariantJacobian hWp a z
      (by have hz' : ‖z‖^2≤1-δ := hz; nlinarith [norm_nonneg z]) (μ y) (hμ y)
  by_cases h0 : F 0=0
  · have hF (y : Fin n → ℝ) : F y=0 := by
      have hy := openRightComparisonReference_le a z y 0
      change F y≤_*F 0 at hy
      rw [h0,mul_zero] at hy
      exact le_antisymm hy (openRightComparisonReference_nonneg a z y)
    have hZero (y : Fin n → ℝ) : U y=0 := by
      have hy := hA y
      rw [hR,hF,zero_div,ENNReal.ofReal_zero,mul_zero] at hy
      rw [hU,le_antisymm hy zero_le,mul_zero]
    change (∫⁻ y in _, U y)≤_
    simp_rw [hZero]
    simp
  · have hF (y : Fin n → ℝ) : 0<F y := by
      refine lt_of_le_of_ne (openRightComparisonReference_nonneg a z y) ?_
      intro he
      have hy := openRightComparisonReference_le a z 0 y
      change F 0≤_*F y at hy
      rw [← he,mul_zero] at hy
      exact h0 (le_antisymm hy (openRightComparisonReference_nonneg a z 0))
    let H (y : Fin n → ℝ) := Real.log (C*(F y/S))
    have hH : Measurable H := Real.measurable_log.comp
      (measurable_const.mul ((measurable_openRightComparisonReference hWp a z).div_const S))
    have hLip (i : Fin n) (x : Fin n → ℝ) (t : ℝ) :
        H x-H (openPathCoordinateShift x i t)≤18*|t| := by
      let y := openPathCoordinateShift x i t
      let L := 18*|t|
      have hComp := openRightComparisonReference_le a z x y
      rw [sum_abs_openPathCoordinateShift] at hComp
      have hLe : C*(F x/S)≤Real.exp L*(C*(F y/S)) := by
        have hb := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hComp hS.le) hC.le
        change _≤Real.exp L*_
        simpa only [mul_div_assoc,mul_left_comm C, mul_assoc] using hb
      have hp (u : Fin n → ℝ) : 0<C*(F u/S) := mul_pos hC (div_pos (hF u) hS)
      have hLog := Real.log_le_log (hp x) hLe
      rw [Real.log_mul (Real.exp_pos _).ne' (hp y).ne',Real.log_exp] at hLog
      change Real.log (C*(F x/S))-Real.log (C*(F y/S))≤L
      linarith only [hLog]
    have hV (y : Fin n → ℝ) : openPathGibbsWeight q (W:ℝ) H y=E y*R y := by
      unfold openPathGibbsWeight H E
      rw [Real.exp_add,Real.exp_log (mul_pos hC (div_pos (hF y) hS)),hR,
        ← ENNReal.ofReal_mul (mul_nonneg hC.le (Real.exp_nonneg _))]
      apply congrArg ENNReal.ofReal
      ring
    have hAV (y : Fin n → ℝ) : U y≤A*openPathGibbsWeight q (W:ℝ) H y := by
      rw [hU,hV,mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hA y) zero_le
    have hBV (y : Fin n → ℝ) : openPathGibbsWeight q (W:ℝ) H y≤B*U y := by
      rw [hU,hV,mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hB y) zero_le
    exact hTail k n hn hW z hz H hH hLip A B hAV hBV

end NHBandPoisson
