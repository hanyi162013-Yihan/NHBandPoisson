module

public import NHBandPoisson.GinibrePositiveFrameCone

/-! A fixed excess in the unmarked action gives explicit exponential suppression. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal ComplexOrder

namespace NHBandPoisson

variable {k n : ℕ}
local notation "I" => Fin (n+1)
local notation "X" => HermitianMatrixCoordinates k
local notation "M" => Matrix (Fin k) (Fin k) ℂ

theorem lintegral_ginibrePositiveFrameConeWeight_le_of_action_gap
    (W w : ℕ) {q c t : ℝ} (hq : 0≤q) (hc : 0≤c)
    (hWidth : ((6*w:ℕ):ℝ)+c≤(1-q)*W)
    {S : Set (Fin n → X)} (hS : MeasurableSet S)
    (hGap : ∀ y ∈ S, (∀ i, (hermitianMatrixOfCoordinates (y i)).PosDef) →
      t≤frameMassAction (anchoredConeField y)
        (frameMassThreePointAverage (finRotate (n+1)) (anchoredConeField y))) :
    (∫⁻ y in S, ginibrePositiveFrameConeWeight W q (anchoredConeField y)
        ∂Measure.pi (fun _ : Fin n ↦ hermitianConeMeasure k)) ≤
      ENNReal.ofReal (Real.exp (-c*t)) *
        (∫⁻ x : X, hermitianConePairWeight w 1 (hermitianMatrixOfCoordinates x)
          ∂hermitianConeMeasure k)^n := by
  let μ := Measure.pi (fun _ : Fin n ↦ hermitianConeMeasure k)
  let f (y : Fin n → X) := ginibrePositiveFrameConeWeight W q (anchoredConeField y)
  let g (y : Fin n → X) := hermitianConeOpenPathWeight w (1:M) y
  let d := ENNReal.ofReal (Real.exp (-c*t))
  rw [← lintegral_indicator hS]
  calc
    (∫⁻ y, S.indicator f y ∂μ) ≤ ∫⁻ y, d*g y ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_hermitianConeMeasure_pi_posDef n k] with y hy
      by_cases hyS : y ∈ S
      · rw [indicator_of_mem hyS]
        let B := anchoredConeField y
        let C := frameMassThreePointAverage (finRotate (n+1)) B
        have hB (i : I) : (B i).PosDef := Fin.cases Matrix.PosDef.one (fun j ↦ hy j) i
        have hG : 0≤frameMassAction B C := frameMassAction_threePoint_nonneg _ _ hB
        have hA := frameMassMarkedAction_lower_bound B C hB
          (frameMassThreePointAverage_posDef _ _ hB) hq
        have hE : -(W:ℝ)*frameMassMarkedAction B C q ≤
            -c*t-((6*w:ℕ):ℝ)*frameMassAction B C := by
          have h₁ := mul_le_mul_of_nonpos_left hA (neg_nonpos.mpr (Nat.cast_nonneg W))
          have h₂ := mul_le_mul_of_nonneg_right hWidth hG
          have h₃ := mul_le_mul_of_nonneg_left (hGap y hyS hy) hc
          nlinarith only [h₁,h₂,h₃]
        calc
          f y ≤ ENNReal.ofReal (Real.exp (-c*t-((6*w:ℕ):ℝ)*frameMassAction B C)) :=
            ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hE)
          _ = d * ENNReal.ofReal (Real.exp (-((6*w:ℕ):ℝ)*frameMassAction B C)) := by
            rw [sub_eq_add_neg,← neg_mul,Real.exp_add,ENNReal.ofReal_mul (Real.exp_nonneg _)]
          _ ≤ d*g y := mul_le_mul_of_nonneg_left
            (exp_neg_mul_frameMassAction_anchor_le_openPath (6*w) w n Matrix.PosDef.one y hy le_rfl) (show 0≤d from zero_le)
      · rw [indicator_of_notMem hyS]
        exact zero_le
    _ = _ := by
      unfold d g μ
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_hermitianConeOpenPathWeight w n Matrix.PosDef.one]

end NHBandPoisson
