module

public import NHBandPoisson.GinibrePositiveFrameActionTail
public import NHBandPoisson.GinibreConePairMassStirling

/-! The action tail retains the Gaussian scale in every free positive-frame coordinate. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal ComplexOrder

namespace NHBandPoisson

variable {k n : ℕ}
local notation "X" => HermitianMatrixCoordinates k

theorem lintegral_ginibrePositiveFrameConeWeight_actionTail_gaussianScale
    (W w : ℕ) (hw : k<w) (hkw : 2*k≤w) {q c t : ℝ} (hq : 0≤q) (hc : 0≤c)
    (hWidth : ((6*w:ℕ):ℝ)+c≤(1-q)*W)
    {S : Set (Fin n → X)} (hS : MeasurableSet S)
    (hGap : ∀ y ∈ S, (∀ i, (hermitianMatrixOfCoordinates (y i)).PosDef) →
      t≤frameMassAction (anchoredConeField y)
        (frameMassThreePointAverage (finRotate (n+1)) (anchoredConeField y))) :
    let C := ginibreConePairLogConstant k+15*(k:ℝ)*((k:ℝ)^2+1)
    (∫⁻ y in S, ginibrePositiveFrameConeWeight W q (anchoredConeField y)
        ∂Measure.pi (fun _ : Fin n ↦ hermitianConeMeasure k)) ≤
      ENNReal.ofReal (Real.exp (-c*t+(n:ℝ)*C) * (w:ℝ)^(-((k:ℝ)^2/2)*(n:ℝ))) := by
  dsimp only
  let C := ginibreConePairLogConstant k+15*(k:ℝ)*((k:ℝ)^2+1)
  let R := Real.exp C * (w:ℝ)^(-((k:ℝ)^2/2))
  have hR : 0≤R := by unfold R; positivity
  have hw' : 0<(w:ℝ) := by exact_mod_cast (Nat.zero_le k).trans_lt hw
  refine (lintegral_ginibrePositiveFrameConeWeight_le_of_action_gap W w hq hc hWidth hS hGap).trans ?_
  change ENNReal.ofReal (Real.exp (-c*t))*(ginibreConePairMass k w)^n ≤ _
  have hI : ginibreConePairMass k w ≤ ENNReal.ofReal R := ginibreConePairMass_le_gaussian_scale hw hkw
  calc
    _ ≤ ENNReal.ofReal (Real.exp (-c*t))*(ENNReal.ofReal R)^n := by gcongr
    _ = _ := by
      rw [← ENNReal.ofReal_pow hR, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      congr 1
      unfold R
      rw [mul_pow,← Real.exp_nat_mul,← mul_assoc,← Real.exp_add,
        ← Real.rpow_natCast,← Real.rpow_mul hw'.le]

end NHBandPoisson
