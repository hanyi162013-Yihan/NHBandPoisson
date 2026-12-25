module

public import NHBandPoisson.GinibrePositiveFrameGaussianTail
public import NHBandPoisson.GinibreFlatPositiveFrameStirling

/-! The integrated positive-frame action tail relative to the flat saddle volume. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal ComplexOrder

namespace NHBandPoisson

variable {k n : ℕ}
local notation "X" => HermitianMatrixCoordinates k

def ginibreFrameTailRate (k : ℕ) (a : ℝ) : ℝ :=
  ginibreConePairLogConstant k+15*(k:ℝ)*((k:ℝ)^2+1) -
    ginibreWishartLogConstant k-((k:ℝ)^2/2)*Real.log a

theorem lintegral_ginibrePositiveFrameConeWeight_actionTail_le_gaussianVolume
    (W w : ℕ) (hW : 0<W) (hw : k<w) (hkw : 2*k≤w) {a q c t : ℝ} (ha : 0<a)
    (haW : a*(W:ℝ)≤w) (hq : 0≤q) (hc : 0≤c)
    (hWidth : ((6*w:ℕ):ℝ)+c≤(1-q)*W)
    {S : Set (Fin n → X)} (hS : MeasurableSet S)
    (hGap : ∀ y ∈ S, (∀ i, (hermitianMatrixOfCoordinates (y i)).PosDef) →
      t≤frameMassAction (anchoredConeField y)
        (frameMassThreePointAverage (finRotate (n+1)) (anchoredConeField y))) :
    (∫⁻ y in S, ginibrePositiveFrameConeWeight W q (anchoredConeField y)
        ∂Measure.pi (fun _ : Fin n ↦ hermitianConeMeasure k)) ≤
      ENNReal.ofReal (ginibreFlatPositiveFrameGaussianVolume k (n+1) W*
        Real.exp (-c*t+(n:ℝ)*ginibreFrameTailRate k a)) := by
  let C := ginibreConePairLogConstant k+15*(k:ℝ)*((k:ℝ)^2+1)
  let d := (k:ℝ)^2/2
  let f := Real.exp (-c*t+(n:ℝ)*C)*(w:ℝ)^(-d*(n:ℝ))
  let g := ginibreFlatPositiveFrameGaussianVolume k (n+1) W
  let R := Real.exp (-c*t+(n:ℝ)*ginibreFrameTailRate k a)
  have hw' : (0:ℝ)<w := by exact_mod_cast (Nat.zero_le k).trans_lt hw
  have hW' : (0:ℝ)<W := by exact_mod_cast hW
  have hf : 0<f := by unfold f; positivity
  have hg : 0<g := ginibreFlatPositiveFrameGaussianVolume_pos _ (Nat.succ_pos _) hW
  have hR : 0<R := by unfold R; positivity
  have hLog : Real.log a+Real.log (W:ℝ)≤Real.log w := by
    rw [← Real.log_mul ha.ne' hW'.ne']
    exact Real.log_le_log (mul_pos ha hW') haW
  have hN : 0≤d*(n:ℝ) := by unfold d; positivity
  have hL : 0≤d*Real.log (n+1:ℝ) := mul_nonneg (by unfold d; positivity)
    (Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) n]))
  refine (lintegral_ginibrePositiveFrameConeWeight_actionTail_gaussianScale W w hw hkw hq hc hWidth
    hS hGap).trans ?_
  change ENNReal.ofReal f ≤ ENNReal.ofReal (g*R)
  apply ENNReal.ofReal_le_ofReal
  apply (Real.log_le_log_iff hf (mul_pos hg hR)).mp
  rw [Real.log_mul hg.ne' hR.ne']
  unfold f g R
  rw [Real.log_mul (Real.exp_ne_zero _) (Real.rpow_pos_of_pos hw' _).ne',Real.log_exp,
    Real.log_rpow hw',Real.log_exp,log_ginibreFlatPositiveFrameGaussianVolume _ (Nat.succ_pos _) hW]
  unfold ginibreFlatPositiveFrameGaussianLog ginibreFrameTailRate
  push_cast
  have he := mul_le_mul_of_nonneg_left hLog hN
  dsimp only [d,C] at he ⊢
  dsimp only [d] at hL
  linarith only [he,hL]

end NHBandPoisson
