module

public import CrossoverArcPathTestCalibration
public import NHBandPoisson.CrossoverArcPalmLocationMoment

/-! The finite-matrix location-weighted cofactor density converges to
the corresponding integral of the conditional Palm second moment. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped NNReal ENNReal Topology

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "A" => AddCircle (1:ℝ)
local notation "H" => (AddCircle.haarAddCircle : Measure A)

theorem tendsto_crossoverArcIntervalCenterDensityPalmLocation
    {τ : ℝ} (hτ : 0<τ) (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
    (d : unitInterval) (a : ∀ n,Fin (l n+1)→ℂ) {B : ℝ} (hB : 0≤B) (ha : ∀ n i,‖a n i‖≤B)
    (f : P) (hf : ∀ t,0≤f t) (hf₁ : ∀ t,f t≤1) :
    let T : ℝ≥0 := ⟨3*τ/2,by positivity⟩
    let ψ (g : P) := crossoverArcPalmLocationTest f (unitIntervalNormalizedExponentialPath 1 g)
    Tendsto (fun n ↦ crossoverArcIntervalCenterDensityPathTest (k n) 0 d (a n) ψ) atTop
      (𝓝 (ENNReal.ofReal Real.pi⁻¹*
        ∫⁻ x : A,ENNReal.ofReal (f (crossoverRankOneMarkTimeIco x))*
          crossoverContinuumCofactorSecondMoment T (crossoverArcPalmCircleMark d) x ∂H)) := by
  intro T ψ
  have hψ : Continuous ψ := (continuous_crossoverArcPalmLocationTest f).comp
    (continuous_unitIntervalNormalizedExponentialPath 1)
  have hlim := tendsto_crossoverArcIntervalCenterDensityPathTest hτ l k hl hk hLen hRatio 0 d
    a hB ha ψ hψ (fun p ↦ crossoverArcPalmLocationTest_nonneg f (unitIntervalNormalizedExponentialPath 1 p))
    (fun p ↦ crossoverArcPalmLocationTest_le_one f (unitIntervalNormalizedExponentialPath 1 p))
  have hT : 0 < T := by exact_mod_cast (show (0:ℝ)<3*τ/2 by positivity)
  change Tendsto (fun n ↦ crossoverArcIntervalCenterDensityPathTest (k n) 0 d (a n) ψ) atTop
    (𝓝 (ENNReal.ofReal (Real.pi⁻¹*(crossoverArcContinuumPathTestMoment T d 0
      (fun p ↦ (crossoverArcPalmLocationTest f (unitIntervalNormalizedExponentialPath 1 p):ℂ))).re))) at hlim
  rw [ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le),
    ofReal_crossoverArcContinuumPathTestMoment_zero_re_eq_location T hT d f hf hf₁] at hlim
  exact hlim

end NHBandPoisson
