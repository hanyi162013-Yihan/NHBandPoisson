module

public import NHBandPoisson.CrossoverCanonicalPinGlobalAverage

/-! Vanishing of the zero-mark, rank-two squared determinant freezing
error along growing bandwidths at bounded aspect ratio. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory
open scoped Topology ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "M" => Matrix (Fin 2) (Fin 2) ℂ
local notation "J[" l "]" => Fin (l+1)
local notation "U[" l "]" => (GinibreHermitianComponent 2 → RingIncrements (l+1))

def canonicalRankTwoCentralFreezingError (l W : ℕ)
    (x : (J[l] → M) → U[l]) (Y : (J[l] → M) → J[l] → ComplexUnitary (Fin 2)) : ℝ≥0∞ :=
  let B R := ginibreNormalizeSchurMassField (anchoredConeField (ginibreFrameClosedAnchoredReadout (x R)))
  let Q R := ginibreGramBlockAmplitude (B R)
  let U R := ginibreGramBlockComplement (B R)
  let H : M := !![0,1;0,0]
  let P R := ginibreRingPhysicalSchurCost (x R) H
  let C (R : J[l] → M) := crossoverSchurPinSpecialMatrix 0 0 (Q R) (U R) R (Y R)
  let μ := Measure.pi (fun _ : J[l] ↦ ginibreScaledWishartLaw (W:ℝ) W 2)
  ∫⁻ R, ∫⁻ u : ℂ, ENNReal.ofReal
    |‖ginibreRingSpecialRadialFactor 0 (u • H) (Q R) (U R) R (Y R)‖^2-‖(C R).det‖^2|
    ∂crossoverSchurPinGaussian ((W:ℝ)*P R) ∂μ

theorem tendsto_canonicalRankTwoCentralFreezingError {l W : ℕ → ℕ} (D : ℝ)
    (hW : Tendsto W atTop atTop) (hL : ∀ᶠ n in atTop, 3 ≤ l n + 1)
    (hD : ∀ᶠ n in atTop, (l n + 1 : ℝ) / (W n : ℝ) ≤ D)
    (x : ∀ n, (J[l n] → M) → U[l n])
    (Y : ∀ n, (J[l n] → M) → J[l n] → ComplexUnitary (Fin 2)) :
    Tendsto (fun n ↦ canonicalRankTwoCentralFreezingError (l n) (W n) (x n) (Y n)) atTop (𝓝 0) := by
  let η := Real.exp (-1)/2
  have he := Real.exp_pos (-1)
  have h1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hη : 0<η := by dsimp [η]; positivity
  have hsmall : η^2≤1/4 := by dsimp [η]; nlinarith [mul_nonneg he.le (sub_nonneg.mpr h1)]
  have hcap : η^2≤Real.exp (-1) := by dsimp [η]; nlinarith [mul_nonneg he.le (sub_nonneg.mpr h1)]
  obtain ⟨K,_,hK⟩ := exists_canonicalRankTwo_centered_pin_global_average D hη hsmall hcap
  have hWR : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hW
  have hu : Tendsto (fun n ↦ K/(W n:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hWR
  have htop : Tendsto (fun n ↦ ENNReal.ofReal (K/(W n:ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop (.of_forall fun _ ↦ zero_le)
  filter_upwards [hL,hD,hW.eventually_ge_atTop 4096,hWR.eventually_ge_atTop (2*((4/3:ℝ)*η⁻¹^2))] with n hn hd hw hb
  exact hK hn hw hb hd (x n) (Y n)

end NHBandPoisson
