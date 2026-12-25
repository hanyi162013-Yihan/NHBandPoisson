module

public import NHBandPoisson.CrossoverBulkPositiveDeterminantSector
public import NHBandPoisson.CrossoverBulkStrictReserve

/-! A positive-sector envelope uniform in the strict Schur entries
allows the reserved strict Gaussian integral to be taken first. -/

@[expose] public noncomputable section

open MeasureTheory Matrix Set
open scoped BigOperators ENNReal

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "Y[" k "," l "]" => Fin l→HermitianMatrixCoordinates (k+1)
local notation "T[" k "]" => FlagLowerEntry (k+1)→ℂ

set_option maxHeartbeats 7600000 in
theorem lintegral_crossoverBulkPositiveStrictSector_le {k l : ℕ}
    (hL : 3≤l+1) {W H η θ B ε : ℝ}
    (hW : 0<W) (hH : (l+1:ℝ)/W≤H) (hη : 0<η) (hθ : 0≤θ)
    (hθ' : 2*θ*(k+1:ℝ)*H/3≤η/2) (hB : 0≤B) (hScale : W*(l+1:ℝ)*ε^2=1)
    (z : F[k]→ℂ) (D : M[k]) (hD : ginibreHilbertSchmidtSq D≤B)
    (a : ℂ) (S : Set Y[k,l]) (hS : MeasurableSet S) (p g : Y[k,l]→ℝ≥0∞)
    (hDom : ∀ y∈S, ∀ t : T[k],
      let x := crossoverSourcePositiveHaarChartBack y
      let C := schurFlagUpperOfSpectral z t
      crossoverSourcePositiveTranslatedHaarWeight W a C y *
        ENNReal.ofReal (Real.exp (W*η*ginibreRingPhysicalSchurCost x C))*p y ≤ g y) :
    let N := (l+1:ℝ)*W
    let s := ENNReal.ofReal (N/Real.pi)^Fintype.card (FlagLowerEntry (k+1))
    let b := ENNReal.ofReal (Real.exp (θ*(2*(k+1:ℝ)*H*B))*
      (2*((l+1:ℝ)*(k+1:ℝ))/η)^Fintype.card (FlagLowerEntry (k+1)))
    s * (∫⁻ y in S, ∫⁻ t : T[k],
      let x := crossoverSourcePositiveHaarChartBack y
      let C := schurFlagUpperOfSpectral z t
      let V := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
      let R := ginibreRingSpatialResidualBySite V ((ε:ℂ)⁻¹ • C) D 0 ε
      crossoverSourcePositiveTranslatedHaarWeight W a C y *
        ENNReal.ofReal (Real.exp (θ*((l+1:ℝ)*ginibreComplexFrobeniusSq R))) * p y) ≤
    b*(∫⁻ y in S,g y) := by
  intro N s b
  have hs : s≠⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hb : b≠⊤ := ENNReal.ofReal_ne_top
  have hb₀ : b≠0 := (ENNReal.ofReal_pos.mpr (by positivity : 0 <
      Real.exp (θ*(2*(k+1:ℝ)*H*B))*
        (2*((l+1:ℝ)*(k+1:ℝ))/η)^Fintype.card (FlagLowerEntry (k+1)))).ne'
  rw [← lintegral_const_mul' _ _ hs,← lintegral_const_mul' _ _ hb]
  apply setLIntegral_mono' hS
  intro y hy
  by_cases hg : g y=⊤
  · rw [hg,ENNReal.mul_top hb₀]
    exact le_top
  let x := crossoverSourcePositiveHaarChartBack y
  let C (t : T[k]) := schurFlagUpperOfSpectral z t
  let V := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
  let R (t : T[k]) := ginibreRingSpatialResidualBySite V ((ε:ℂ)⁻¹ • C t) D 0 ε
  let u (t : T[k]) := W*η*ginibreRingPhysicalSchurCost x (C t)
  let v (t : T[k]) := θ*((l+1:ℝ)*ginibreComplexFrobeniusSq (R t))
  let w (t : T[k]) := crossoverSourcePositiveTranslatedHaarWeight W a (C t) y
  have hPoint (t : T[k]) : w t*ENNReal.ofReal (Real.exp (v t))*p y ≤
      g y*ENNReal.ofReal (Real.exp (v t-u t)) := by
    have hEq : ENNReal.ofReal (Real.exp (v t)) =
        ENNReal.ofReal (Real.exp (u t))*ENNReal.ofReal (Real.exp (v t-u t)) := by
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add,show u t+(v t-u t)=v t by ring]
    rw [hEq,← mul_assoc]
    have hBound : w t*ENNReal.ofReal (Real.exp (u t))*p y ≤ g y := hDom y hy t
    exact (le_of_eq (by ac_rfl)).trans (mul_le_mul' hBound le_rfl)
  have hInt := lintegral_mono (μ:=volume) hPoint
  rw [lintegral_const_mul' _ _ hg] at hInt
  have hStrict : s*(∫⁻ t : T[k],ENNReal.ofReal (Real.exp (v t-u t)))≤b :=
    lintegral_crossoverBulkStrictReserve_le hL x hW hH hη hθ hθ' hB hScale z D hD
  exact (mul_le_mul' (a:=s) le_rfl hInt).trans
    ((le_of_eq (by ac_rfl)).trans (mul_le_mul' hStrict le_rfl))

end NHBandPoisson
