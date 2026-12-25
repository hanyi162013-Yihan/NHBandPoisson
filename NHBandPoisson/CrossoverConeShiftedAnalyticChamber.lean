module

public import NHBandPoisson.CrossoverConeOrbitalGaussianDensity
public import NHBandPoisson.CrossoverConeHeatLawIdentification

/-! The analytic chamber law at a distinct start is the identity
entrance law with the additive orbital shift weight and the reciprocal
initial Weyl factor. -/

public noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix.Norms.Elementwise ProbabilityTheory

namespace NHBandPoisson

local notation "V[" k "]" => Fin k → ℝ
local notation "Y[" k "]" => CrossoverWeylChamber k

@[expose] def crossoverConeAnalyticSourceWeight {k : ℕ} (T : ℝ) (x y : V[k]) : ℝ≥0∞ :=
  (ENNReal.ofReal (crossoverConeWeylRatio x))⁻¹ * crossoverConeOrbitalGaussianShiftWeight T x y

theorem measurable_crossoverConeAnalyticSourceWeight {k : ℕ} (T : ℝ) (x : V[k]) :
    Measurable (crossoverConeAnalyticSourceWeight T x) :=
  measurable_const.mul (measurable_crossoverConeOrbitalGaussianShiftWeight T x)

private theorem crossoverConeGaussianOrbitalFactor_source {k : ℕ} (T : ℝ) (x y : V[k]) :
    crossoverConeGaussianOrbitalFactor T x y =
      crossoverConeGaussianOrbitalFactor T 0 y * Real.exp (-(∑ i, (x i)^2)/(2*T)) := by
  unfold crossoverConeGaussianOrbitalFactor
  simp only [Pi.zero_apply,zero_pow (by decide : (2:ℕ)≠0),neg_zero,zero_div,Real.exp_zero,
    Finset.prod_const_one,mul_one,← Real.exp_sum,← Finset.sum_div,← Finset.sum_neg_distrib]

theorem crossoverConeContinuousRadialHeatKernel_source {k : ℕ} (T : ℝ) (x y : V[k]) :
    crossoverConeContinuousRadialHeatKernel T x y =
      crossoverConeContinuousRadialHeatKernel T 0 y *
        ((Real.exp (-(∑ i, (x i)^2)/(2*T))*ginibreOrbitalRealIntegral y (fun i ↦ x i/T)) /
          crossoverConeWeylRatio x) := by
  unfold crossoverConeContinuousRadialHeatKernel
  rw [crossoverConeGaussianOrbitalFactor_source T x y]
  unfold crossoverConeRadialHeatFactor
  rw [show (fun i : Fin k ↦ (0:V[k]) i/T) = 0 from by funext i; simp,
    ginibreOrbitalRealIntegral_zero_right,crossoverConeWeylRatio_zero,one_mul,mul_one]
  ring

private theorem crossoverConeWeylRadialDensity_source_of_strictMono {k : ℕ} {T : ℝ}
    (hT : 0<T) {x y : V[k]} (hx : StrictMono x) (hy : StrictMono y) :
    crossoverConeWeylRadialDensity T x y =
      crossoverConeIdentityRadialHeatDensity T y *
        ((Real.exp (-(∑ i, (x i)^2)/(2*T))*ginibreOrbitalRealIntegral y (fun i ↦ x i/T)) /
          crossoverConeWeylRatio x) := by
  have h := crossoverConeContinuousRadialHeatKernel_eq_of_strictMono hT hx hy
  rw [crossoverConeRadialHeatKernel_eq_radialDensity_div_volume] at h
  symm
  calc
    _ = crossoverConeContinuousRadialHeatKernel T x y * (crossoverConeWeylDenominator y)^2 := by
      unfold crossoverConeIdentityRadialHeatDensity
      rw [crossoverConeContinuousRadialHeatKernel_source T x y]
      ring
    _ = _ := by rw [h,div_mul_cancel₀ _ (pow_ne_zero _ (crossoverConeWeylDenominator_pos hy).ne')]

private theorem ofReal_crossoverConeWeylRadialDensity_source {k : ℕ} {T : ℝ}
    (hT : 0<T) {x : V[k]} (hx : StrictMono x) (y : V[k]) :
    ENNReal.ofReal (crossoverConeWeylRadialDensity T x y) =
      ENNReal.ofReal (crossoverConeIdentityRadialHeatDensity T y) *
        crossoverConeAnalyticSourceWeight T x (crossoverWeylChamberSort k y).val := by
  by_cases hy : Injective y
  · let z := y ∘ Tuple.sort y
    have hz : StrictMono z := (Tuple.monotone_sort y).strictMono_of_injective
      (hy.comp (Tuple.sort y).injective)
    have hC : (crossoverWeylChamberSort k y).val = z := crossoverWeylChamberSort_val hy
    rw [← crossoverConeWeylRadialDensity_perm_output T x y (Tuple.sort y),
      ← crossoverConeIdentityRadialHeatDensity_perm hT y (Tuple.sort y),hC]
    rw [crossoverConeWeylRadialDensity_source_of_strictMono hT hx hz,
      ENNReal.ofReal_mul (crossoverConeIdentityRadialHeatDensity_nonneg hT z)]
    congr 1
    unfold crossoverConeAnalyticSourceWeight crossoverConeOrbitalGaussianShiftWeight
    rw [← ENNReal.ofReal_inv_of_pos (crossoverConeWeylRatio_pos x),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (crossoverConeWeylRatio_pos x).le),div_eq_inv_mul]
  · rw [crossoverConeWeylRadialDensity_zero_of_output_collision T x hy]
    unfold crossoverConeIdentityRadialHeatDensity
    rw [crossoverConeWeylDenominator_eq_zero_of_not_injective hy]
    simp

set_option maxHeartbeats 1800000 in
theorem crossoverConeWeylChamberKernel_eq_identity_withSourceWeight {k : ℕ} {T : ℝ}
    (hT : 0<T) (x : Y[k]) :
    crossoverConeWeylChamberKernel k T x =
      (crossoverConeIdentityWeylChamberLaw (k := k) hT : Measure Y[k]).withDensity
        (fun y ↦ crossoverConeAnalyticSourceWeight T x.val y.val) := by
  let μ := Measure.pi (fun _ : Fin k ↦ (volume:Measure ℝ))
  let D := crossoverWeylChamberSort k
  let f (y : V[k]) := ENNReal.ofReal (crossoverConeIdentityRadialHeatDensity T y)
  let g (y : Y[k]) := crossoverConeAnalyticSourceWeight T x.val y.val
  let F (y : V[k]) := ENNReal.ofReal (crossoverConeWeylRadialDensity T x.val y)
  have hD : Measurable D := measurable_crossoverWeylChamberSort k
  have hf : Measurable f := by
    unfold f crossoverConeIdentityRadialHeatDensity
    let K (p : V[k] × V[k]) := crossoverConeContinuousRadialHeatKernel T p.1 p.2
    let e (y : V[k]) : V[k] × V[k] := (0,y)
    have he : Continuous e := continuous_const.prodMk continuous_id
    have hC : Continuous K := continuous_crossoverConeContinuousRadialHeatKernel (k := k) T
    have hK : Continuous (K ∘ e) := hC.comp he
    have hV : Continuous (crossoverConeWeylDenominator (k := k)) := by
      unfold crossoverConeWeylDenominator
      exact (continuous_matrix fun i j ↦ Real.continuous_exp.comp ((continuous_apply j).const_mul _)).matrix_det
    change Measurable (fun y : V[k] ↦ ENNReal.ofReal ((K ∘ e) y * crossoverConeWeylDenominator y ^ 2))
    exact (hK.mul (hV.pow 2)).measurable.ennreal_ofReal
  have hg : Measurable g := (measurable_crossoverConeAnalyticSourceWeight T x.val).comp measurable_subtype_coe
  have hEq : F = f*(g ∘ D) := by
    funext y
    exact ofReal_crossoverConeWeylRadialDensity_source hT x.property y
  rw [crossoverConeWeylChamberKernel_apply,crossoverConeWeylRadialKernel_apply]
  change (μ.withDensity F).map D = ((μ.withDensity f).map D).withDensity g
  rw [← map_withDensity_comp_measurable _ hD hg,hEq,withDensity_mul _ hf (hg.comp hD)]
  rfl

end NHBandPoisson
