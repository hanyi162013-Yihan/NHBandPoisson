module

public import NHBandPoisson.CrossoverArcPairedBridgeProduct
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! The disjoint-increment moment gives a uniform L² bound on a
single marked bridge product. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)

theorem crossoverArc_lpNorm_two_eq_sqrt_integral {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {μ : Measure X} {f : X→E} (hf : AEStronglyMeasurable f μ) :
    lpNorm f 2 μ=Real.sqrt (∫ x,‖f x‖^2 ∂μ) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num : (2:ℝ≥0∞)≠0)
    (by simp : (2:ℝ≥0∞)≠∞) hf,Real.sqrt_eq_rpow]
  norm_num

theorem memLp_and_lpNorm_crossoverArcPairedBridgeProduct_nat_le
    {I : Type*} [Fintype I] {T : ℝ} (hT : 0≤T) (a b : I→unitInterval)
    (h : unitInterval→ℂ) (hh : ∀ x,‖h x‖≤1) (m : ℤ)
    (k : ℕ) (hk : 0<k)
    (hVar : variance (crossoverArcBridgeIncrementSum a b)
      (crossoverBrownianBridgePathLaw T)≤T/4) :
    let μ := (crossoverBrownianBridgePathLaw T : Measure P)
    let F := crossoverArcPairedBridgeProduct a b h m
    MemLp F (k:ℝ≥0∞) (μ.prod μ) ∧ lpNorm F (k:ℝ≥0∞) (μ.prod μ)≤Real.exp (T/8*k) := by
  intro μ F
  have hF : AEStronglyMeasurable F (μ.prod μ) :=
    (continuous_crossoverArcPairedBridgeProduct a b h m).aestronglyMeasurable
  have h := integrable_and_integral_crossoverArcPairedBridgeProduct_norm_pow_le hT a b h hh m k hVar
  have hk₀ : (k:ℝ≥0∞)≠0 := by exact_mod_cast hk.ne'
  have hkTop : (k:ℝ≥0∞)≠∞ := by simp
  have hR : 0<(k:ℝ) := by exact_mod_cast hk
  refine ⟨(integrable_norm_rpow_iff hF hk₀ hkTop).mp
    (by simpa only [ENNReal.toReal_natCast,Real.rpow_natCast] using h.1),?_⟩
  rw [lpNorm_eq_integral_norm_rpow_toReal hk₀ hkTop hF]
  simp only [ENNReal.toReal_natCast,Real.rpow_natCast]
  refine (Real.rpow_le_rpow (integral_nonneg (fun _ ↦ by positivity)) h.2
    (inv_nonneg.mpr hR.le)).trans_eq ?_
  rw [← Real.exp_mul]
  congr 1
  field_simp

theorem memLp_and_lpNorm_crossoverArcPairedBridgeProduct_le
    {I : Type*} [Fintype I] {T : ℝ} (hT : 0≤T) (a b : I→unitInterval)
    (h : unitInterval→ℂ) (hh : ∀ x,‖h x‖≤1) (m : ℤ)
    (hVar : variance (crossoverArcBridgeIncrementSum a b)
      (crossoverBrownianBridgePathLaw T)≤T/4) :
    let μ := (crossoverBrownianBridgePathLaw T : Measure P)
    let F := crossoverArcPairedBridgeProduct a b h m
    MemLp F 2 (μ.prod μ) ∧ lpNorm F 2 (μ.prod μ)≤Real.exp (T/4) := by
  have h' := memLp_and_lpNorm_crossoverArcPairedBridgeProduct_nat_le hT a b h hh m 2
    (by norm_num) hVar
  simpa only [Nat.cast_ofNat,show T/8*(2:ℝ)=T/4 by ring] using h'

end NHBandPoisson
