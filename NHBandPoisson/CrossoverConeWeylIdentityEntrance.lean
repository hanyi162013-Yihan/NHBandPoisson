module

public import NHBandPoisson.CrossoverConeWeylIdentityConfluence
public import NHBandPoisson.MeasureTotalVariationBoundedIntegral
public import Mathlib.Probability.Kernel.Composition.CompNotation

/-! The confluent law from the identity obeys the exact entrance-law
identity for the analytic Weyl chamber semigroup. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory Topology

namespace NHBandPoisson

local notation "Y[" k "]" => CrossoverWeylChamber k

private theorem tendsto_integral_of_tvDist_bound_one {X : Type*} [MeasurableSpace X]
    (μ : ℕ → Measure X) (ν : Measure X) [∀ n, IsFiniteMeasure (μ n)] [IsFiniteMeasure ν]
    (h : Tendsto (fun n ↦ tvDist (μ n) ν) atTop (𝓝 0))
    (f : X → ℝ) (hf : Measurable f) (hB : ∀ x, |f x| ≤ 1) :
    Tendsto (fun n ↦ ∫ x, f x ∂μ n) atTop (𝓝 (∫ x, f x ∂ν)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) h
  simpa only [Real.dist_eq,one_mul] using abs_integral_sub_le_mul_tvDist_of_bound (μ n) ν hf hB

set_option maxHeartbeats 2300000 in
theorem crossoverConeIdentityWeylChamberLaw_entrance {k : ℕ} {S T : ℝ}
    (hS : 0 < S) (hT : 0 < T) :
    crossoverConeWeylChamberKernel k T ∘ₘ (crossoverConeIdentityWeylChamberLaw (k := k) hS : Measure Y[k]) =
      (crossoverConeIdentityWeylChamberLaw (k := k) (add_pos hS hT) : Measure Y[k]) := by
  let x (n : ℕ) : Y[k] := ⟨fun i ↦ (i.val : ℝ)*((1:ℝ)/(n+1)),fun i j hij ↦
    mul_lt_mul_of_pos_right (by exact_mod_cast hij) (by positivity)⟩
  have hX : Tendsto (fun n ↦ (x n).val) atTop (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro i
    simpa only [x,mul_zero,Pi.zero_apply] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (i.val : ℝ)
  let K := crossoverConeWeylChamberKernel k T
  let μ (n : ℕ) := crossoverConeWeylChamberKernel k S (x n)
  let μ' (n : ℕ) := crossoverConeWeylChamberKernel k (S+T) (x n)
  let ν := (crossoverConeIdentityWeylChamberLaw (k := k) hS : Measure Y[k])
  let ν' := (crossoverConeIdentityWeylChamberLaw (k := k) (add_pos hS hT) : Measure Y[k])
  let _ : IsMarkovKernel K := isMarkovKernel_crossoverConeWeylChamberKernel k hT
  let _ : IsMarkovKernel (crossoverConeWeylChamberKernel k S) := isMarkovKernel_crossoverConeWeylChamberKernel k hS
  let _ : IsMarkovKernel (crossoverConeWeylChamberKernel k (S+T)) :=
    isMarkovKernel_crossoverConeWeylChamberKernel k (add_pos hS hT)
  let _ (n : ℕ) : IsFiniteMeasure (μ n) := by unfold μ; infer_instance
  let _ (n : ℕ) : IsFiniteMeasure (μ' n) := by unfold μ'; infer_instance
  have hμ : Tendsto (fun n ↦ tvDist (μ n) ν) atTop (𝓝 0) :=
    tendsto_tvDist_crossoverConeWeylChamberKernel_identity hS x hX
  have hμ' : Tendsto (fun n ↦ tvDist (μ' n) ν') atTop (𝓝 0) :=
    tendsto_tvDist_crossoverConeWeylChamberKernel_identity (add_pos hS hT) x hX
  have hComp (n : ℕ) : K ∘ₘ μ n = μ' n := by
    change (crossoverConeWeylChamberKernel k S (x n)).bind K = _
    rw [← Kernel.comp_apply,crossoverConeWeylChamberKernel_semigroup hS hT]
  change K ∘ₘ ν = ν'
  ext A hA
  let f (y : Y[k]) := (K y).real A
  have hf : Measurable f := (K.measurable_coe hA).ennreal_toReal
  have hF (y : Y[k]) : |f y| ≤ 1 := by
    change |(K y).real A| ≤ 1
    have h : 0 ≤ (K y).real A := ENNReal.toReal_nonneg
    rw [abs_of_nonneg h]
    exact measureReal_le_one
  have hInt (ρ : Measure Y[k]) : (∫ y, f y ∂ρ) = (K ∘ₘ ρ).real A := by
    change (∫ y, ((K y) A).toReal ∂ρ) = ((ρ.bind K) A).toReal
    rw [Measure.bind_apply hA K.measurable.aemeasurable]
    exact integral_toReal (K.measurable_coe hA).aemeasurable (ae_of_all _ fun y ↦ measure_lt_top (K y) A)
  have hLeft : Tendsto (fun n ↦ (μ' n).real A) atTop (𝓝 ((K ∘ₘ ν).real A)) := by
    have h := tendsto_integral_of_tvDist_bound_one μ ν hμ f hf hF
    rw [hInt ν] at h
    refine h.congr fun n ↦ ?_
    rw [hInt (μ n),hComp n]
  let g : Y[k] → ℝ := A.indicator 1
  have hg : Measurable g := measurable_const.indicator hA
  have hG (y : Y[k]) : |g y| ≤ 1 := by
    by_cases hy : y ∈ A <;> simp [g,hy]
  have hRight : Tendsto (fun n ↦ (μ' n).real A) atTop (𝓝 (ν'.real A)) := by
    simpa only [g,integral_indicator_one hA] using tendsto_integral_of_tvDist_bound_one μ' ν' hμ' g hg hG
  have hE := congrArg ENNReal.ofReal (tendsto_nhds_unique hLeft hRight)
  simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using hE

end NHBandPoisson
