module

public import NHBandPoisson.CrossoverPoissonLaplaceComparison
public import NHBandPoisson.WindowFactorialDensities
public import Mathlib.Data.Nat.Choose.Cast

/-! The independent-arc Laplace error is determined by the squared
one-point intensities and the two-point factorial integrals. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped BigOperators

namespace NHBandPoisson

set_option maxHeartbeats 3600000 in
theorem integral_crossoverArcLaplaceFirstWeight_eq_density
    (f : ℂ → ℝ) (hf : Measurable f) (hf₀ : ∀ z, 0≤f z)
    {μ : Measure WindowConfigurationState} {σ : Measure ℂ} {r : (Fin 1 → ℂ) → ℝ}
    (hR : HasWindowFactorialDensityAt μ σ 1 r) :
    (∫ p, crossoverArcLaplaceFirstWeight f p ∂μ)=
      ∫ x, (1-Real.exp (-f (x 0)))*r x ∂windowTupleMeasure σ 1 := by
  let g (z : ℂ) := 1-Real.exp (-f z)
  let test (t : List ℂ) := (t.map g).sum
  have hG : Measurable g := (Real.measurable_exp.comp hf.neg).const_sub 1
  have hG₀ (z : ℂ) : 0≤g z := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf₀ z)))
  have hG₁ (z : ℂ) : g z≤1 := sub_le_self _ (Real.exp_nonneg _)
  have hSingle (x : Fin 1 → ℂ) : test (List.ofFn x)=g (x 0) := by
    simp only [test,List.map_ofFn,List.sum_ofFn,Fin.sum_univ_one,Function.comp_apply]
  have hTest (t : List ℂ) (ht : t.length=1) : |test t|≤1 := by
    rcases t with _|⟨z,_|⟨w,t⟩⟩
    · simp at ht
    · change |g z+0|≤1
      simpa only [add_zero,abs_of_nonneg (hG₀ z)] using hG₁ z
    · simp at ht
  have h := (hR.test test (fun t u h ↦ (h.map g).sum_eq)
    (by simp_rw [hSingle]; exact hG.comp (measurable_pi_apply 0)) ⟨1,hTest⟩).2
  have hState (p : WindowConfigurationState) :
      windowSubconfigurationSum test 1 p=crossoverArcLaplaceFirstWeight f p := by
    unfold windowSubconfigurationSum
    rw [List.sublistsLen_one,List.map_map]
    change ((windowStatePoints p).reverse.map (fun z ↦ test [z])).sum=_
    simp only [test,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
      List.map_reverse,List.sum_reverse,windowStatePoints,List.map_ofFn,List.sum_ofFn,Function.comp_apply]
    exact Fin.sum_univ_eq_sum_range (fun i ↦ g (p.2 i)) p.1
  simp_rw [hState,hSingle] at h
  simpa only [g,Nat.factorial_one,Nat.cast_one,div_one] using h

set_option maxHeartbeats 3500000 in
theorem crossoverPoissonLaplace_independentArcs_factorial_error {J : Type*} [Fintype J]
    (f : ℂ → ℝ) (hf : Measurable f) (hf₀ : ∀ z, 0≤f z)
    (μ : J → Measure WindowConfigurationState) [∀ j, IsProbabilityMeasure (μ j)]
    (σ : Measure ℂ) (r₁ : J → (Fin 1 → ℂ) → ℝ) (r₂ : J → (Fin 2 → ℂ) → ℝ)
    (hR₁ : ∀ j, HasWindowFactorialDensityAt (μ j) σ 1 (r₁ j))
    (hR₂ : ∀ j, HasWindowFactorialDensityAt (μ j) σ 2 (r₂ j)) :
    let a j := ∫ x, (1-Real.exp (-f (x 0)))*r₁ j x ∂windowTupleMeasure σ 1
    |(∫ p : J → WindowConfigurationState, (∏ j, FinitePlanarPoisson.stateLaplace f (p j)) ∂Measure.pi μ)-
      Real.exp (-(∑ j, a j))|≤∑ j, ((a j)^2+(∫ x, r₂ j x ∂windowTupleMeasure σ 2)/2) := by
  intro a
  have hCount (j : J) : Integrable (fun p : WindowConfigurationState ↦ (p.1:ℝ)) (μ j) := by
    simpa only [Nat.choose_one_right] using (hR₁ j).integral_choose.1
  have hPair (j : J) : Integrable (fun p : WindowConfigurationState ↦ (p.1:ℝ)*((p.1:ℝ)-1)/2) (μ j) := by
    simpa only [Nat.cast_choose_two] using (hR₂ j).integral_choose.1
  have hFirst (j : J) : (∫ p, crossoverArcLaplaceFirstWeight f p ∂μ j)=a j :=
    integral_crossoverArcLaplaceFirstWeight_eq_density f hf hf₀ (hR₁ j)
  have hSecond (j : J) : (∫ p : WindowConfigurationState, (p.1:ℝ)*((p.1:ℝ)-1)/2 ∂μ j)=
      (∫ x, r₂ j x ∂windowTupleMeasure σ 2)/2 := by
    simpa only [Nat.cast_choose_two,show (2:ℕ).factorial=2 by decide,Nat.cast_ofNat] using (hR₂ j).integral_choose.2
  simpa only [hFirst,hSecond] using crossoverPoissonLaplace_independentArcs_error f hf hf₀ μ hCount hPair

end NHBandPoisson
