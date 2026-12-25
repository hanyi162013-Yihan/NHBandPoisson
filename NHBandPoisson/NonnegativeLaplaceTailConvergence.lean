module

public import NHBandPoisson.NonnegativeLaplaceUniqueness
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-! Compactness on the exponential image turns convergence of the integer
Laplace tests into convergence of upper-tail probabilities. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

theorem tendsto_map_expNegClippedToUnit_of_laplace {P : ProbabilityMeasure ℝ}
    {Q : ℕ → ProbabilityMeasure ℝ} (hP : ∀ᵐ x ∂(P : Measure ℝ), 0 ≤ x)
    (hQ : ∀ n, ∀ᵐ x ∂(Q n : Measure ℝ), 0 ≤ x)
    (h : ∀ k : ℕ, Tendsto (fun n ↦ ∫ x, Real.exp (-(k:ℝ)*x) ∂(Q n : Measure ℝ)) atTop
      (𝓝 (∫ x, Real.exp (-(k:ℝ)*x) ∂(P : Measure ℝ)))) :
    Tendsto (fun n ↦ (Q n).map expNegClippedToUnit) atTop (𝓝 (P.map expNegClippedToUnit)) := by
  let f (n : ℕ) := (Q n).map expNegClippedToUnit
  let R := P.map expNegClippedToUnit
  apply tendsto_nhds_of_unique_mapClusterPt
  intro S hS
  change MapClusterPt S atTop f at hS
  apply ProbabilityMeasure.toMeasure_injective
  apply measure_eq_of_interval_power_moments
  intro k
  let g : C(unitInterval, ℝ) := ⟨fun x ↦ (x:ℝ)^k,continuous_subtype_val.pow k⟩
  have hC := ProbabilityMeasure.continuous_integral_continuousMap g
  have h₁ : MapClusterPt (∫ x : unitInterval, (x:ℝ)^k ∂(S : Measure unitInterval)) atTop
      (fun n ↦ ∫ x : unitInterval, (x:ℝ)^k ∂(f n : Measure unitInterval)) :=
    hS.tendsto_comp hC.continuousAt
  have h₂ : Tendsto (fun n ↦ ∫ x : unitInterval, (x:ℝ)^k ∂(f n : Measure unitInterval))
      atTop (𝓝 (∫ x : unitInterval, (x:ℝ)^k ∂(R : Measure unitInterval))) := by
    simp only [f,R,ProbabilityMeasure.toMeasure_map,
      integral_pow_map_expNegClippedToUnit _ hP,
      integral_pow_map_expNegClippedToUnit _ (hQ _)]
    exact h k
  have hCl := h₁.clusterPt.mono h₂
  by_contra hne
  exact hCl.ne ((disjoint_nhds_nhds.mpr hne).eq_bot)

theorem tendsto_measureReal_Ioi_of_nonnegative_laplace {P : ProbabilityMeasure ℝ}
    {Q : ℕ → ProbabilityMeasure ℝ} (hP : ∀ᵐ x ∂(P : Measure ℝ), 0 ≤ x)
    (hQ : ∀ n, ∀ᵐ x ∂(Q n : Measure ℝ), 0 ≤ x)
    (h : ∀ k : ℕ, Tendsto (fun n ↦ ∫ x, Real.exp (-(k:ℝ)*x) ∂(Q n : Measure ℝ)) atTop
      (𝓝 (∫ x, Real.exp (-(k:ℝ)*x) ∂(P : Measure ℝ))))
    {t : ℝ} (ht : (P : Measure ℝ) {t} = 0) :
    Tendsto (fun n ↦ (Q n : Measure ℝ).real (Ioi t)) atTop (𝓝 ((P : Measure ℝ).real (Ioi t))) := by
  by_cases ht₀ : 0 ≤ t
  · let T := expNegClippedToUnit
    let r := Real.exp (-t)
    let V := (Subtype.val : unitInterval → ℝ)
    let E : Set unitInterval := V ⁻¹' Iio r
    have hT : Measurable T := continuous_expNegClippedToUnit.measurable
    have hV : Continuous V := continuous_subtype_val
    have hE : MeasurableSet E := hV.measurable measurableSet_Iio
    have hFr : frontier E ⊆ V ⁻¹' {r} := by
      have hsub := hV.frontier_preimage_subset (Iio r)
      rwa [frontier_Iio] at hsub
    have he (R : ProbabilityMeasure ℝ) (hR : ∀ᵐ x ∂(R : Measure ℝ), 0 ≤ x) :
        (R.map T : Measure unitInterval) E = (R : Measure ℝ) (Ioi t) := by
      rw [ProbabilityMeasure.toMeasure_map,Measure.map_apply hT hE]
      apply measure_congr
      filter_upwards [hR] with x hx
      apply propext
      change (expNegClippedToUnit x:ℝ) < Real.exp (-t) ↔ t < x
      rw [coe_expNegClippedToUnit hx,Real.exp_lt_exp,neg_lt_neg_iff]
    have hNull : (P.map T : Measure unitInterval) (frontier E) = 0 := by
      refine measure_mono_null hFr ?_
      rw [ProbabilityMeasure.toMeasure_map,Measure.map_apply hT
        (hV.measurable (measurableSet_singleton r)),← ht]
      apply measure_congr
      filter_upwards [hP] with x hx
      apply propext
      change (expNegClippedToUnit x:ℝ) = Real.exp (-t) ↔ x = t
      rw [coe_expNegClippedToUnit hx,Real.exp_injective.eq_iff,neg_inj]
    have hWeak := tendsto_map_expNegClippedToUnit_of_laplace hP hQ h
    have hM := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hWeak hNull
    rw [he P hP] at hM
    have hh := (ENNReal.continuousAt_toReal (measure_ne_top (P : Measure ℝ) (Ioi t))).tendsto.comp hM
    refine hh.congr fun n ↦ ?_
    change (((Q n).map T : Measure unitInterval) E).toReal = _
    rw [he (Q n) (hQ n)]
    rfl
  · have hOne (R : ProbabilityMeasure ℝ) (hR : ∀ᵐ x ∂(R : Measure ℝ), 0 ≤ x) :
        (R : Measure ℝ).real (Ioi t) = 1 := by
      have he : Ioi t =ᵐ[(R : Measure ℝ)] (univ : Set ℝ) := hR.mono fun x hx ↦
        propext ⟨fun _ ↦ mem_univ _,fun _ ↦ (lt_of_not_ge ht₀).trans_le hx⟩
      rw [measureReal_congr he,probReal_univ]
    simp only [hOne P hP,fun n ↦ hOne (Q n) (hQ n)]
    exact tendsto_const_nhds

end NHBandPoisson
