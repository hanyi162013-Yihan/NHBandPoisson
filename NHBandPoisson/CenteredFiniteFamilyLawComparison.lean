module

public import NHBandPoisson.CharacteristicFunctionL2Comparison
public import NHBandPoisson.SphericalMaximumGumbel
public import Mathlib.MeasureTheory.Measure.LevyConvergence

/-! A finite family of centered observables has the same weak limit
as a coupled family whose componentwise differences have vanishing
variance. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set
open scoped Topology ProbabilityTheory ENNReal BigOperators

namespace NHBandPoisson

theorem tendsto_centeredObservationLaw_of_variance_sub
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    {X Y : ∀ n, Ω n → ℝ} (hX : ∀ n, Measurable (X n)) (hY : ∀ n, Measurable (Y n))
    (hXL : ∀ n, MemLp (X n) 2 (μ n)) (hYL : ∀ n, MemLp (Y n) 2 (μ n))
    (hV : Tendsto (fun n ↦ Var[X n-Y n;μ n]) atTop (𝓝 0)) {Q : ProbabilityMeasure ℝ}
    (hLaw : Tendsto (fun n ↦ observationLaw (μ n) (measurable_centeredObservation (μ:=μ n) (hX n)))
      atTop (𝓝 Q)) :
    Tendsto (fun n ↦ observationLaw (μ n) (measurable_centeredObservation (μ:=μ n) (hY n)))
      atTop (𝓝 Q) := by
  apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
  intro t
  let A (n : ℕ) := charFun ((μ n).map (centeredObservation (μ n) (X n))) t
  let B (n : ℕ) := charFun ((μ n).map (centeredObservation (μ n) (Y n))) t
  have hA : Tendsto A atTop (𝓝 (charFun (Q:Measure ℝ) t)) :=
    ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hLaw t
  have hUpper : Tendsto (fun n ↦ 2*|t| * Real.sqrt (Var[X n-Y n;μ n])) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,Real.sqrt_zero,mul_zero] using
      (((Real.continuous_sqrt.tendsto 0).comp hV).const_mul (2*|t|))
  have hZero : Tendsto (fun n ↦ A n-B n) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ norm_charFun_centeredObservation_map_sub_le (hXL n) (hYL n) t) hUpper)
  change Tendsto B atTop _
  have h := hA.sub hZero
  rw [sub_zero] at h
  exact h.congr (fun _ ↦ sub_sub_cancel _ _)

theorem tendsto_centeredFamilyLaw_of_variance_sub {I : Type*} [Fintype I]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    {X Y : ∀ n, I → Ω n → ℝ} (hX : ∀ n i, Measurable (X n i)) (hY : ∀ n i, Measurable (Y n i))
    (hXL : ∀ n i, MemLp (X n i) 2 (μ n)) (hYL : ∀ n i, MemLp (Y n i) 2 (μ n))
    (hV : ∀ i, Tendsto (fun n ↦ Var[X n i-Y n i;μ n]) atTop (𝓝 0)) {Q : ProbabilityMeasure (I → ℝ)}
    (hLaw : Tendsto
      (fun n ↦ observationLaw (μ n)
        (Measurable.of_eval fun i ↦ measurable_centeredObservation (μ:=μ n) (hX n i))) atTop (𝓝 Q)) :
    Tendsto (fun n ↦ observationLaw (μ n)
      (Measurable.of_eval fun i ↦ measurable_centeredObservation (μ:=μ n) (hY n i))) atTop (𝓝 Q) := by
  let F (n : ℕ) (p : Ω n) (i : I) := centeredObservation (μ n) (X n i) p
  let G (n : ℕ) (p : Ω n) (i : I) := centeredObservation (μ n) (Y n i) p
  have hF (n : ℕ) : Measurable (F n) := Measurable.of_eval fun i ↦ measurable_centeredObservation (μ:=μ n) (hX n i)
  have hG (n : ℕ) : Measurable (G n) := Measurable.of_eval fun i ↦ measurable_centeredObservation (μ:=μ n) (hY n i)
  refine tendsto_observationLaw_of_dist_tendsto_zero μ hF hG hLaw ?_
  intro ε hε
  let E (n : ℕ) (i : I) := {p : Ω n | ε ≤ |centeredObservation (μ n) (X n i-Y n i) p|}
  let B (n : ℕ) := ∑ i : I, Var[X n i-Y n i;μ n]/ε^2
  have hSub (n : ℕ) : {p | ε < dist (F n p) (G n p)} ⊆ ⋃ i, E n i := by
    intro p hp
    by_contra hn
    apply (show ε < dist (F n p) (G n p) from hp).not_ge
    apply (dist_pi_le_iff hε.le).mpr
    intro i
    have hNot : p ∉ E n i := fun h ↦ hn (mem_iUnion.mpr ⟨i,h⟩)
    rw [Real.dist_eq,show F n p i-G n p i = centeredObservation (μ n) (X n i-Y n i) p from
      centeredObservation_sub ((hXL n i).integrable (by norm_num)) ((hYL n i).integrable (by norm_num)) p]
    exact le_of_lt (lt_of_not_ge hNot)
  have hTail (n : ℕ) (i : I) : (μ n).real (E n i) ≤ Var[X n i-Y n i;μ n]/ε^2 := by
    have h := meas_ge_le_variance_div_sq ((hXL n i).sub (hYL n i)) hε
    exact ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)) h
  have hUpper (n : ℕ) : (μ n).real {p | ε < dist (F n p) (G n p)} ≤ B n :=
    ((measureReal_mono (hSub n)).trans (measureReal_iUnion_fintype_le _)).trans
      (Finset.sum_le_sum (fun i _ ↦ hTail n i))
  have hB : Tendsto B atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero,zero_div] using
      tendsto_finsetSum (Finset.univ : Finset I) (fun i _ ↦ (hV i).div_const (ε^2))
  exact squeeze_zero (fun _ ↦ measureReal_nonneg) hUpper hB

end NHBandPoisson
