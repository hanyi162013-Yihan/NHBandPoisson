module

public import Mathlib.Probability.Moments.SubGaussian

/-! Two-sided Hoeffding bounds for finite independent averages
with a common range bound. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace NHBandPoisson

theorem measureReal_finiteAverage_abs_ge_le {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] [Nonempty I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : I → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) {K : ℝ≥0} (hK : 0 < K)
    (hIn : ∀ i ω, X i ω ∈ Icc 0 (K : ℝ)) (hInd : iIndepFun X μ)
    {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε ≤ |(∑ i, (X i ω - ∫ ξ, X i ξ ∂μ)) / (Fintype.card I : ℝ)|} ≤
      2 * Real.exp (-2 * (Fintype.card I : ℝ) * ε ^ 2 / (K : ℝ) ^ 2) := by
  let N : ℝ := Fintype.card I
  have hN : 0 < N := by
    change 0 < (Fintype.card I : ℝ)
    exact_mod_cast Fintype.card_pos
  have hK' : 0 < (K : ℝ) := hK
  let m (i : I) := ∫ ω, X i ω ∂μ
  let Y (i : I) (ω : Ω) := X i ω - m i
  let Z (i : I) (ω : Ω) := -Y i ω
  let c : ℝ≥0 := K ^ 2 / 4
  have hY : iIndepFun Y μ := hInd.comp (fun i x ↦ x - m i) (fun _ ↦ measurable_id.sub_const _)
  have hZ : iIndepFun Z μ := hY.comp (fun _ x ↦ -x) (fun _ ↦ measurable_id.neg)
  have hYG (i : I) : HasSubgaussianMGF (Y i) c μ := by
    have h := hasSubgaussianMGF_of_mem_Icc (μ := μ) (hX i).aemeasurable (Eventually.of_forall (hIn i))
    convert h using 1
    norm_num [c]
    ring

  have hZG (i : I) : HasSubgaussianMGF (Z i) c μ := (hYG i).neg
  let A := {ω | ε * N ≤ ∑ i, Y i ω}
  let B := {ω | ε * N ≤ ∑ i, Z i ω}
  have hSub : {ω | ε ≤ |(∑ i, Y i ω) / N|} ⊆ A ∪ B := by
    intro ω hω
    change ε ≤ |(∑ i, Y i ω) / N| at hω
    rw [abs_div, abs_of_pos hN, le_div_iff₀ hN] at hω
    rcases le_abs.mp hω with h | h
    · exact Or.inl h
    · right
      change ε * N ≤ ∑ i, -Y i ω
      rw [Finset.sum_neg_distrib]
      exact h
  have hA := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hY
    (c := fun _ ↦ c) (s := Finset.univ) (fun i _ ↦ hYG i) (mul_nonneg hε.le hN.le)
  have hB := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hZ
    (c := fun _ ↦ c) (s := Finset.univ) (fun i _ ↦ hZG i) (mul_nonneg hε.le hN.le)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast] at hA hB
  change μ.real A ≤ Real.exp (-(ε * N) ^ 2 / (2 * (N * (c : ℝ)))) at hA
  change μ.real B ≤ Real.exp (-(ε * N) ^ 2 / (2 * (N * (c : ℝ)))) at hB
  have hExp : -(ε * N) ^ 2 / (2 * (N * (c : ℝ))) = -2 * N * ε ^ 2 / (K : ℝ) ^ 2 := by
    push_cast [c]
    field_simp [hN.ne', hK'.ne']
    <;> ring
  rw [hExp] at hA hB
  exact (measureReal_mono hSub (measure_ne_top _ _)).trans ((measureReal_union_le A B).trans
    ((add_le_add hA hB).trans_eq (by ring)))

end NHBandPoisson
