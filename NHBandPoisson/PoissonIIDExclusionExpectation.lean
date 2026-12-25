module

public import NHBandPoisson.PoissonCountFactorialGenerating
public import NHBandPoisson.PoissonIIDExclusionSum
public import Mathlib.Probability.Independence.InfinitePi

/-! Poisson summation over a distinguished point leaves an exponential
factor from the independent potential competitors. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace NHBandPoisson

variable {X : Type*} [MeasurableSpace X]

theorem integral_poissonIIDExclusionSum_fixedCount (ν : Measure X) [IsProbabilityMeasure ν]
    {f : X → ℝ} {g : X × X → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf₁ : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hg₁ : ∀ x, g x ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    (∫ x : ℕ → X, poissonIIDExclusionSum f g (n, x) ∂Measure.infinitePi (fun _ : ℕ ↦ ν)) =
      ∫ z, f z * countFactorialPower (∫ w, g (z, w) ∂ν) n ∂ν := by
  cases n with
  | zero => simp [poissonIIDExclusionSum, countFactorialPower]
  | succ n =>
      let positionArrayLaw := Measure.infinitePi (fun _ : ℕ ↦ ν)
      let finitePositionLaw := Measure.pi (fun _ : Fin (n + 1) ↦ ν)
      let R (x : ℕ → X) (j : Fin (n + 1)) := x j.val
      have hR : MeasurePreserving R positionArrayLaw finitePositionLaw := by
        refine ⟨measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.val, ?_⟩
        rw [show finitePositionLaw = Measure.infinitePi (fun _ : Fin (n + 1) ↦ ν) from (Measure.infinitePi_eq_pi _).symm]
        exact Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective
      let A (j : Fin (n + 1)) (x : ℕ → X) := iidExclusionTerm f g j (R x)
      have hA j : Measurable (A j) := (measurable_iidExclusionTerm hf hg j).comp hR.measurable
      have hAi j : Integrable (A j) positionArrayLaw := Integrable.of_bound (hA j).aestronglyMeasurable 1
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (iidExclusionTerm_mem_Icc hf₁ hg₁ j (R x)).1]
          exact (iidExclusionTerm_mem_Icc hf₁ hg₁ j (R x)).2)
      have hMean j : (∫ x, A j x ∂positionArrayLaw) = ∫ z, f z * (∫ w, g (z, w) ∂ν)^n ∂ν := by
        change (∫ x, iidExclusionTerm f g j (R x) ∂positionArrayLaw) = _
        rw [← integral_map hR.aemeasurable (measurable_iidExclusionTerm hf hg j).aestronglyMeasurable, hR.map_eq]
        exact integral_iidExclusionTerm ν hf hg hf₁ hg₁ j
      change (∫ x, ∑ j, A j x ∂positionArrayLaw) = _
      rw [integral_finsetSum _ (fun j _ ↦ hAi j)]
      simp_rw [hMean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← integral_const_mul]
      congr with z
      simp only [countFactorialPower]
      ring

set_option maxHeartbeats 4500000 in
theorem integral_poissonIIDExclusionSum (a : ℝ≥0) (ν : Measure X) [IsProbabilityMeasure ν]
    {f : X → ℝ} {g : X × X → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf₁ : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hg₁ : ∀ x, g x ∈ Icc (0 : ℝ) 1) :
    (∫ p, poissonIIDExclusionSum f g p ∂poissonIIDLaw a ν) =
      ∫ z, f z * ((a : ℝ) * Real.exp ((a : ℝ) * ((∫ w, g (z, w) ∂ν) - 1))) ∂ν := by
  let positionArrayLaw := Measure.infinitePi (fun _ : ℕ ↦ ν)
  let P := poissonMeasure a
  let u (z : X) := ∫ w, g (z, w) ∂ν
  have hU : Measurable u := hg.stronglyMeasurable.integral_prod_right'.measurable
  have hU₁ z : u z ∈ Icc (0 : ℝ) 1 := by
    refine ⟨integral_nonneg (fun w ↦ (hg₁ (z, w)).1), ?_⟩
    have hInt : Integrable (fun w : X ↦ g (z, w)) ν :=
      Integrable.of_bound (hg.comp measurable_prodMk_left).aestronglyMeasurable 1 (Eventually.of_forall fun w ↦
        (Real.norm_of_nonneg (hg₁ (z, w)).1).trans_le (hg₁ (z, w)).2)
    have h := integral_mono hInt (integrable_const (1 : ℝ)) (fun w ↦ (hg₁ (z, w)).2)
    simpa only [integral_const, probReal_univ, smul_eq_mul, mul_one, u] using h
  have hCountSeq : Integrable (fun p : ℕ × (ℕ → X) ↦ (p.1 : ℝ)) (P.prod positionArrayLaw) :=
    (measurePreserving_fst (μ := P) (ν := positionArrayLaw)).integrable_comp_of_integrable (integrable_poissonCount a)
  have hCountPoint : Integrable (fun p : ℕ × X ↦ (p.1 : ℝ)) (P.prod ν) :=
    (measurePreserving_fst (μ := P) (ν := ν)).integrable_comp_of_integrable (integrable_poissonCount a)
  have hF : Integrable (poissonIIDExclusionSum f g) (P.prod positionArrayLaw) :=
    hCountSeq.mono' (measurable_poissonIIDExclusionSum hf hg).aestronglyMeasurable (Eventually.of_forall fun p ↦
      (Real.norm_of_nonneg (poissonIIDExclusionSum_mem_Icc hf₁ hg₁ p).1).trans_le
        (poissonIIDExclusionSum_mem_Icc hf₁ hg₁ p).2)
  let H (n : ℕ) (z : X) := f z * countFactorialPower (u z) n
  have hHM : Measurable (uncurry H) := by
    apply measurable_from_prod_countable_right
    intro n
    cases n with
    | zero => exact hf.mul measurable_const
    | succ n => exact hf.mul (measurable_const.mul (hU.pow_const n))
  have hHI : Integrable (uncurry H) (P.prod ν) := by
    apply hCountPoint.mono' hHM.aestronglyMeasurable
    refine Eventually.of_forall fun p ↦ ?_
    have hV := countFactorialPower_mem_Icc (hU₁ p.2) p.1
    change ‖f p.2 * countFactorialPower (u p.2) p.1‖ ≤ (p.1 : ℝ)
    rw [Real.norm_of_nonneg (mul_nonneg (hf₁ _).1 hV.1)]
    exact (mul_le_of_le_one_left hV.1 (hf₁ _).2).trans hV.2
  change (∫ p, poissonIIDExclusionSum f g p ∂P.prod positionArrayLaw) = _
  rw [integral_prod _ hF]
  change (∫ n, ∫ x : ℕ → X, poissonIIDExclusionSum f g (n, x) ∂positionArrayLaw ∂P) = _
  have hInner : (∫ n, ∫ x : ℕ → X, poissonIIDExclusionSum f g (n, x) ∂positionArrayLaw ∂P) =
      ∫ n, ∫ z, H n z ∂ν ∂P :=
    integral_congr_ae (ae_of_all _ fun n ↦ integral_poissonIIDExclusionSum_fixedCount ν hf hg hf₁ hg₁ n)
  rw [hInner]
  rw [integral_integral_swap hHI]
  congr with z
  change (∫ n, f z * countFactorialPower (u z) n ∂P) = _
  rw [integral_const_mul, integral_countFactorialPower_poissonMeasure a (hU₁ z)]

end NHBandPoisson
