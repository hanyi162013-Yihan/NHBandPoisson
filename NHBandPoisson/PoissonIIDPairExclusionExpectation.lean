module

public import NHBandPoisson.PoissonIIDPairExclusionSum
public import NHBandPoisson.PoissonCountSecondFactorialGenerating
public import Mathlib.Probability.Independence.InfinitePi

/-! Summing over ordered pairs of distinct Poisson labels leaves the
same void factor after removing the two distinguished points. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace NHBandPoisson

variable {X : Type*} [MeasurableSpace X]

theorem integral_poissonIIDPairExclusionSum_fixedCount (ν : Measure X) [IsProbabilityMeasure ν]
    {f : X × X → ℝ} {g : (X × X) × X → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf₁ : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hg₁ : ∀ x, g x ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    (∫ x : ℕ → X, poissonIIDPairExclusionSum f g (n, x) ∂Measure.infinitePi (fun _ : ℕ ↦ ν)) =
      ∫ z : X × X, f z * countSecondFactorialPower (∫ w, g (z, w) ∂ν) n ∂ν.prod ν := by
  match n with
  | 0 => simp [poissonIIDPairExclusionSum, countSecondFactorialPower]
  | 1 => simp [poissonIIDPairExclusionSum, countSecondFactorialPower]
  | n + 2 =>
      let positionArrayLaw := Measure.infinitePi (fun _ : ℕ ↦ ν)
      let finitePositionLaw := Measure.pi (fun _ : Fin (n + 2) ↦ ν)
      let R (x : ℕ → X) (j : Fin (n + 2)) := x j.val
      have hR : MeasurePreserving R positionArrayLaw finitePositionLaw := by
        refine ⟨measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.val, ?_⟩
        rw [show finitePositionLaw = Measure.infinitePi (fun _ : Fin (n + 2) ↦ ν) from (Measure.infinitePi_eq_pi _).symm]
        exact Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective
      let A (i : Fin (n + 2)) (j : Fin (n + 1)) (x : ℕ → X) := iidPairExclusionTerm f g i j (R x)
      have hA i j : Measurable (A i j) := (measurable_iidPairExclusionTerm hf hg i j).comp hR.measurable
      have hAi i j : Integrable (A i j) positionArrayLaw := Integrable.of_bound (hA i j).aestronglyMeasurable 1
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (iidPairExclusionTerm_mem_Icc hf₁ hg₁ i j (R x)).1]
          exact (iidPairExclusionTerm_mem_Icc hf₁ hg₁ i j (R x)).2)
      have hMean i j : (∫ x, A i j x ∂positionArrayLaw) =
          ∫ z : X × X, f z * (∫ w, g (z, w) ∂ν)^n ∂ν.prod ν := by
        change (∫ x, iidPairExclusionTerm f g i j (R x) ∂positionArrayLaw) = _
        rw [← integral_map hR.aemeasurable (measurable_iidPairExclusionTerm hf hg i j).aestronglyMeasurable, hR.map_eq]
        exact integral_iidPairExclusionTerm ν hf hg hf₁ hg₁ i j
      change (∫ x, ∑ i, ∑ j, A i j x ∂positionArrayLaw) = _
      rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hAi i j))]
      simp_rw [integral_finsetSum _ (fun j _ ↦ hAi _ j), hMean,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← integral_const_mul]
      congr with z
      simp only [countSecondFactorialPower]
      ring

set_option maxHeartbeats 5500000 in
theorem integral_poissonIIDPairExclusionSum (a : ℝ≥0) (ν : Measure X) [IsProbabilityMeasure ν]
    {f : X × X → ℝ} {g : (X × X) × X → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf₁ : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hg₁ : ∀ x, g x ∈ Icc (0 : ℝ) 1) :
    (∫ p, poissonIIDPairExclusionSum f g p ∂poissonIIDLaw a ν) =
      ∫ z : X × X, f z * ((a : ℝ)^2 * Real.exp ((a : ℝ) * ((∫ w, g (z, w) ∂ν) - 1))) ∂ν.prod ν := by
  let positionArrayLaw := Measure.infinitePi (fun _ : ℕ ↦ ν)
  let P := poissonMeasure a
  let u (z : X × X) := ∫ w, g (z, w) ∂ν
  have hU : Measurable u := hg.stronglyMeasurable.integral_prod_right'.measurable
  have hU₁ z : u z ∈ Icc (0 : ℝ) 1 := by
    refine ⟨integral_nonneg (fun w ↦ (hg₁ (z, w)).1), ?_⟩
    have hInt : Integrable (fun w : X ↦ g (z, w)) ν :=
      Integrable.of_bound (hg.comp measurable_prodMk_left).aestronglyMeasurable 1 (Eventually.of_forall fun w ↦
        (Real.norm_of_nonneg (hg₁ (z, w)).1).trans_le (hg₁ (z, w)).2)
    have h := integral_mono hInt (integrable_const (1 : ℝ)) (fun w ↦ (hg₁ (z, w)).2)
    simpa only [integral_const, probReal_univ, smul_eq_mul, mul_one, u] using h
  have hCountSeq : Integrable (fun p : ℕ × (ℕ → X) ↦ (p.1 : ℝ)^2) (P.prod positionArrayLaw) :=
    (measurePreserving_fst (μ := P) (ν := positionArrayLaw)).integrable_comp_of_integrable (integrable_poissonCount_square a)
  have hCountPair : Integrable (fun p : ℕ × (X × X) ↦ (p.1 : ℝ)^2) (P.prod (ν.prod ν)) :=
    (measurePreserving_fst (μ := P) (ν := ν.prod ν)).integrable_comp_of_integrable (integrable_poissonCount_square a)
  have hF : Integrable (poissonIIDPairExclusionSum f g) (P.prod positionArrayLaw) :=
    hCountSeq.mono' (measurable_poissonIIDPairExclusionSum hf hg).aestronglyMeasurable (Eventually.of_forall fun p ↦
      (Real.norm_of_nonneg (poissonIIDPairExclusionSum_mem_Icc hf₁ hg₁ p).1).trans_le
        (poissonIIDPairExclusionSum_mem_Icc hf₁ hg₁ p).2)
  let H (n : ℕ) (z : X × X) := f z * countSecondFactorialPower (u z) n
  have hHM : Measurable (uncurry H) := by
    apply measurable_from_prod_countable_right
    intro n
    match n with
    | 0 => exact hf.mul measurable_const
    | 1 => exact hf.mul measurable_const
    | n + 2 => exact hf.mul (measurable_const.mul (hU.pow_const n))
  have hHI : Integrable (uncurry H) (P.prod (ν.prod ν)) := by
    apply hCountPair.mono' hHM.aestronglyMeasurable
    refine Eventually.of_forall fun p ↦ ?_
    have hV := countSecondFactorialPower_mem_Icc (hU₁ p.2) p.1
    change ‖f p.2 * countSecondFactorialPower (u p.2) p.1‖ ≤ (p.1 : ℝ)^2
    rw [Real.norm_of_nonneg (mul_nonneg (hf₁ _).1 hV.1)]
    exact (mul_le_of_le_one_left hV.1 (hf₁ _).2).trans hV.2
  change (∫ p, poissonIIDPairExclusionSum f g p ∂P.prod positionArrayLaw) = _
  rw [integral_prod _ hF]
  change (∫ n, ∫ x : ℕ → X, poissonIIDPairExclusionSum f g (n, x) ∂positionArrayLaw ∂P) = _
  have hInner : (∫ n, ∫ x : ℕ → X, poissonIIDPairExclusionSum f g (n, x) ∂positionArrayLaw ∂P) =
      ∫ n, ∫ z, H n z ∂ν.prod ν ∂P :=
    integral_congr_ae (ae_of_all _ fun n ↦ integral_poissonIIDPairExclusionSum_fixedCount ν hf hg hf₁ hg₁ n)
  rw [hInner, integral_integral_swap hHI]
  congr with z
  change (∫ n, f z * countSecondFactorialPower (u z) n ∂P) = _
  rw [integral_const_mul, integral_countSecondFactorialPower_poissonMeasure a (hU₁ z)]

end NHBandPoisson
