module

public import NHBandPoisson.PoissonIIDTupleExclusionSum
public import Mathlib.Probability.Independence.InfinitePi

/-! The expected exclusion sum for an arbitrary finite tuple uses the
corresponding descending factorial of the Poisson count. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Classical NNReal

namespace NHBandPoisson

variable {X : Type*} [MeasurableSpace X] {I : Type*} [Fintype I]

set_option maxHeartbeats 6800000 in
theorem integral_poissonIIDTupleExclusionSum_fixedCount (ν : Measure X) [IsProbabilityMeasure ν]
    {f : (I → X) → ℝ} {g : (I → X) × X → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf₁ : ∀ z, f z ∈ Icc (0 : ℝ) 1) (hg₁ : ∀ z, g z ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    (∫ x : ℕ → X, poissonIIDTupleExclusionSum f g (n, x) ∂Measure.infinitePi (fun _ : ℕ ↦ ν)) =
      ∫ z : I → X, f z * countDescendingFactorialPower (Fintype.card I) (∫ w, g (z, w) ∂ν) n
        ∂Measure.pi (fun _ : I ↦ ν) := by
  let P := Measure.infinitePi (fun _ : ℕ ↦ ν)
  let Q := Measure.pi (fun _ : Fin n ↦ ν)
  let R (x : ℕ → X) (j : Fin n) := x j.val
  have hR : MeasurePreserving R P Q := by
    refine ⟨measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.val, ?_⟩
    rw [show Q = Measure.infinitePi (fun _ : Fin n ↦ ν) from (Measure.infinitePi_eq_pi _).symm]
    exact Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective
  let A (e : I ↪ Fin n) (x : ℕ → X) := iidTupleExclusionTerm f g e (R x)
  have hA e : Measurable (A e) := (measurable_iidTupleExclusionTerm hf hg e).comp hR.measurable
  have hInt e : Integrable (A e) P := Integrable.of_bound (hA e).aestronglyMeasurable 1
    (ae_of_all _ fun x ↦
      (Real.norm_of_nonneg (iidTupleExclusionTerm_mem_Icc hf₁ hg₁ e (R x)).1).trans_le
        (iidTupleExclusionTerm_mem_Icc hf₁ hg₁ e (R x)).2)
  have hMean e : (∫ x, A e x ∂P) =
      ∫ z : I → X, f z * (∫ w, g (z, w) ∂ν)^(n - Fintype.card I) ∂Measure.pi (fun _ : I ↦ ν) := by
    change (∫ x, iidTupleExclusionTerm f g e (R x) ∂P) = _
    rw [← integral_map hR.aemeasurable (measurable_iidTupleExclusionTerm hf hg e).aestronglyMeasurable, hR.map_eq]
    simpa only [Fintype.card_fin] using integral_iidTupleExclusionTerm ν hf hg hf₁ hg₁ e
  change (∫ x, ∑ e, A e x ∂P) = _
  rw [integral_finsetSum _ (fun e _ ↦ hInt e)]
  simp_rw [hMean, Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
    nsmul_eq_mul, ← integral_const_mul]
  congr with z
  unfold countDescendingFactorialPower
  ring

set_option maxHeartbeats 8000000 in
theorem integral_poissonIIDTupleExclusionSum (a : ℝ≥0) (ν : Measure X) [IsProbabilityMeasure ν]
    {f : (I → X) → ℝ} {g : (I → X) × X → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf₁ : ∀ z, f z ∈ Icc (0 : ℝ) 1) (hg₁ : ∀ z, g z ∈ Icc (0 : ℝ) 1) :
    (∫ p, poissonIIDTupleExclusionSum f g p ∂poissonIIDLaw a ν) =
      ∫ z : I → X, f z * ((a : ℝ)^(Fintype.card I) * Real.exp ((a : ℝ) * ((∫ w, g (z, w) ∂ν) - 1)))
        ∂Measure.pi (fun _ : I ↦ ν) := by
  let P := poissonMeasure a
  let S := Measure.infinitePi (fun _ : ℕ ↦ ν)
  let Q := Measure.pi (fun _ : I ↦ ν)
  let k := Fintype.card I
  let u (z : I → X) := ∫ w, g (z, w) ∂ν
  have hU : Measurable u := hg.stronglyMeasurable.integral_prod_right'.measurable
  have hU₁ z : u z ∈ Icc (0 : ℝ) 1 := by
    refine ⟨integral_nonneg (fun w ↦ (hg₁ (z, w)).1), ?_⟩
    have hInt : Integrable (fun w : X ↦ g (z, w)) ν :=
      Integrable.of_bound (hg.comp measurable_prodMk_left).aestronglyMeasurable 1 (ae_of_all _ fun w ↦
        (Real.norm_of_nonneg (hg₁ (z, w)).1).trans_le (hg₁ (z, w)).2)
    have h := integral_mono hInt (integrable_const (1 : ℝ)) (fun w ↦ (hg₁ (z, w)).2)
    simpa only [integral_const, probReal_univ, smul_eq_mul, mul_one, u] using h
  have hCountSeq : Integrable (fun p : ℕ × (ℕ → X) ↦ (p.1.descFactorial k : ℝ)) (P.prod S) :=
    (measurePreserving_fst (μ := P) (ν := S)).integrable_comp_of_integrable (integrable_poissonCount_descFactorial a k)
  have hCountTuple : Integrable (fun p : ℕ × (I → X) ↦ (p.1.descFactorial k : ℝ)) (P.prod Q) :=
    (measurePreserving_fst (μ := P) (ν := Q)).integrable_comp_of_integrable (integrable_poissonCount_descFactorial a k)
  have hF : Integrable (poissonIIDTupleExclusionSum f g) (P.prod S) :=
    hCountSeq.mono' (measurable_poissonIIDTupleExclusionSum hf hg).aestronglyMeasurable (ae_of_all _ fun p ↦
      (Real.norm_of_nonneg (poissonIIDTupleExclusionSum_mem_Icc hf₁ hg₁ p).1).trans_le
        (poissonIIDTupleExclusionSum_mem_Icc hf₁ hg₁ p).2)
  let H (n : ℕ) (z : I → X) := f z * countDescendingFactorialPower k (u z) n
  have hHM : Measurable (uncurry H) := by
    apply measurable_from_prod_countable_right
    intro n
    change Measurable (fun z : I → X ↦ f z * ((n.descFactorial k : ℝ) * u z^(n - k)))
    exact hf.mul (measurable_const.mul (hU.pow_const (n - k)))
  have hHI : Integrable (uncurry H) (P.prod Q) := by
    apply hCountTuple.mono' hHM.aestronglyMeasurable
    refine ae_of_all _ fun p ↦ ?_
    have hV := countDescendingFactorialPower_mem_Icc k (hU₁ p.2) p.1
    change ‖f p.2 * countDescendingFactorialPower k (u p.2) p.1‖ ≤ (p.1.descFactorial k : ℝ)
    rw [Real.norm_of_nonneg (mul_nonneg (hf₁ _).1 hV.1)]
    exact (mul_le_of_le_one_left hV.1 (hf₁ _).2).trans hV.2
  change (∫ p, poissonIIDTupleExclusionSum f g p ∂P.prod S) = _
  rw [integral_prod _ hF]
  change (∫ n, ∫ x : ℕ → X, poissonIIDTupleExclusionSum f g (n, x) ∂S ∂P) = _
  have hInner : (∫ n, ∫ x : ℕ → X, poissonIIDTupleExclusionSum f g (n, x) ∂S ∂P) =
      ∫ n, ∫ z, H n z ∂Q ∂P :=
    integral_congr_ae (ae_of_all _ fun n ↦ integral_poissonIIDTupleExclusionSum_fixedCount ν hf hg hf₁ hg₁ n)
  rw [hInner, integral_integral_swap hHI]
  congr with z
  change (∫ n, f z * countDescendingFactorialPower k (u z) n ∂P) = _
  rw [integral_const_mul, (integral_countDescendingFactorialPower_poissonMeasure a k (hU₁ z).1).2]

end NHBandPoisson
