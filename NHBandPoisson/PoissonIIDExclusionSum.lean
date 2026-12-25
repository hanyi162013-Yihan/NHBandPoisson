module

public import NHBandPoisson.PoissonIIDSample
public import NHBandPoisson.PoissonCountMean

/-! The expected sum over a distinguished point of an iid sample
reduces to the product expectation over the remaining points. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace NHBandPoisson

variable {X : Type*} [MeasurableSpace X]

def iidExclusionTerm {n : ℕ} (f : X → ℝ) (g : X × X → ℝ)
    (j : Fin (n + 1)) (x : Fin (n + 1) → X) : ℝ :=
  f (x j) * ∏ k : Fin n, g (x j, x (j.succAbove k))

theorem measurable_iidExclusionTerm {n : ℕ} {f : X → ℝ} {g : X × X → ℝ}
    (hf : Measurable f) (hg : Measurable g) (j : Fin (n + 1)) :
    Measurable (iidExclusionTerm f g j) := by
  apply (hf.comp (measurable_pi_apply j)).mul
  exact Finset.univ.measurable_fun_prod fun k _ ↦
    hg.comp ((measurable_pi_apply j).prodMk (measurable_pi_apply (j.succAbove k)))

theorem iidExclusionTerm_mem_Icc {n : ℕ} {f : X → ℝ} {g : X × X → ℝ}
    (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hg : ∀ x, g x ∈ Icc (0 : ℝ) 1)
    (j : Fin (n + 1)) (x : Fin (n + 1) → X) :
    iidExclusionTerm f g j x ∈ Icc (0 : ℝ) 1 := by
  have h0 : 0 ≤ ∏ k : Fin n, g (x j, x (j.succAbove k)) :=
    Finset.prod_nonneg fun k _ ↦ (hg _).1
  have h1 : (∏ k : Fin n, g (x j, x (j.succAbove k))) ≤ 1 :=
    Finset.prod_le_one₀ (fun k _ ↦ (hg _).1) (fun k _ ↦ (hg _).2)
  exact ⟨mul_nonneg (hf _).1 h0, (mul_le_of_le_one_left h0 (hf _).2).trans h1⟩

def poissonIIDExclusionSum (f : X → ℝ) (g : X × X → ℝ) (p : PoissonIIDSample X) : ℝ :=
  match p.1 with
  | 0 => 0
  | n + 1 => ∑ j : Fin (n + 1), iidExclusionTerm f g j (fun k ↦ p.2 k.val)

theorem measurable_poissonIIDExclusionSum {f : X → ℝ} {g : X × X → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (poissonIIDExclusionSum f g) := by
  apply measurable_from_prod_countable_right
  intro n
  cases n with
  | zero => exact measurable_const
  | succ n =>
      exact Finset.univ.measurable_fun_sum fun j _ ↦
        (measurable_iidExclusionTerm hf hg j).comp (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply k.val)

theorem poissonIIDExclusionSum_mem_Icc {f : X → ℝ} {g : X × X → ℝ}
    (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hg : ∀ x, g x ∈ Icc (0 : ℝ) 1)
    (p : PoissonIIDSample X) :
    poissonIIDExclusionSum f g p ∈ Icc (0 : ℝ) (p.1 : ℝ) := by
  rcases p with ⟨n, x⟩
  cases n with
  | zero => simp [poissonIIDExclusionSum]
  | succ n =>
      change 0 ≤ (∑ j : Fin (n + 1), iidExclusionTerm f g j (fun k ↦ x k.val)) ∧
        (∑ j : Fin (n + 1), iidExclusionTerm f g j (fun k ↦ x k.val)) ≤ (n + 1 : ℕ)
      refine ⟨Finset.sum_nonneg (fun j _ ↦ (iidExclusionTerm_mem_Icc hf hg j _).1), ?_⟩
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] using
        (Finset.sum_le_sum (f := fun j : Fin (n + 1) ↦ iidExclusionTerm f g j (fun k ↦ x k.val))
          (g := fun _ ↦ (1 : ℝ)) (s := Finset.univ) fun j _ ↦ (iidExclusionTerm_mem_Icc hf hg j _).2)

theorem integral_iidExclusionTerm (ν : Measure X) [IsProbabilityMeasure ν]
    {n : ℕ} {f : X → ℝ} {g : X × X → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf₁ : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hg₁ : ∀ x, g x ∈ Icc (0 : ℝ) 1) (j : Fin (n + 1)) :
    (∫ x, iidExclusionTerm f g j x ∂Measure.pi (fun _ : Fin (n + 1) ↦ ν)) =
      ∫ z, f z * (∫ w, g (z, w) ∂ν)^n ∂ν := by
  let D := Measure.pi (fun _ : Fin n ↦ ν)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ X) j
  have hP : MeasurePreserving e (Measure.pi (fun _ : Fin (n + 1) ↦ ν)) (ν.prod D) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ν) j
  let H (p : X × (Fin n → X)) := f p.1 * ∏ k : Fin n, g (p.1, p.2 k)
  have hEH (x : Fin (n + 1) → X) : iidExclusionTerm f g j x = H (e x) := rfl
  have hH : Measurable H := (hf.comp measurable_fst).mul
    (Finset.univ.measurable_fun_prod fun k _ ↦ hg.comp
      (measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd)))
  have hHi : Integrable H (ν.prod D) := by
    apply Integrable.of_bound hH.aestronglyMeasurable 1
    exact Eventually.of_forall fun p ↦ by
      have he : H p = iidExclusionTerm f g j (e.symm p) := (hEH (e.symm p)).trans (by rw [e.apply_symm_apply])
        |>.symm
      rw [he, Real.norm_of_nonneg (iidExclusionTerm_mem_Icc hf₁ hg₁ j _).1]
      exact (iidExclusionTerm_mem_Icc hf₁ hg₁ j _).2
  simp_rw [hEH]
  rw [hP.integral_comp' H, integral_prod H hHi]
  congr with z
  change (∫ w : Fin n → X, f z * ∏ k : Fin n, g (z, w k) ∂D) = _
  rw [integral_const_mul, integral_fintype_prod_eq_pow (fun w ↦ g (z, w)), Fintype.card_fin]

end NHBandPoisson
