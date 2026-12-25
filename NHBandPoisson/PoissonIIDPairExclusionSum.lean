module

public import NHBandPoisson.PoissonIIDExclusionSum

/-! Extract two distinct labels of a fixed iid sample and integrate
over the remaining independent competitors. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set

namespace NHBandPoisson

variable {X : Type*} [MeasurableSpace X]

def iidPairExclusionTerm {n : ℕ} (f : X × X → ℝ) (g : (X × X) × X → ℝ)
    (i : Fin (n + 2)) (j : Fin (n + 1)) (x : Fin (n + 2) → X) : ℝ :=
  let p := (x i, x (i.succAbove j))
  f p * ∏ k : Fin n, g (p, x (i.succAbove (j.succAbove k)))

theorem measurable_iidPairExclusionTerm {n : ℕ} {f : X × X → ℝ} {g : (X × X) × X → ℝ}
    (hf : Measurable f) (hg : Measurable g) (i : Fin (n + 2)) (j : Fin (n + 1)) :
    Measurable (iidPairExclusionTerm f g i j) := by
  let P (x : Fin (n + 2) → X) := (x i, x (i.succAbove j))
  have hP : Measurable P := (measurable_pi_apply i).prodMk (measurable_pi_apply (i.succAbove j))
  apply (hf.comp hP).mul
  exact Finset.univ.measurable_fun_prod fun k _ ↦
    hg.comp (hP.prodMk (measurable_pi_apply (i.succAbove (j.succAbove k))))

theorem iidPairExclusionTerm_mem_Icc {n : ℕ} {f : X × X → ℝ} {g : (X × X) × X → ℝ}
    (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hg : ∀ x, g x ∈ Icc (0 : ℝ) 1)
    (i : Fin (n + 2)) (j : Fin (n + 1)) (x : Fin (n + 2) → X) :
    iidPairExclusionTerm f g i j x ∈ Icc (0 : ℝ) 1 := by
  let p := (x i, x (i.succAbove j))
  have h₀ : 0 ≤ ∏ k : Fin n, g (p, x (i.succAbove (j.succAbove k))) :=
    Finset.prod_nonneg fun _ _ ↦ (hg _).1
  have h₁ : (∏ k : Fin n, g (p, x (i.succAbove (j.succAbove k)))) ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ ↦ (hg _).1) (fun _ _ ↦ (hg _).2)
  exact ⟨mul_nonneg (hf p).1 h₀, (mul_le_of_le_one_left h₀ (hf p).2).trans h₁⟩

def poissonIIDPairExclusionSum (f : X × X → ℝ) (g : (X × X) × X → ℝ) (p : PoissonIIDSample X) : ℝ :=
  match p.1 with
  | 0 => 0
  | 1 => 0
  | n + 2 => ∑ i : Fin (n + 2), ∑ j : Fin (n + 1), iidPairExclusionTerm f g i j (fun k ↦ p.2 k.val)

theorem measurable_poissonIIDPairExclusionSum {f : X × X → ℝ} {g : (X × X) × X → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (poissonIIDPairExclusionSum f g) := by
  apply measurable_from_prod_countable_right
  intro n
  match n with
  | 0 => exact measurable_const
  | 1 => exact measurable_const
  | n + 2 =>
      exact Finset.univ.measurable_fun_sum fun i _ ↦ Finset.univ.measurable_fun_sum fun j _ ↦
        (measurable_iidPairExclusionTerm hf hg i j).comp (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply k.val)

theorem poissonIIDPairExclusionSum_mem_Icc {f : X × X → ℝ} {g : (X × X) × X → ℝ}
    (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hg : ∀ x, g x ∈ Icc (0 : ℝ) 1)
    (p : PoissonIIDSample X) :
    poissonIIDPairExclusionSum f g p ∈ Icc (0 : ℝ) ((p.1 : ℝ)^2) := by
  rcases p with ⟨n, x⟩
  match n with
  | 0 => simp [poissonIIDPairExclusionSum]
  | 1 => simp [poissonIIDPairExclusionSum]
  | n + 2 =>
      let u (i : Fin (n + 2)) (j : Fin (n + 1)) := iidPairExclusionTerm f g i j (fun k ↦ x k.val)
      change 0 ≤ (∑ i, ∑ j, u i j) ∧ (∑ i, ∑ j, u i j) ≤ (↑(n + 2) : ℝ)^2
      refine ⟨Finset.sum_nonneg (fun i _ ↦ Finset.sum_nonneg fun j _ ↦
        (iidPairExclusionTerm_mem_Icc hf hg i j _).1), ?_⟩
      have h : (∑ i, ∑ j, u i j) ≤ ∑ _ : Fin (n + 2), ∑ _ : Fin (n + 1), (1 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ (iidPairExclusionTerm_mem_Icc hf hg i j _).2
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
      refine h.trans ?_
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show n + 1 ≤ n + 2 by omega)) (Nat.cast_nonneg _)

set_option maxHeartbeats 3400000 in
theorem integral_iidPairExclusionTerm (ν : Measure X) [IsProbabilityMeasure ν]
    {n : ℕ} {f : X × X → ℝ} {g : (X × X) × X → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf₁ : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hg₁ : ∀ x, g x ∈ Icc (0 : ℝ) 1)
    (i : Fin (n + 2)) (j : Fin (n + 1)) :
    (∫ x, iidPairExclusionTerm f g i j x ∂Measure.pi (fun _ : Fin (n + 2) ↦ ν)) =
      ∫ z : X × X, f z * (∫ w, g (z, w) ∂ν)^n ∂ν.prod ν := by
  let D := Measure.pi (fun _ : Fin n ↦ ν)
  let P := Measure.pi (fun _ : Fin (n + 2) ↦ ν)
  let e₀ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) ↦ X) i
  let e₁ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ X) j
  let e₂ : X × (X × (Fin n → X)) ≃ᵐ (X × X) × (Fin n → X) := MeasurableEquiv.prodAssoc.symm
  let e := (e₀.trans ((MeasurableEquiv.refl X).prodCongr e₁)).trans e₂
  have hp₀ : MeasurePreserving e₀ P (ν.prod (Measure.pi (fun _ : Fin (n + 1) ↦ ν))) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 2) ↦ ν) i
  have hp₁ : MeasurePreserving e₁ (Measure.pi (fun _ : Fin (n + 1) ↦ ν)) (ν.prod D) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ν) j
  have hp₂ : MeasurePreserving e₂ (ν.prod (ν.prod D)) ((ν.prod ν).prod D) :=
    (measurePreserving_prodAssoc ν ν D).symm _
  have hP : MeasurePreserving e P ((ν.prod ν).prod D) :=
    hp₂.comp (((MeasurePreserving.id ν).prod hp₁).comp hp₀)
  let H (p : (X × X) × (Fin n → X)) := f p.1 * ∏ k : Fin n, g (p.1, p.2 k)
  have hEH (x : Fin (n + 2) → X) : iidPairExclusionTerm f g i j x = H (e x) := rfl
  have hH : Measurable H := (hf.comp measurable_fst).mul
    (Finset.univ.measurable_fun_prod fun k _ ↦ hg.comp
      (measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd)))
  have hHi : Integrable H ((ν.prod ν).prod D) := by
    apply Integrable.of_bound hH.aestronglyMeasurable 1
    exact Eventually.of_forall fun p ↦ by
      have he : H p = iidPairExclusionTerm f g i j (e.symm p) := (hEH (e.symm p)).trans (by rw [e.apply_symm_apply]) |>.symm
      rw [he, Real.norm_of_nonneg (iidPairExclusionTerm_mem_Icc hf₁ hg₁ i j _).1]
      exact (iidPairExclusionTerm_mem_Icc hf₁ hg₁ i j _).2
  simp_rw [hEH]
  rw [hP.integral_comp' H, integral_prod H hHi]
  congr with z
  change (∫ w : Fin n → X, f z * ∏ k : Fin n, g (z, w k) ∂D) = _
  rw [integral_const_mul, integral_fintype_prod_eq_pow (fun w ↦ g (z, w)), Fintype.card_fin]

end NHBandPoisson
