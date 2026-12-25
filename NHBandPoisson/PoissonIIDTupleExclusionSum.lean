module

public import NHBandPoisson.PoissonIIDExclusionSum
public import NHBandPoisson.PoissonCountDescendingFactorialGenerating
public import Mathlib.Data.Fintype.CardEmbedding

/-! Distinct candidate labels and their complementary competitor
labels are independent finite iid arrays. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Classical

namespace NHBandPoisson

variable {X : Type*} [MeasurableSpace X] {I T : Type*} [Fintype I] [Fintype T]

def iidTupleExclusionTerm (f : (I → X) → ℝ) (g : (I → X) × X → ℝ)
    (e : I ↪ T) (x : T → X) : ℝ :=
  let z := x ∘ e
  f z * ∏ j : {j : T // j ∉ range e}, g (z, x j.val)

theorem measurable_iidTupleExclusionTerm {f : (I → X) → ℝ} {g : (I → X) × X → ℝ}
    (hf : Measurable f) (hg : Measurable g) (e : I ↪ T) :
    Measurable (iidTupleExclusionTerm f g e) := by
  have hZ : Measurable (fun x : T → X ↦ x ∘ e) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (e i)
  change Measurable (fun x : T → X ↦ f (x ∘ e) *
    ∏ j : {j : T // j ∉ range e}, g (x ∘ e, x j.val))
  exact (hf.comp hZ).mul (Finset.univ.measurable_fun_prod fun j _ ↦
    hg.comp (hZ.prodMk (measurable_pi_apply j.val)))

theorem iidTupleExclusionTerm_mem_Icc {f : (I → X) → ℝ} {g : (I → X) × X → ℝ}
    (hf : ∀ z, f z ∈ Icc (0 : ℝ) 1) (hg : ∀ z, g z ∈ Icc (0 : ℝ) 1)
    (e : I ↪ T) (x : T → X) :
    iidTupleExclusionTerm f g e x ∈ Icc (0 : ℝ) 1 := by
  let z := x ∘ e
  have h₀ : 0 ≤ ∏ j : {j : T // j ∉ range e}, g (z, x j.val) :=
    Finset.prod_nonneg fun _ _ ↦ (hg _).1
  have h₁ : (∏ j : {j : T // j ∉ range e}, g (z, x j.val)) ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ ↦ (hg _).1) (fun _ _ ↦ (hg _).2)
  exact ⟨mul_nonneg (hf z).1 h₀, (mul_le_of_le_one_left h₀ (hf z).2).trans h₁⟩

def poissonIIDTupleExclusionSum (f : (I → X) → ℝ) (g : (I → X) × X → ℝ)
    (p : PoissonIIDSample X) : ℝ :=
  ∑ e : I ↪ Fin p.1, iidTupleExclusionTerm f g e (fun j ↦ p.2 j.val)

theorem measurable_poissonIIDTupleExclusionSum {f : (I → X) → ℝ} {g : (I → X) × X → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (poissonIIDTupleExclusionSum f g) := by
  apply measurable_from_prod_countable_right
  intro n
  exact Finset.univ.measurable_fun_sum fun e _ ↦
    (measurable_iidTupleExclusionTerm hf hg e).comp (measurable_pi_iff.mpr fun j : Fin n ↦ measurable_pi_apply j.val)

theorem poissonIIDTupleExclusionSum_mem_Icc {f : (I → X) → ℝ} {g : (I → X) × X → ℝ}
    (hf : ∀ z, f z ∈ Icc (0 : ℝ) 1) (hg : ∀ z, g z ∈ Icc (0 : ℝ) 1) (p : PoissonIIDSample X) :
    poissonIIDTupleExclusionSum f g p ∈ Icc (0 : ℝ) (p.1.descFactorial (Fintype.card I) : ℝ) := by
  constructor
  · exact Finset.sum_nonneg fun e _ ↦ (iidTupleExclusionTerm_mem_Icc hf hg e _).1
  · calc
      _ ≤ ∑ _ : I ↪ Fin p.1, (1 : ℝ) :=
        Finset.sum_le_sum fun e _ ↦ (iidTupleExclusionTerm_mem_Icc hf hg e _).2
      _ = _ := by simp [Fintype.card_embedding_eq]

theorem exists_iidTupleSplit (ν : Measure X) [SigmaFinite ν] (e : I ↪ T) :
    ∃ E : (T → X) ≃ᵐ ((I → X) × ({j : T // j ∉ range e} → X)),
      MeasurePreserving E (Measure.pi (fun _ : T ↦ ν))
        ((Measure.pi (fun _ : I ↦ ν)).prod (Measure.pi (fun _ : {j : T // j ∉ range e} ↦ ν))) ∧
      ∀ x, E x = (x ∘ e, fun j ↦ x j.val) := by
  let C := {j : T // j ∉ range e}
  letI : Fintype (range e) := Subtype.fintype (· ∈ range e)
  let D := Measure.pi (fun _ : C ↦ ν)
  let P := Measure.pi (fun _ : T ↦ ν)
  let Q := Measure.pi (fun _ : I ↦ ν)
  let Y := (I → X) × (C → X)
  let v : I ≃ range e := Equiv.ofInjective e e.injective
  let e₀ := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : T ↦ X) (· ∈ range e)
  let e₁ := MeasurableEquiv.piCongrLeft (fun _ : I ↦ X) v.symm
  let E : (T → X) ≃ᵐ Y := e₀.trans (e₁.prodCongr (MeasurableEquiv.refl (C → X)))
  have hP₀ : MeasurePreserving e₀ P ((Measure.pi (fun _ : range e ↦ ν)).prod D) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : T ↦ ν) (· ∈ range e)
  have hP₁ : MeasurePreserving e₁ (Measure.pi (fun _ : range e ↦ ν)) Q :=
    measurePreserving_piCongrLeft (fun _ : I ↦ ν) v.symm
  have hP : MeasurePreserving E P (Q.prod D) := (hP₁.prod (MeasurePreserving.id D)).comp hP₀
  have hPos (x : T → X) : (E x).1 = x ∘ e := by
    funext i
    change e₁ (fun j : range e ↦ x j.val) i = x (e i)
    have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : I ↦ X) v.symm (fun j : range e ↦ x j.val) (v i)
    rwa [v.symm_apply_apply] at h
  exact ⟨E, hP, fun x ↦ Prod.ext (hPos x) rfl⟩

set_option maxHeartbeats 5200000 in
theorem integral_iidTupleExclusionTerm (ν : Measure X) [IsProbabilityMeasure ν]
    {f : (I → X) → ℝ} {g : (I → X) × X → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf₁ : ∀ z, f z ∈ Icc (0 : ℝ) 1) (hg₁ : ∀ z, g z ∈ Icc (0 : ℝ) 1) (e : I ↪ T) :
    (∫ x, iidTupleExclusionTerm f g e x ∂Measure.pi (fun _ : T ↦ ν)) =
      ∫ z : I → X, f z * (∫ w, g (z, w) ∂ν)^(Fintype.card T - Fintype.card I) ∂Measure.pi (fun _ : I ↦ ν) := by
  let C := {j : T // j ∉ range e}
  let D := Measure.pi (fun _ : C ↦ ν)
  let Q := Measure.pi (fun _ : I ↦ ν)
  let Y := (I → X) × (C → X)
  obtain ⟨E, hP, hE⟩ := exists_iidTupleSplit ν e
  let H (p : Y) := f p.1 * ∏ j : C, g (p.1, p.2 j)
  have hEval (x : T → X) : iidTupleExclusionTerm f g e x = H (E x) := by
    rw [hE]
    rfl
  have hH : Measurable H := (hf.comp measurable_fst).mul
    (Finset.univ.measurable_fun_prod fun j _ ↦ hg.comp
      (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd)))
  have hHi : Integrable H (Q.prod D) := by
    apply Integrable.of_bound hH.aestronglyMeasurable 1
    exact Eventually.of_forall fun p ↦ by
      have h := hEval (E.symm p)
      rw [E.apply_symm_apply] at h
      rw [← h, Real.norm_of_nonneg (iidTupleExclusionTerm_mem_Icc hf₁ hg₁ e _).1]
      exact (iidTupleExclusionTerm_mem_Icc hf₁ hg₁ e _).2
  have hCard : Fintype.card C = Fintype.card T - Fintype.card I := by
    change Fintype.card (↥((range e)ᶜ : Set T)) = _
    rw [Fintype.card_compl_set, Fintype.card_range e]
  simp_rw [hEval]
  rw [hP.integral_comp' H, integral_prod H hHi]
  congr with z
  change (∫ w : C → X, f z * ∏ j : C, g (z, w j) ∂D) = _
  rw [integral_const_mul, integral_fintype_prod_eq_pow (fun w ↦ g (z, w)), hCard]

end NHBandPoisson
