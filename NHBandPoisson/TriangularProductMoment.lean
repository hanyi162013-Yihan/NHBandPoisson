module

public import Mathlib.MeasureTheory.Integral.Pi

/-! Integrating successive resolvent factors over independent
diagonal blocks. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

variable {X : Type*} [MeasurableSpace X] [Nonempty X]

omit [Nonempty X] in
theorem measurable_finCons {n : ℕ} :
    Measurable (fun p : X × (Fin n → X) ↦ Fin.cons (α := fun _ : Fin (n+1) ↦ X) p.1 p.2) := by
  apply measurable_pi_iff.mpr
  intro i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simpa only [Fin.cons_zero] using (measurable_fst : Measurable (Prod.fst : X × (Fin n → X) → X))
  · simpa only [Fin.cons_succ,Function.comp_def] using
      ((measurable_pi_apply j).comp (measurable_snd : Measurable (Prod.snd : X × (Fin n → X) → Fin n → X)))

/-- When factor (j) only depends on variables from (j) onward,
uniform bounds integrating its own coordinate multiply in order. -/
theorem lintegral_triangularProduct_le (μ : Measure X) [IsProbabilityMeasure μ]
    (B : ℝ≥0∞) (n : ℕ) (f : Fin n → (Fin n → X) → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i))
    (hs : ∀ i x y, (∀ j, i≤j → x j=y j) → f i x=f i y)
    (hB : ∀ i x, (∫⁻ a, f i (Function.update x i a) ∂μ)≤B) :
    (∫⁻ x, ∏ i : Fin n, f i x ∂Measure.pi (fun _ : Fin n ↦ μ))≤B^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    let x₀ : X := Classical.choice ‹Nonempty X›
    let T (x : Fin n → X) := Fin.cons (α := fun _ : Fin (n+1) ↦ X) x₀ x
    let g (i : Fin n) (x : Fin n → X) := f i.succ (T x)
    let ν := Measure.pi (fun _ : Fin n ↦ μ)
    let G (x : Fin n → X) := ∏ i : Fin n, g i x
    let F (x : Fin (n+1) → X) := ∏ i : Fin (n+1), f i x
    have hT : Measurable T := measurable_finCons.comp (measurable_const.prodMk measurable_id)
    have hg (i : Fin n) : Measurable (g i) := (hf i.succ).comp hT
    have htail (i : Fin n) (x y : Fin n → X) (h : ∀ j, i≤j → x j=y j) : g i x=g i y := by
      apply hs
      intro j hj
      refine Fin.cases ?_ (fun k hk ↦ ?_) j hj
      · intro h0
        change i.val+1≤0 at h0
        omega
      · exact h k (Fin.succ_le_succ_iff.mp hk)
    have hBg (i : Fin n) (x : Fin n → X) : (∫⁻ a, g i (Function.update x i a) ∂μ)≤B := by
      unfold g T
      simp_rw [Fin.cons_update]
      exact hB i.succ (T x)
    have hI := ih g hg htail hBg
    have hF : Measurable F := Finset.measurable_fun_prod _ fun i _ ↦ hf i
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ X) 0
    have he := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) ↦ μ) 0).symm e
    have hCons (p : X × (Fin n → X)) : e.symm p=Fin.cons (α := fun _ : Fin (n+1) ↦ X) p.1 p.2 := by
      rw [show e = MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ X) 0 from rfl,
        MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv_zero]
      rfl
    have hProd (a : X) (x : Fin n → X) : F (Fin.cons (α := fun _ : Fin (n+1) ↦ X) a x)=f 0 (Fin.cons (α := fun _ : Fin (n+1) ↦ X) a x)*G x := by
      unfold F G
      rw [Fin.prod_univ_succ]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      unfold g T
      apply hs
      intro j hj
      refine Fin.cases ?_ (fun k _ ↦ ?_) j hj
      · intro h0
        change i.val+1≤0 at h0
        omega
      · rfl
    have hF0 (x : Fin n → X) : Measurable (fun a ↦ f 0 (Fin.cons (α := fun _ : Fin (n+1) ↦ X) a x)) :=
      (hf 0).comp (measurable_finCons.comp (measurable_id.prodMk measurable_const))
    have hB0 (x : Fin n → X) : (∫⁻ a, f 0 (Fin.cons (α := fun _ : Fin (n+1) ↦ X) a x) ∂μ)≤B := by
      have h := hB 0 (T x)
      simp only [T,Fin.update_cons_zero] at h
      exact h
    calc
      _ = ∫⁻ p, F (e.symm p) ∂μ.prod ν := (he.lintegral_comp hF).symm
      _ = ∫⁻ x, ∫⁻ a, F (Fin.cons (α := fun _ : Fin (n+1) ↦ X) a x) ∂μ ∂ν := by
        simp_rw [hCons]
        exact lintegral_prod_symm _ (hF.comp measurable_finCons).aemeasurable
      _ ≤ ∫⁻ x, B*G x ∂ν := by
        apply lintegral_mono
        intro x
        simp_rw [hProd]
        rw [lintegral_mul_const _ (hF0 x)]
        exact mul_le_mul_of_nonneg_right (hB0 x) zero_le
      _ = B*(∫⁻ x, G x ∂ν) := lintegral_const_mul _ (Finset.measurable_fun_prod _ fun i _ ↦ hg i)
      _ ≤ _ := (mul_le_mul_of_nonneg_left hI zero_le).trans_eq (pow_succ' B n).symm

end NHBandPoisson
