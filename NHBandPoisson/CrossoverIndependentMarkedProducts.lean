module

public import NHBandPoisson.IndependentAlgebraProductAveraging
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Normed.Operator.Mul

/-! Independent characteristic marks in compact blocks can be inserted
in an ordered product and then removed one block at a time. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped BigOperators

namespace NHBandPoisson

variable {X A : Type*} [MeasurableSpace X] [NormedRing A] [NormedAlgebra ℂ A]
  [NormedSpace ℝ A] [CompleteSpace A]

set_option maxHeartbeats 8500000 in
theorem integrable_and_integral_orderedAlgebraProduct_eq {n : ℕ}
    (μ : Fin n→Measure X) [∀ i,IsProbabilityMeasure (μ i)]
    (f : Fin n→X→A) (hf : ∀ i,Integrable (f i) (μ i)) :
    Integrable (fun x : Fin n→X ↦ orderedAlgebraProduct (fun i ↦ f i (x i))) (Measure.pi μ) ∧
    (∫ x : Fin n→X,orderedAlgebraProduct (fun i ↦ f i (x i)) ∂Measure.pi μ) =
      orderedAlgebraProduct (fun i ↦ ∫ x,f i x ∂μ i) := by
  induction n with
  | zero => simp [orderedAlgebraProduct,probReal_univ]
  | succ n ih =>
    let μ' (i : Fin n) := μ i.succ
    let g (x : Fin n→X) := orderedAlgebraProduct (fun i ↦ f i.succ (x i))
    let F (x : Fin (n+1)→X) := orderedAlgebraProduct (fun i ↦ f i (x i))
    let e : (Fin (n+1)→X) ≃ᵐ (X × (Fin n→X)) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ X) 0
    have he : MeasurePreserving e (Measure.pi μ) ((μ 0).prod (Measure.pi μ')) :=
      measurePreserving_piFinSuccAbove μ 0
    obtain ⟨hg,hgInt⟩ := ih μ' (fun i ↦ f i.succ) (fun i ↦ hf i.succ)
    have hEq : F ∘ e.symm = fun z ↦ f 0 z.1*g z.2 := by
      funext z
      simp only [Function.comp_def,F,e,g,orderedAlgebraProduct_succ,
        MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
        Fin.insertNth_zero,Equiv.coe_fn_mk,Fin.cons_succ,Fin.zero_succAbove,cast_eq,Fin.cons_zero]
    have hInt : Integrable (fun z : X × (Fin n→X) ↦ f 0 z.1*g z.2)
        ((μ 0).prod (Measure.pi μ')) :=
      (hf 0).op_fst_snd (by fun_prop) ⟨1,by simpa only [one_mul] using norm_mul_le⟩ hg
    refine ⟨(he.symm.integrable_comp_emb e.symm.measurableEmbedding).mp (hEq.symm ▸ hInt),?_⟩
    calc
      _ = ∫ z : X × (Fin n→X),f 0 z.1*g z.2 ∂(μ 0).prod (Measure.pi μ') := by
        change (∫ x,F x ∂Measure.pi μ)=_
        rw [← he.symm.integral_comp']
        change (∫ x,(F ∘ e.symm) x ∂(μ 0).prod (Measure.pi μ'))=_
        rw [hEq]
      _ = (∫ x,f 0 x ∂μ 0)*(∫ x,g x ∂Measure.pi μ') :=
        integral_prod_bilin (ContinuousLinearMap.mul ℂ A) (hf 0) hg
      _ = _ := by rw [hgInt,orderedAlgebraProduct_succ]; rfl

omit [NormedAlgebra ℂ A] [NormedSpace ℝ A] [CompleteSpace A] in
theorem norm_orderedAlgebraProduct_sub_le {n : ℕ} (a b : Fin n→A)
    (ha : ∀ i,‖a i‖≤1) (hb : ∀ i,‖b i‖≤1) (hOne : ‖(1:A)‖≤1) :
    ‖orderedAlgebraProduct a-orderedAlgebraProduct b‖≤∑ i,‖a i-b i‖ := by
  have hProd {n : ℕ} (x : Fin n→A) (hx : ∀ i,‖x i‖≤1) : ‖orderedAlgebraProduct x‖≤1 := by
    induction n with
    | zero => simpa [orderedAlgebraProduct] using hOne
    | succ n ih =>
      rw [orderedAlgebraProduct_succ]
      simpa only [one_mul] using (norm_mul_le _ _).trans (mul_le_mul
        (hx 0) (ih (x ∘ Fin.succ) (fun i ↦ hx i.succ)) (norm_nonneg _) zero_le_one)
  induction n with
  | zero => simp [orderedAlgebraProduct]
  | succ n ih =>
    let P := orderedAlgebraProduct (a ∘ Fin.succ)
    let Q := orderedAlgebraProduct (b ∘ Fin.succ)
    rw [orderedAlgebraProduct_succ,orderedAlgebraProduct_succ,Fin.sum_univ_succ]
    change ‖a 0*P-b 0*Q‖≤‖a 0-b 0‖+_
    have hEq : a 0*P-b 0*Q=(a 0-b 0)*P+b 0*(P-Q) := by
      simp only [sub_mul,mul_sub]
      abel
    have hP : ‖P‖≤1 := hProd _ (fun i ↦ ha i.succ)
    rw [hEq]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hP)
    · exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (hb 0)).trans
        (ih (a ∘ Fin.succ) (b ∘ Fin.succ) (fun i ↦ ha i.succ) (fun i ↦ hb i.succ)))

set_option maxHeartbeats 8500000 in
theorem norm_integral_orderedAlgebraProduct_characteristic_sub_le {n : ℕ}
    (μ : Fin n→Measure X) [∀ i,IsProbabilityMeasure (μ i)]
    (f : Fin n→X→A) (c : Fin n→X→ℂ)
    (hf : ∀ i,Integrable (f i) (μ i)) (hc : ∀ i,Integrable (c i) (μ i))
    (hF : ∀ i x,‖f i x‖≤1) (hC : ∀ i x,‖c i x‖≤1) (hOne : ‖(1:A)‖≤1) :
    ‖(∫ x : Fin n→X,(∏ i,c i (x i)) • orderedAlgebraProduct (fun i ↦ f i (x i)) ∂Measure.pi μ)-
      (∏ i,∫ x,c i x ∂μ i) •
        (∫ x : Fin n→X,orderedAlgebraProduct (fun i ↦ f i (x i)) ∂Measure.pi μ)‖≤
      ∑ i,‖(∫ x,c i x • f i x ∂μ i)-(∫ x,c i x ∂μ i) • (∫ x,f i x ∂μ i)‖ := by
  have hFactor {m : ℕ} (b : Fin m→ℂ) (a : Fin m→A) :
      orderedAlgebraProduct (fun i ↦ b i • a i)=(∏ i,b i) • orderedAlgebraProduct a := by
    induction m with
    | zero => simp [orderedAlgebraProduct]
    | succ m ih =>
      rw [orderedAlgebraProduct_succ,orderedAlgebraProduct_succ,Fin.prod_univ_succ]
      change (b 0 • a 0)*orderedAlgebraProduct (fun i : Fin m ↦ b i.succ • a i.succ)=_
      rw [ih,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,smul_smul]
      rfl
  have hI (i : Fin n) : Integrable (fun x ↦ c i x • f i x) (μ i) :=
    (hf i).bdd_smul 1 (hc i).aestronglyMeasurable (ae_of_all _ (hC i))
  have hMarked :
      (∫ x : Fin n→X,(∏ i,c i (x i)) • orderedAlgebraProduct (fun i ↦ f i (x i)) ∂Measure.pi μ) =
        orderedAlgebraProduct (fun i ↦ ∫ x,c i x • f i x ∂μ i) := by
    simp_rw [← hFactor]
    exact (integrable_and_integral_orderedAlgebraProduct_eq μ _ hI).2
  rw [hMarked,(integrable_and_integral_orderedAlgebraProduct_eq μ f hf).2,← hFactor]
  apply norm_orderedAlgebraProduct_sub_le _ _ _ _ hOne
  · intro i
    have H (x : X) : ‖c i x • f i x‖≤1 := by
      rw [norm_smul]
      simpa only [one_mul] using mul_le_mul (hC i x) (hF i x) (norm_nonneg _) zero_le_one
    simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const (μ:=μ i) (ae_of_all _ H)
  · intro i
    rw [norm_smul]
    have h₁ : ‖∫ x,c i x ∂μ i‖≤1 := by
      simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const (μ:=μ i) (ae_of_all _ (hC i))
    have h₂ : ‖∫ x,f i x ∂μ i‖≤1 := by
      simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const (μ:=μ i) (ae_of_all _ (hF i))
    simpa only [one_mul] using mul_le_mul h₁ h₂ (norm_nonneg _) zero_le_one

end NHBandPoisson
