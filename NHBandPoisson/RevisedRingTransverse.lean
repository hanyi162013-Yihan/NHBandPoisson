module

public import NHBandPoisson.RevisedRingForms
public import NHBandPoisson.RevisedOpenFunctional

/-! The transverse factor in (C.5). The generating polynomial sums
exactly the supported contingency tables, including when the residual
degree is infeasible. -/

@[expose] public noncomputable section

open Matrix MvPolynomial Finset
open NHBandPoisson.RevisedOpen

namespace NHBandPoisson.RevisedRing

variable {I B : Type*} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]

theorem determinantMoment_real_eq_coeff (A : B → Matrix I I ℝ) (r : I → B) :
    determinantMoment ((fun b ↦ Complex.ofRealHom.mapMatrix (A b)) ∘ r) =
      Complex.ofReal ((∏ b, ((rowDegree r b).factorial : ℝ)) *
        (linearPencil A).det.coeff (rowDegree r)) := by
  rw [determinantMoment_eq_coeff, ← map_linearPencil, ← RingHom.map_det, coeff_map]
  simp

def transverseForms (P : B → B → Prop) [DecidableRel P] (c : I → B) (b : B) : Matrix I I ℝ :=
  Matrix.diagonal fun j ↦ if P b (c j) then 1 else 0

def neighborSum (P : B → B → Prop) [DecidableRel P] (j : B) : MvPolynomial B ℝ :=
  ∑ i, if P i j then X i else 0

omit [DecidableEq B] in
theorem det_transverse (P : B → B → Prop) [DecidableRel P] (c : I → B) :
    (linearPencil (transverseForms P c)).det = ∏ j, neighborSum P (c j) := by
  have h : linearPencil (transverseForms P c) =
      Matrix.diagonal fun j ↦ neighborSum P (c j) := by
    ext i j : 1
    by_cases hij : i = j
    · subst j
      simp [linearPencil,transverseForms,neighborSum,ite_mul]
    · simp [linearPencil,transverseForms,hij]
  rw [h,Matrix.det_diagonal]

omit [DecidableEq I] in
private theorem exists_rows {P : B → B → Prop} [DecidableRel P] {d : B →₀ ℕ}
    {c : I → B} {T : B → B → ℕ} (hT : T ∈ canonicalSupportedTables d (rowDegree c) P) :
    ∃ r : I → B, rowDegree r = d := by
  obtain ⟨hr,hc,_⟩ := (mem_canonicalSupportedTables _ _ _ _).mp hT
  let e := ((labelPreservingEquivFibers c (allocationCellCol (B := T))).symm fun b ↦
    Fintype.equivOfCardEq (by rw [card_allocationCellColFiber,hc,rowDegree_apply])).val
  refine ⟨allocationCellRow ∘ e, ?_⟩
  ext b
  rw [rowDegree_apply, ← hr, ← card_allocationCellRowFiber]
  exact Fintype.card_congr (e.subtypeEquiv (fun _ ↦ Iff.rfl))

theorem transverse_coeff (P : B → B → Prop) [DecidableRel P] (c : I → B) (d : B →₀ ℕ) :
    (linearPencil (transverseForms P c)).det.coeff d =
      (∏ j, ((rowDegree c j).factorial : ℝ)) *
        ∑ T ∈ canonicalSupportedTables d (rowDegree c) P, tableWeight T := by
  by_cases h : ∃ r : I → B, rowDegree r = d
  · obtain ⟨r,rfl⟩ := h
    have he := determinantMoment_supportedTransverse_canonical (Equiv.refl I) r c
      (rowDegree r) (rowDegree c) (fun b ↦ (rowDegree_apply _ _).symm)
      (fun b ↦ (rowDegree_apply _ _).symm) P
    have he' : (fun x ↦ Matrix.diagonal
        (fun j ↦ if P (r x) (c ((Equiv.refl I) j)) then (1 : ℂ) else 0)) =
        (fun b ↦ Complex.ofRealHom.mapMatrix (transverseForms P c b)) ∘ r := by
      ext x i j
      by_cases hij : i=j
      · subst j
        by_cases hP : P (r x) (c i) <;> simp [transverseForms,hP]
      · simp [transverseForms,hij]
    rw [he',determinantMoment_real_eq_coeff,Complex.ofReal_inj] at he
    simp_rw [tableFactorialWeight_eq] at he
    rw [← mul_sum, mul_assoc] at he
    have hp : 0 < ∏ b, ((rowDegree r b).factorial : ℝ) := prod_pos fun _ _ ↦ by positivity
    exact mul_left_cancel₀ hp.ne' he
  · have hem : canonicalSupportedTables d (rowDegree c) P = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ hT ↦ h (exists_rows hT)
    rw [hem, sum_empty,mul_zero,linearPencil_coeff_zero _ h]

def transverseFactor (P : B → B → Prop) [DecidableRel P] (t : B → ℕ) : MvPolynomial B ℝ :=
  ∏ j, C ((t j).factorial : ℝ)⁻¹ * (neighborSum P j)^(t j)

theorem transverseFactor_coeff (P : B → B → Prop) [DecidableRel P] (t : B → ℕ) (d : B →₀ ℕ) :
    (transverseFactor P t).coeff d = ∑ T ∈ canonicalSupportedTables d t P, tableWeight T := by
  have he : (rowDegree (canonicalLabel t) : B → ℕ) = t := funext fun b ↦ by
    rw [rowDegree_apply,card_canonicalLabelFiber]
  have ht := transverse_coeff P (canonicalLabel t) d
  rw [det_transverse,Fintype.prod_sigma] at ht
  simp only [canonicalLabel,prod_const,card_univ,Fintype.card_fin] at ht
  change (∏ j, neighborSum P j ^ t j).coeff d =
    (∏ j, (((rowDegree (canonicalLabel t) : B → ℕ) j).factorial : ℝ)) * _ at ht
  rw [he] at ht
  rw [transverseFactor,prod_mul_distrib,← map_prod,prod_inv_distrib,coeff_C_mul,ht,
    inv_mul_cancel_left₀]
  exact (prod_pos fun _ _ ↦ by positivity : (0:ℝ) < ∏ j, ((t j).factorial:ℝ)).ne'

/-- Exact uncut coefficient formula (C.5). This includes arbitrary
row and column margins, without homogeneity assumptions on the insertion. -/
theorem functional_eq_coeff (P : B → B → Prop) [DecidableRel P] (a t : B → ℕ)
    (p : MvPolynomial B ℝ) :
    functional P a t (fun _ ↦ 1) p =
      (p * transverseFactor P t).coeff (Finsupp.equivFunOnFinite.symm a) := by
  rw [p.as_sum, map_sum, sum_mul, coeff_sum]
  refine sum_congr rfl fun d _ ↦ ?_
  rw [on_monomial, coeff_monomial_mul', mass, monomialTables]
  have he : d ≤ Finsupp.equivFunOnFinite.symm a ↔ ∀ i, d i ≤ a i := Iff.rfl
  simp only [he, transverseFactor_coeff, mul_one]
  split
  · rfl
  · rw [sum_empty, mul_zero]

end NHBandPoisson.RevisedRing
