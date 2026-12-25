module

public import NHBandPoisson.RevisedRingForms

/-! Coefficientwise comparison and multiplicity support for the local
matrix pencils in Appendix B. A contributing coefficient selects
distinct directions in any row factorisation of the matrices. -/

@[expose] public noncomputable section

open Finset Matrix MvPolynomial
open scoped ComplexOrder MatrixOrder

namespace NHBandPoisson.RevisedRing

variable {I E D : Type*} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E] [Fintype D]

private theorem complex_psd {A : Matrix I I ℝ} (hA : A.PosSemidef) :
    (Complex.ofRealHom.mapMatrix A).PosSemidef := by
  obtain ⟨M,hM⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  change A = Mᴴ * M at hM
  have he : Complex.ofRealHom.mapMatrix (Mᴴ) = (Complex.ofRealHom.mapMatrix M)ᴴ := by
    ext i j
    simp
  rw [hM,map_mul,he]
  exact posSemidef_conjTranspose_mul_self _

theorem linearPencil_mono {A B : E → Matrix I I ℝ}
    (hA : ∀ b, (A b).PosSemidef) (hAB : ∀ b, (B b - A b).PosSemidef)
    (d : E →₀ ℕ) :
    (linearPencil A).det.coeff d ≤ (linearPencil B).det.coeff d := by
  by_cases h : ∃ r : I → E, rowDegree r = d
  · obtain ⟨r,rfl⟩ := h
    have hM := determinantMoment_mono (A:=(fun b ↦ Complex.ofRealHom.mapMatrix (A b)) ∘ r)
      (B:=(fun b ↦ Complex.ofRealHom.mapMatrix (B b)) ∘ r)
      (fun i ↦ complex_psd (hA (r i))) (fun i ↦ by
        simpa only [map_sub,Function.comp_apply] using complex_psd (hAB (r i)))
    have hprod : (∏ b, ((rowDegree r b).factorial : ℂ)) =
        Complex.ofReal (∏ b, ((rowDegree r b).factorial : ℝ)) := by simp
    rw [determinantMoment_eq_coeff,determinantMoment_eq_coeff,hprod,
      ← map_linearPencil,← map_linearPencil,← RingHom.map_det,← RingHom.map_det,
      coeff_map,coeff_map] at hM
    simp only [Complex.ofRealHom_eq_coe,← Complex.ofReal_mul,Complex.ofReal_re] at hM
    exact le_of_mul_le_mul_left hM (prod_pos fun _ _ ↦ by positivity)
  · rw [linearPencil_coeff_zero A h,linearPencil_coeff_zero B h]

theorem linearPencil_scale (B : E → Matrix I I ℝ) (c : E → ℝ) (d : E →₀ ℕ) :
    (linearPencil (fun b ↦ c b • B b)).det.coeff d =
      (∏ b, c b ^ d b) * (linearPencil B).det.coeff d := by
  rw [linearPencil_coeff,linearPencil_coeff,mul_sum]
  apply sum_congr rfl
  intro r hr
  have hd := (mem_filter.mp hr).2
  have he : (∏ i, c (r i)) = ∏ b, c b ^ d b := by
    rw [← Fintype.prod_fiberwise r (fun i ↦ c (r i)), ← hd]
    apply prod_congr rfl
    intro b _
    have h (i : {i // r i = b}) : c (r i.val) = c b := congrArg c i.property
    simp only [h,prod_const,card_univ,rowDegree_apply]
  rw [← he]
  exact Matrix.det_mul_column (fun i ↦ c (r i)) (selectedRows B r)

theorem linearPencil_compare {A B : E → Matrix I I ℝ} {c : E → ℝ}
    (hA : ∀ b, (A b).PosSemidef) (hAB : ∀ b, (c b • B b - A b).PosSemidef)
    (d : E →₀ ℕ) :
    (linearPencil A).det.coeff d ≤ (∏ b, c b ^ d b) * (linearPencil B).det.coeff d :=
  (linearPencil_mono hA hAB d).trans_eq (linearPencil_scale B c d)

omit [Fintype E] [DecidableEq E] in
private theorem selectedRows_factor (A : E → Matrix I I ℝ) (H : E → I → D → ℝ)
    (R : D → I → ℝ) (hA : ∀ b i j, A b i j = ∑ e, H b i e * R e j) (r : I → E) :
    (selectedRows A r).det =
      ∑ t : I → D, (∏ i, H (r i) i (t i)) * (Matrix.of fun i j ↦ R (t i) j).det := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  simp only [Matrix.transpose_apply,selectedRows,Matrix.of_apply,hA,Fintype.prod_sum,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [← Matrix.det_transpose, Matrix.det_apply',mul_sum]
  refine sum_congr rfl fun σ _ ↦ ?_
  simp only [Matrix.transpose_apply, Matrix.of_apply,prod_mul_distrib]
  ring

theorem linearPencil_assignment {A : E → Matrix I I ℝ} {H : E → I → D → ℝ}
    {R : D → I → ℝ} (hA : ∀ b i j, A b i j = ∑ e, H b i e * R e j)
    {d : E →₀ ℕ} (hd : (linearPencil A).det.coeff d ≠ 0) :
    ∃ (r : I → E) (t : I → D), rowDegree r = d ∧ Function.Injective t ∧
      ∀ i, H (r i) i (t i) ≠ 0 := by
  by_contra h
  apply hd
  rw [linearPencil_coeff]
  refine sum_eq_zero fun r hr ↦ ?_
  rw [selectedRows_factor A H R hA r]
  refine sum_eq_zero fun t _ ↦ ?_
  by_cases ht : Function.Injective t
  · have hf : ¬∀ i, H (r i) i (t i) ≠ 0 :=
      fun hf ↦ h ⟨r,t,(mem_filter.mp hr).2,ht,hf⟩
    push Not at hf
    obtain ⟨i,hi⟩ := hf
    rw [prod_eq_zero (mem_univ i) hi, zero_mul]
  · have hne : ∃ i j, t i = t j ∧ i ≠ j := by
      by_contra! hf
      exact ht (fun _ _ ↦ hf _ _)
    obtain ⟨i,j,he,hij⟩ := hne
    rw [Matrix.det_zero_of_row_eq hij (by funext a; simp [he]),mul_zero]

end NHBandPoisson.RevisedRing
