module

public import NHBandPoisson.RevisedCoreEndSampling
public import NHBandPoisson.RevisedCoreInterior

/-! Dirichlet coordinates for the homogeneous equations. Replacing the
two end blocks by identity rows gives a measurable basis as a function
of the interior equations alone. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

variable {W n : ℕ}

def revisedCoreDirichlet (w : ℂ) (X : BandMatrix W n) : BandMatrix W n :=
  Matrix.of fun i j ↦ if revisedCoreEnd i.1 then (1 : BandMatrix W n) i j
    else shiftedBandMatrix X w i j

theorem continuous_revisedCoreDirichlet (W n : ℕ) (w : ℂ) :
    Continuous (revisedCoreDirichlet (W:=W) (n:=n) w) := by
  apply continuous_matrix
  intro i j
  by_cases h : revisedCoreEnd i.1
  · simp only [revisedCoreDirichlet,Matrix.of_apply,ite_eq_left h]
    exact continuous_const
  · simp only [revisedCoreDirichlet,Matrix.of_apply,ite_eq_right h,shiftedBandMatrix]
    exact (continuous_id.sub continuous_const).matrix_elem _ _

theorem revisedCoreDirichlet_uses (W n : ℕ) (w : ℂ) :
    RevisedCoreUsesRows {i | ¬ revisedCoreEnd i}
      (revisedCoreDirichlet (W:=W) (n:=n) w) := by
  intro X Y h
  ext i j
  by_cases hi : revisedCoreEnd i.1
  · simp [revisedCoreDirichlet,hi]
  · simp [revisedCoreDirichlet,hi,shiftedBandMatrix,h i hi j]

theorem revisedCoreDirichlet_apply (w : ℂ) (X : BandMatrix W n) (v : BandVector W n)
    (i : Site W n) :
    (revisedCoreDirichlet w X *ᵥ v) i =
      if revisedCoreEnd i.1 then v i else (shiftedBandMatrix X w *ᵥ v) i := by
  by_cases hi : revisedCoreEnd i.1
  · rw [ite_eq_left hi]
    have hr : revisedCoreDirichlet w X i = (1 : BandMatrix W n) i := by
      funext j
      simp [revisedCoreDirichlet,hi]
    change revisedCoreDirichlet w X i ⬝ᵥ v = v i
    rw [hr]
    exact congrFun (Matrix.one_mulVec v) i
  · rw [ite_eq_right hi]
    simp [Matrix.mulVec,revisedCoreDirichlet,hi]

theorem ae_revisedCoreDirichlet_det (hW : 0 < W) (w : ℂ) :
    ∀ᵐ X ∂openMatrixLaw W n, (revisedCoreDirichlet w X).det ≠ 0 := by
  let e := Function.Embedding.subtype (fun i : Site W n ↦ ¬ revisedCoreEnd i.1)
  filter_upwards [ae_revisedCore_diagonal_det hW (revisedCoreShift W n w) e] with X hX
  rw [← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  let v := x - y
  have h (i : Site W n) : (revisedCoreDirichlet w X *ᵥ v) i = 0 := by
    simp [v,Matrix.mulVec_sub,hxy]
  have he (i : Site W n) (hi : revisedCoreEnd i.1) : v i = 0 := by
    simpa [revisedCoreDirichlet_apply,hi] using h i
  have hz : v ∘ e = 0 := by
    apply Matrix.mulVec_injective_of_det_ne_zero hX
    rw [Matrix.mulVec_zero]
    funext i
    let A := revisedCoreCompletion w X
    have hin (j : Site W n) : A (e i) j = shiftedBandMatrix X w (e i) j :=
      revisedCoreCompletion_interior w X (e i) i.property j
    change (∑ j, A (e i) (e j) * v (e j)) = 0
    rw [← sum_eq_sum_embedding_of_zero_outside e (fun j ↦ A (e i) j * v j)]
    · simp_rw [hin]
      have hv := h (e i)
      rw [revisedCoreDirichlet_apply,ite_eq_right (show ¬ revisedCoreEnd (e i).1 from i.property)] at hv
      exact hv
    · intro j hj
      have hend : revisedCoreEnd j.1 := by
        by_contra h'
        exact hj ⟨⟨j,h'⟩,rfl⟩
      rw [he j hend,mul_zero]
  apply sub_eq_zero.mp
  funext i
  by_cases hi : revisedCoreEnd i.1
  · exact he i hi
  · exact congrFun hz ⟨i,hi⟩

def revisedCoreFrame (hn : 2 ≤ n) (w : ℂ) (X : BandMatrix W n) :
    Matrix (Site W n) (Site W 2) ℂ :=
  (revisedCoreDirichlet w X)⁻¹.submatrix id (revisedCoreEnds W hn)

theorem measurable_revisedCoreFrame (W : ℕ) (hn : 2 ≤ n) (w : ℂ) :
    Measurable (revisedCoreFrame (W:=W) hn w) := by
  have hm : Measurable (fun X : BandMatrix W n ↦ (revisedCoreDirichlet w X)⁻¹) :=
    measurable_complexMatrixInverse.comp (continuous_revisedCoreDirichlet W n w).measurable
  exact measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
    hm.eval_matrix (i:=i) (j:=revisedCoreEnds W hn j)

theorem revisedCoreFrame_row (hn : 2 ≤ n) (w : ℂ) (X : BandMatrix W n)
    (hX : (revisedCoreDirichlet w X).det ≠ 0) (i : Site W n) (j : Site W 2) :
    (revisedCoreDirichlet w X * revisedCoreFrame hn w X) i j =
      if i = revisedCoreEnds W hn j then 1 else 0 := by
  let D := revisedCoreDirichlet w X
  change (D * D⁻¹) i (revisedCoreEnds W hn j) = _
  rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hX),Matrix.one_apply]

theorem revisedCoreFrame_solution (hn : 2 ≤ n) (w : ℂ) (X : BandMatrix W n)
    (hX : (revisedCoreDirichlet w X).det ≠ 0) (v : BandVector W n)
    (hv : ∀ i : Site W n, ¬ revisedCoreEnd i.1 → (shiftedBandMatrix X w *ᵥ v) i = 0) :
    v = revisedCoreFrame hn w X *ᵥ (v ∘ revisedCoreEnds W hn) := by
  apply Matrix.mulVec_injective_of_det_ne_zero hX
  rw [Matrix.mulVec_mulVec]
  funext i
  rw [revisedCoreDirichlet_apply]
  by_cases h : revisedCoreEnd i.1
  · rw [ite_eq_left h]
    obtain ⟨k,rfl⟩ := (revisedCoreEnds_range hn i).mpr h
    simp [Matrix.mulVec,dotProduct,revisedCoreFrame_row hn w X hX,
      (revisedCoreEnds W hn).injective.eq_iff]
  · rw [ite_eq_right h,hv i h]
    have he (j : Site W 2) : i ≠ revisedCoreEnds W hn j :=
      fun hj ↦ h ((revisedCoreEnds_range hn i).mp ⟨j,hj.symm⟩)
    simp [Matrix.mulVec,dotProduct,revisedCoreFrame_row hn w X hX,he]

end NHBandPoisson
