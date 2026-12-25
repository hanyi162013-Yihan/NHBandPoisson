module

public import NHBandPoisson.RevisedCoreCrudeProjection
public import NHBandPoisson.OpenGapDiagonalMoment

/-! Reconstruct an evaluator column with the ordinary open resolvent.
Only the two end blocks can carry a source. The rows of the source only
see the two adjacent boundary traces. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set

namespace NHBandPoisson

variable {W n : ℕ}

private theorem revisedCore_sum_end_le (e : Site W 2 ↪ Site W n) (f : Site W n → ℂ)
    (hf : ∀ i, i ∉ range e → f i = 0) {a : ℝ} (ha : ∀ i, ‖f (e i)‖ ≤ a) :
    ‖∑ i, f i‖ ≤ 2*(W:ℝ)*a := by
  rw [sum_eq_sum_embedding_of_zero_outside e f hf]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ ha i).trans_eq ?_)
  simp [Site,nsmul_eq_mul]

/-- The resolvent representation of a homogeneous column with bounded
boundary traces costs only two sums over pairs of blocks. -/
theorem revisedCore_homogeneous_crude (hn : 2 ≤ n) (A : BandMatrix W n)
    (hA : openPathSupportedMatrix A) (hd : A.det ≠ 0)
    (v : BandVector W n) (hv : ∀ i : Site W n, ¬ revisedCoreEnd i.1 → (A *ᵥ v) i = 0)
    (hTr : ∀ b i, ‖v (revisedCorePair W hn b i)‖ ≤ 1)
    {t s : ℝ} (hs : 0 ≤ s) (hX : ∀ i j, ‖A i j‖ ≤ 2*t)
    (x : Site W n) (hR : ∀ i : Site W n, revisedCoreEnd i.1 → ‖A⁻¹ x i‖ ≤ s) :
    ‖v x‖ ≤ 8*(W:ℝ)^2*t*s := by
  let E := revisedCoreEnds W hn
  let u := A *ᵥ v
  have hEnd (i : Site W 2) : ‖u (E i)‖ ≤ 2*(W:ℝ)*(2*t) := by
    apply revisedCore_sum_end_le (revisedCorePair W hn i.1) (fun j ↦ A (E i) j * v j)
    · intro j hj
      have h : ¬ OpenAdjacent (E i).1 j.1 := mt (revisedCorePair_range hn i.1 j).mpr hj
      rw [hA _ _ h,zero_mul]
    · intro j
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hTr i.1 j)).trans (hX _ _)
  have he : v = A⁻¹ *ᵥ u := by
    unfold u
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),Matrix.one_mulVec]
  rw [he,show 8*(W:ℝ)^2*t*s=2*W*(s*(2*W*(2*t))) by ring]
  apply revisedCore_sum_end_le E (fun i ↦ A⁻¹ x i * u i)
  · intro i hi
    have h : ¬ revisedCoreEnd i.1 := mt (revisedCoreEnds_range hn i).mpr hi
    rw [show u i=0 from hv i h,mul_zero]
  · intro i
    rw [norm_mul]
    exact mul_le_mul (hR _ (revisedCoreEndBlock_end hn i.1)) (hEnd i) (norm_nonneg _) hs

theorem revisedCoreEndMap_entry_crude (hn : 2 ≤ n) (k : Fin n) (w : ℂ) (hw : ‖w‖^2 ≤ 1)
    (b : Fin 2) (X : BandMatrix W n) (hSup : openPathSupportedMatrix X)
    (hX : (shiftedBandMatrix X w).det ≠ 0) (hD : (revisedCoreDirichlet w X).det ≠ 0)
    {t s : ℝ} (ht : 1 ≤ t) (hs : 0 ≤ s) (hBound : ∀ i j : Site W n, ‖X i j‖ ≤ t)
    (hR : ∀ i : Site W n, revisedCoreEnd i.1 → ∀ j : RevisedCoreIndex W k,
      ‖(shiftedBandMatrix X w)⁻¹ j.val i‖ ≤ s)
    (x : RevisedCoreIndex W k) (j : Site W 2) :
    ‖revisedCoreEndMap hn k w b X x j‖ ≤ 8*(W:ℝ)^2*t*s := by
  let V := revisedCoreTraces hn w X
  let C := (revisedCoreGram V)⁻¹ * (V b)ᴴ
  let v := revisedCoreFrame hn w X *ᵥ C.col j
  have hTr (a : Fin 2) (i : Site W 2) : ‖v (revisedCorePair W hn a i)‖ ≤ 1 :=
    revisedCore_boundary_entry V b a i j
  have hv (i : Site W n) (hi : ¬ revisedCoreEnd i.1) :
      (shiftedBandMatrix X w *ᵥ v) i = 0 := by
    have he (l : Site W 2) : i ≠ revisedCoreEnds W hn l :=
      fun h ↦ hi ((revisedCoreEnds_range hn i).mp ⟨l,h.symm⟩)
    have hd := revisedCoreDirichlet_apply w X v i
    rw [ite_eq_right hi] at hd
    rw [← hd]
    unfold v
    rw [Matrix.mulVec_mulVec]
    simp [Matrix.mulVec,dotProduct,revisedCoreFrame_row hn w X hD,he]
  have hA (i l : Site W n) : ‖shiftedBandMatrix X w i l‖ ≤ 2*t := by
    by_cases hil : i=l
    · subst l
      simp only [shiftedBandMatrix,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply_eq,
        smul_eq_mul,mul_one]
      have hw₁ : ‖w‖ ≤ 1 := by nlinarith only [hw,sq_nonneg (‖w‖-1)]
      exact (norm_sub_le _ _).trans (by linarith only [hBound i i,hw₁,ht])
    · simp only [shiftedBandMatrix,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply_ne hil,
        smul_zero,sub_zero]
      linarith only [hBound i l,ht]
  rw [revisedCoreEndMap,revisedCoreEvaluator,Matrix.mul_assoc]
  exact revisedCore_homogeneous_crude hn _ (openPathSupportedMatrix_shift X hSup w)
    hX v hv hTr hs hA x.val (fun i hi ↦ hR i hi x)

end NHBandPoisson
