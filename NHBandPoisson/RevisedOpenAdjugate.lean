module

public import NHBandPoisson.RevisedOpenMinor

/-! The coefficientwise comparison behind C.5 and C.6. We derive positivity
of all principal minors and their adjugates together from the supersolution
inequality by induction, using the first step of (C.9). -/

@[expose] public noncomputable section

open Matrix MvPolynomial

namespace NHBandPoisson.ColumnPoly

variable {I E F : Type*} [Fintype E] [Fintype F]

structure HasBarrier (M : Matrix E E (MvPolynomial I ℝ)) (d : E → ℝ) : Prop where
  pos : ∀ i, 0 < d i
  off : ∀ i j, i ≠ j → Nonneg (-M i j)
  row : ∀ i, Nonneg (∑ j, M i j * C (d j))

namespace HasBarrier

variable {M : Matrix E E (MvPolynomial I ℝ)} {d : E → ℝ} (h : HasBarrier M d)
include h

theorem rowsum_restrict {f : F → E} (hf : Function.Injective f) (i : F) :
    Le (∑ j, M (f i) j * C (d j)) (∑ k, M (f i) (f k) * C (d (f k))) := by
  classical
  intro m
  let g := fun j ↦ (M (f i) j * C (d j)).coeff m
  rw [coeff_sum, coeff_sum]
  change ∑ j, g j ≤ ∑ k, g (f k)
  rw [← Finset.sum_image hf.injOn]
  refine Finset.sum_le_sum_of_subset_of_nonpos (Finset.subset_univ _) ?_
  intro j _ hj
  have hij : f i ≠ j := fun he ↦ hj (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, he⟩)
  have hn := ((h.off _ _ hij).mul (Nonneg.const (h.pos j).le)) m
  simpa [g, neg_mul] using hn

theorem principal {f : F → E} (hf : Function.Injective f) :
    HasBarrier (M.submatrix f f) (d ∘ f) where
  pos i := h.pos (f i)
  off i j hij := h.off (f i) (f j) (hf.ne hij)
  row i := (h.row _).mono (h.rowsum_restrict hf i)

omit h in
private theorem fin_nonneg {n : ℕ}
    {B : Matrix (Fin n) (Fin n) (MvPolynomial I ℝ)} {b : Fin n → ℝ}
    (hb : HasBarrier B b) :
    Nonneg B.det ∧ ∀ i j, Nonneg (B.adjugate i j) := by
  induction n with
  | zero =>
    rw [Matrix.det_isEmpty]
    exact ⟨Nonneg.one, fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    have ha (i j : Fin (n+1)) : Nonneg (B.adjugate i j) := by
      obtain ⟨hd, ha⟩ := ih (hb.principal (f := i.succAbove) Fin.succAbove_right_injective)
      by_cases hji : j = i
      · subst j
        rw [adj_diag]
        exact hd
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
      rw [adj_step]
      exact Nonneg.sum fun l _ ↦ (hb.off i _ (Fin.ne_succAbove i l)).mul (ha l k)
    refine ⟨Nonneg.of_mul_const ?_ (hb.pos 0), ha⟩
    rw [← adj_rowsum B (fun i ↦ C (b i)) 0]
    exact Nonneg.sum fun j _ ↦ (ha _ _).mul (hb.row j)

variable [DecidableEq E]

theorem det_nonneg : Nonneg M.det := by
  let e := (Fintype.equivFin E).symm
  have hd := (fin_nonneg (h.principal e.injective)).1
  rwa [Matrix.det_submatrix_equiv_self] at hd

theorem adj_nonneg (i j : E) : Nonneg (M.adjugate i j) := by
  let e := (Fintype.equivFin E).symm
  have ha := (fin_nonneg (h.principal e.injective)).2 (e.symm i) (e.symm j)
  simpa only [Matrix.adjugate_submatrix_equiv_self, Matrix.submatrix_apply,
    Equiv.apply_symm_apply] using ha

/-- Lower bounds for the row sums yield upper bounds for the adjugate. -/
theorem adj_bound {w : E → MvPolynomial I ℝ}
    (hw : ∀ i, Le (w i) (∑ j, M i j * C (d j))) (i : E) :
    Le (∑ j, M.adjugate i j * w j) (M.det * C (d i)) := by
  rw [← adj_rowsum M (fun i ↦ C (d i)) i]
  exact Le.sum fun j _ ↦ (hw j).mul_left (h.adj_nonneg i j)

/-- Upper bounds for the row sums yield the reverse estimate of C.6 Step 3. -/
theorem adj_lower {w : E → MvPolynomial I ℝ}
    (hw : ∀ i, Le (∑ j, M i j * C (d j)) (w i)) (i : E) :
    Le (M.det * C (d i)) (∑ j, M.adjugate i j * w j) := by
  rw [← adj_rowsum M (fun i ↦ C (d i)) i]
  exact Le.sum fun j _ ↦ (hw j).mul_left (h.adj_nonneg i j)

omit [DecidableEq E] in
theorem principal_adj_bound [DecidableEq F] {f : F → E} (hf : Function.Injective f)
    {w : E → MvPolynomial I ℝ} (hw : ∀ i, Le (w i) (∑ j, M i j * C (d j))) (i : F) :
    Le (∑ j, (M.submatrix f f).adjugate i j * w (f j))
      ((M.submatrix f f).det * C (d (f i))) :=
  (h.principal hf).adj_bound (w := w ∘ f)
    (fun k ↦ (hw _).trans (h.rowsum_restrict hf k)) i

end HasBarrier

end NHBandPoisson.ColumnPoly
