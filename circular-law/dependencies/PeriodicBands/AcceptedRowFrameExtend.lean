module

public import PeriodicBands.AcceptedRowFrame

/-! # Appending one quantitatively independent row to the certificate -/

@[expose] public section
noncomputable section
open ContinuousLinearMap
open scoped ComplexInnerProductSpace
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

def AcceptedRowFrame.extend {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {τ : ℝ} (hτ : 0 < τ) {n r : ℕ} {rows : Fin n → E}
    {Q : E →L[ℂ] E} (f : AcceptedRowFrame τ rows Q r) (hQ : IsStarProjection Q)
    (x : E) (hx : τ ≤ ‖greedyProjectionResidual Q x‖) :
    AcceptedRowFrame τ (Fin.snoc rows x) (greedyProjectionUpdate Q x) (r + 1) := by
  have hNe : greedyProjectionResidual Q x ≠ 0 := by
    intro hZero
    rw [hZero, norm_zero] at hx
    linarith
  let v := greedyProjectionUnitResidual Q x
  have hv : ‖v‖ = 1 := greedyProjectionUnitResidual_norm Q x hNe
  refine {
    selection := Fin.snoc (fun i => (f.selection i).castSucc) (Fin.last n)
    selection_injective := ?_
    unit := Fin.snoc f.unit v
    orthonormal := orthonormal_snoc_of_orthogonal f.orthonormal v hv ?_
    fixes_unit := ?_
    fixes_row := ?_
    triangular := ?_
    diagonal := ?_ }
  · apply Fin.snoc_injective_of_injective ((Fin.castSucc_injective n).comp f.selection_injective)
    rintro ⟨i, hi⟩
    exact (Fin.castSucc_ne_last (f.selection i)) hi
  · intro i
    exact greedyProjectionUnitResidual_inner_fixed Q hQ x (f.unit i) (f.fixes_unit i)
  · intro i
    cases i using Fin.lastCases with
    | cast i =>
      simpa only [Fin.snoc_castSucc] using
        greedyProjectionUpdate_preserves_fixed Q hQ x (f.unit i) (f.fixes_unit i)
    | last =>
      simpa only [Fin.snoc_last] using greedyProjectionUpdate_fixes_unit Q hQ x hNe
  · intro i
    cases i using Fin.lastCases with
    | cast i =>
      simpa only [Fin.snoc_castSucc] using
        greedyProjectionUpdate_preserves_fixed Q hQ x (rows (f.selection i)) (f.fixes_row i)
    | last => simpa only [Fin.snoc_last] using greedyProjectionUpdate_fixes_row Q hQ x hNe
  · intro i j hij
    cases i using Fin.lastCases with
    | cast i =>
      cases j using Fin.lastCases with
      | cast j =>
        simpa only [Fin.snoc_castSucc] using f.triangular i j (Fin.castSucc_lt_castSucc_iff.mp hij)
      | last =>
        simpa only [Fin.snoc_castSucc, Fin.snoc_last] using
          greedyProjectionUnitResidual_inner_fixed Q hQ x (rows (f.selection i)) (f.fixes_row i)
    | last => exact (not_lt_of_ge (Fin.le_last j) hij).elim
  · intro i
    cases i using Fin.lastCases with
    | cast i => simpa only [Fin.snoc_castSucc] using f.diagonal i
    | last =>
      simp only [Fin.snoc_last]
      change τ ≤ ‖⟪greedyProjectionUnitResidual Q x, x⟫‖
      rw [greedyProjectionUnitResidual_diagonal Q hQ x hNe, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact hx

end PeriodicBands
