module

public import NHBandPoisson.PathDeterminantAssignments
public import NHBandPoisson.DeterminantLabelRepeats

/-! Factor a path-edge determinant moment into principal local minors,
without restrictions on which vertex supplies each row. -/

@[expose] public section

open scoped Matrix ComplexOrder

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}

noncomputable def pathAssignedMinor (H : Fin (n+1) → Matrix (Fin n) (Fin n) ℂ)
    (κ : OpenPathEdgeAssignment n) (b : Fin (n+1)) :
    Matrix {e : Fin n // κ.val e=b} {e : Fin n // κ.val e=b} ℂ :=
  (H b).submatrix Subtype.val Subtype.val

noncomputable def repeatedPathOrientationWeight (block : I → Fin (n+1))
    (H : Fin (n+1) → Matrix (Fin n) (Fin n) ℂ) (κ : OpenPathEdgeAssignment n) : ℝ := by
  classical
  exact if ∀ b, Fintype.card {i : I // block i=b}=Fintype.card {e : Fin n // κ.val e=b} then
    ∏ b, ((Fintype.card {e : Fin n // κ.val e=b}).factorial:ℝ)*(pathAssignedMinor H κ b).det.re else 0

theorem determinantMoment_repeatedPath_eq_sum (block : I → Fin (n+1)) (edge : I ≃ Fin n)
    (H : Fin (n+1) → Matrix (Fin n) (Fin n) ℂ) (hH : ∀ b, (H b).PosSemidef)
    (hS : ∀ b e f, (¬PathIncident b e ∨ ¬PathIncident b f) → H b e f=0) :
    (determinantMoment (fun i ↦ (H (block i)).submatrix edge edge)).re =
      ∑ κ, repeatedPathOrientationWeight block H κ := by
  let A (b : Fin (n+1)) := (H b).submatrix edge edge
  let M (i : I) := A (block i)
  have hP (b : Fin (n+1)) : (A b).PosSemidef := (hH b).submatrix _
  have hM (i j k : I) (h : ¬PathIncident (block i) (edge j) ∨ ¬PathIncident (block i) (edge k)) :
      M i j k=0 := hS (block i) (edge j) (edge k) h
  change (determinantMoment M).re=_
  rw [determinantMoment_sum_pathAssignments block edge M hM,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro κ _
  let col : I → Fin (n+1) := κ.val ∘ edge
  have hEq : pathAssignmentMoment block edge M κ = labelRestrictedRepeatedMoment block col A := by
    funext i
    ext j k
    change (if κ.val (edge j)=block i ∧ κ.val (edge k)=block i then M i j k else 0)=_
    simp [labelRestrictedRepeatedMoment,maskMoment,col,M]
  rw [hEq,determinantMoment_labelRestrictedRepeated block col A hP]
  let he (b : Fin (n+1)) : {i : I // col i=b} ≃ {e : Fin n // κ.val e=b} :=
    edge.subtypeEquiv (fun _ ↦ Iff.rfl)
  have hSize (b : Fin (n+1)) : Fintype.card {i : I // col i=b}=Fintype.card {e : Fin n // κ.val e=b} :=
    Fintype.card_congr (he b)
  have hMinor (b : Fin (n+1)) :
      labelColumnMinor col A b=(pathAssignedMinor H κ b).submatrix (he b) (he b) := by
    ext i j
    simp [labelColumnMinor,A,pathAssignedMinor,he]
  have hDet (b : Fin (n+1)) : (labelColumnMinor col A b).det=(pathAssignedMinor H κ b).det := by
    rw [hMinor,Matrix.det_submatrix_equiv_self]
  dsimp only [repeatedPathOrientationWeight]
  simp only [hSize,hDet]

theorem repeatedPathOrientationWeight_nonneg (block : I → Fin (n+1))
    (H : Fin (n+1) → Matrix (Fin n) (Fin n) ℂ) (hH : ∀ b, (H b).PosSemidef)
    (κ : OpenPathEdgeAssignment n) :
    0≤repeatedPathOrientationWeight block H κ := by
  unfold repeatedPathOrientationWeight
  split
  · exact Finset.prod_nonneg fun b _ ↦ mul_nonneg (by positivity)
      ((hH b).submatrix (Subtype.val : {e : Fin n // κ.val e=b} → Fin n)).det_nonneg.1
  · exact le_rfl

theorem repeatedPathOrientationWeight_le_of_localDetComparison
    (block : I → Fin (n+1)) (H J : Fin (n+1) → Matrix (Fin n) (Fin n) ℂ)
    (hH : ∀ b, (H b).PosSemidef) (hJ : ∀ b, (J b).PosSemidef)
    (κ : OpenPathEdgeAssignment n) (d : Fin (n+1) → ℝ) (hd : ∀ b, 0≤d b)
    (h : ∀ b, (pathAssignedMinor J κ b).det.re ≤ d b*(pathAssignedMinor H κ b).det.re) :
    repeatedPathOrientationWeight block J κ≤(∏ b,d b)*repeatedPathOrientationWeight block H κ := by
  unfold repeatedPathOrientationWeight
  split
  · rw [← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod₀
    · intro b _
      exact mul_nonneg (by positivity)
        ((hJ b).submatrix (Subtype.val : {e : Fin n // κ.val e=b} → Fin n)).det_nonneg.1
    · intro b _
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (h b) (by positivity)
  · simp

end NHBandPoisson
