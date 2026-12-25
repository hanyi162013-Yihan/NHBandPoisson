module

public import NHBandPoisson.PathAssignment
public import NHBandPoisson.DeterminantMoment

/-! A squared path-amplitude determinant splits by edge assignments.
The two permutations must induce the same assignment because the path
has no cycle. -/

@[expose] public section

open scoped BigOperators Matrix ComplexConjugate

namespace NHBandPoisson

abbrev PathIncident {n : ℕ} (b : Fin (n+1)) (e : Fin n) : Prop :=
  b=e.castSucc ∨ b=e.succ

abbrev OpenPathEdgeAssignment (n : ℕ) := {k : Fin n → Fin (n+1) // ∀ e, PathIncident (k e) e}

variable {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}

private def assignmentOfPathBijection (block : I → Fin (n+1)) (f : I ≃ Fin n) : Fin n → Fin (n+1) :=
  block ∘ f.symm

omit [DecidableEq I] in
private theorem pathAssignmentOfBijection_eq (block : I → Fin (n+1)) (f g : I ≃ Fin n)
    (hf : ∀ i, PathIncident (block i) (f i)) (hg : ∀ i, PathIncident (block i) (g i)) :
    assignmentOfPathBijection block f = assignmentOfPathBijection block g := by
  apply pathAssignment_eq_of_vertexMultiplicity
  · intro e
    simpa [assignmentOfPathBijection] using hf (f.symm e)
  · intro e
    simpa [assignmentOfPathBijection] using hg (g.symm e)
  · intro b
    have hf' := Equiv.sum_comp f.symm (fun i ↦ if block i=b then (1 : ℕ) else 0)
    have hg' := Equiv.sum_comp g.symm (fun i ↦ if block i=b then (1 : ℕ) else 0)
    exact hf'.trans hg'.symm

def pathAssignmentMoment (block : I → Fin (n+1)) (edge : I ≃ Fin n)
    (M : I → Matrix I I ℂ) (a : OpenPathEdgeAssignment n) (i : I) : Matrix I I ℂ :=
  Matrix.of fun j k ↦ if a.val (edge j)=block i ∧ a.val (edge k)=block i then M i j k else 0

/-- Every nonzero pair of permutations uses one common edge assignment. -/
theorem determinantMoment_sum_pathAssignments (block : I → Fin (n+1)) (edge : I ≃ Fin n)
    (M : I → Matrix I I ℂ)
    (hM : ∀ i j k, (¬PathIncident (block i) (edge j) ∨ ¬PathIncident (block i) (edge k)) → M i j k=0) :
    determinantMoment M = ∑ a : OpenPathEdgeAssignment n,
      determinantMoment (pathAssignmentMoment block edge M a) := by
  let H (a : OpenPathEdgeAssignment n) (σ τ : Equiv.Perm I) : Prop :=
    ∀ i : I, a.val (edge (σ i))=block i ∧ a.val (edge (τ i))=block i
  let P (σ τ : Equiv.Perm I) : ℂ := ∏ i, M i (σ i) (τ i)
  let V (σ : Equiv.Perm I) : Prop := ∀ i, PathIncident (block i) (edge (σ i))
  have hProd (a : OpenPathEdgeAssignment n) (σ τ : Equiv.Perm I) :
      ∏ i, pathAssignmentMoment block edge M a i (σ i) (τ i) =
        if H a σ τ then P σ τ else 0 := by
    by_cases h : H a σ τ
    · rw [ite_eq_left h]
      exact Finset.prod_congr rfl fun i _ ↦ by simp [pathAssignmentMoment,h i]
    · rw [ite_eq_right h]
      change ¬∀ i : I, a.val (edge (σ i))=block i ∧ a.val (edge (τ i))=block i at h
      simp only [not_forall] at h
      obtain ⟨i,hi⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ i)
        (by simp only [pathAssignmentMoment,Matrix.of_apply,ite_eq_right hi])
  have hValid (a : OpenPathEdgeAssignment n) (σ τ : Equiv.Perm I) (h : H a σ τ) : V σ ∧ V τ :=
    ⟨fun i ↦ (h i).1 ▸ a.property (edge (σ i)),fun i ↦ (h i).2 ▸ a.property (edge (τ i))⟩
  have hP (σ τ : Equiv.Perm I) : (∑ a : OpenPathEdgeAssignment n, if H a σ τ then P σ τ else 0) = P σ τ := by
    by_cases hs : V σ
    · by_cases ht : V τ
      · let f := σ.trans edge
        let g := τ.trans edge
        let a : OpenPathEdgeAssignment n := ⟨assignmentOfPathBijection block f,fun e ↦ by
          have he := hs (f.symm e)
          change PathIncident (block (f.symm e)) (f (f.symm e)) at he
          simpa only [assignmentOfPathBijection,Function.comp_apply,Equiv.apply_symm_apply] using he⟩
        have hfg : assignmentOfPathBijection block f = assignmentOfPathBijection block g :=
          pathAssignmentOfBijection_eq block f g hs ht
        have ha : H a σ τ := by
          intro i
          change a.val (f i)=block i ∧ a.val (g i)=block i
          change assignmentOfPathBijection block f (f i)=block i ∧
            assignmentOfPathBijection block f (g i)=block i
          constructor
          · simp [assignmentOfPathBijection]
          · rw [hfg]
            simp [assignmentOfPathBijection]
        rw [Finset.sum_eq_single a,ite_eq_left ha]
        · intro b _ hb
          apply ite_eq_right
          intro h
          apply hb
          apply Subtype.ext
          funext e
          simpa [f, a, assignmentOfPathBijection] using (h (f.symm e)).1
        · simp
      · have hh (a : OpenPathEdgeAssignment n) : ¬H a σ τ := fun h ↦ ht (hValid a σ τ h).2
        simp only [hh,ite_false,Finset.sum_const_zero]
        change ¬∀ i : I, PathIncident (block i) (edge (τ i)) at ht
        simp only [not_forall] at ht
        obtain ⟨i,hi⟩ := ht
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (hM i (σ i) (τ i) (Or.inr hi))).symm
    · have hh (a : OpenPathEdgeAssignment n) : ¬H a σ τ := fun h ↦ hs (hValid a σ τ h).1
      simp only [hh,ite_false,Finset.sum_const_zero]
      change ¬∀ i : I, PathIncident (block i) (edge (σ i)) at hs
      simp only [not_forall] at hs
      obtain ⟨i,hi⟩ := hs
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (hM i (σ i) (τ i) (Or.inl hi))).symm
  let ε (σ : Equiv.Perm I) : ℂ := (Equiv.Perm.sign σ : ℤ)
  unfold determinantMoment
  change (∑ σ, ∑ τ, ε σ * conj (ε τ) * P σ τ) =
    ∑ a : OpenPathEdgeAssignment n, ∑ σ, ∑ τ, ε σ * conj (ε τ) *
      ∏ i, pathAssignmentMoment block edge M a i (σ i) (τ i)
  simp_rw [hProd]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (OpenPathEdgeAssignment n)))
    (t := (Finset.univ : Finset (Equiv.Perm I)))]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.sum_comm (s := (Finset.univ : Finset (OpenPathEdgeAssignment n)))
    (t := (Finset.univ : Finset (Equiv.Perm I)))]
  apply Finset.sum_congr rfl
  intro τ _
  rw [← Finset.mul_sum,hP]

end NHBandPoisson
