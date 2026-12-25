module

public import NHBandPoisson.RevisedRingPairing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Degrees

/-! A monomial of a linear pencil adjugate misses at least one variable.
Setting a missing variable to zero preserves the coefficient, so a different
cut may be used for each coefficient of (C.10). -/

@[expose] public noncomputable section

open Matrix MvPolynomial Finset
open NHBandPoisson.ColumnPoly

namespace NHBandPoisson.RevisedRing

variable {I : Type*} [DecidableEq I] {n : ℕ}

def cutAt (i : I) : MvPolynomial I ℝ →ₐ[ℝ] MvPolynomial I ℝ :=
  aeval fun j ↦ if j=i then 0 else X j

@[simp] theorem cutAt_X (i j : I) :
    cutAt i (X j) = if j=i then 0 else X j := by simp [cutAt]

@[simp] theorem cutAt_C (i : I) (x : ℝ) : cutAt i (C x) = C x := by simp [cutAt]

theorem cutAt_coeff {i : I} (f : MvPolynomial I ℝ) {d : I →₀ ℕ} (hd : d i = 0) :
    (cutAt i f).coeff d = f.coeff d := by
  induction f using MvPolynomial.induction_on generalizing d with
  | C x => rw [cutAt_C]
  | add f g hf hg => simp [hf hd, hg hd]
  | mul_X f j ih =>
    rw [map_mul, cutAt_X, coeff_mul_X']
    by_cases he : j = i
    · subst j
      simp [Finsupp.mem_support_iff, hd]
    · rw [ite_eq_right he, coeff_mul_X', ih (by simp [hd])]

theorem le_of_cutAt [Fintype I] {f g : MvPolynomial I ℝ}
    (hf : f.totalDegree < Fintype.card I) (hg : g.totalDegree < Fintype.card I)
    (hc : ∀ i, Le (cutAt i f) (cutAt i g)) : Le f g := by
  intro d
  by_cases h : ∃ i, d i = 0
  · obtain ⟨i,hi⟩ := h
    simpa only [cutAt_coeff _ hi] using hc i d
  have hz (p : MvPolynomial I ℝ) (hp : p.totalDegree < Fintype.card I) : p.coeff d = 0 := by
    apply notMem_support_iff.mp
    intro hd
    obtain ⟨i,hi⟩ := exists_degree_lt p 1 (by simpa using hp) hd
    exact h ⟨i,by omega⟩
  rw [hz _ hf,hz _ hg]

omit [DecidableEq I] in
theorem linear_det_degree (K : EdgeMat I n) (hk : ∀ i j, (K i j).totalDegree ≤ 1) :
    K.det.totalDegree ≤ n := by
  rw [Matrix.det_apply]
  refine totalDegree_finsetSum_le fun σ _ ↦ ?_
  rw [Units.smul_def]
  apply (totalDegree_smul_le _ _).trans
  apply (totalDegree_finsetProd _ _).trans
  exact (sum_le_sum (fun i _ ↦ hk (σ i) i)).trans_eq (by simp)

omit [DecidableEq I] in
theorem constrainedDet_degree (K : EdgeMat I (n+1)) (hk : ∀ i j, (K i j).totalDegree ≤ 1) :
    (constrainedDet K).totalDegree ≤ n := by
  rw [constrainedDet_eq]
  refine totalDegree_finsetSum_le fun i _ ↦ totalDegree_finsetSum_le fun j _ ↦ ?_
  rw [adjugate_fin_succ_eq_det_submatrix]
  apply (totalDegree_mul _ _).trans
  apply (Nat.add_le_add (totalDegree_pow _ _) (linear_det_degree _ (fun _ _ ↦ hk _ _))).trans
  simp

theorem cutAt_constrainedDet (K : EdgeMat I n) (i : I) :
    cutAt i (constrainedDet K) = constrainedDet ((cutAt i).toRingHom.mapMatrix K) := by
  rw [constrainedDet_eq,constrainedDet_eq,← RingHom.map_adjugate]
  simp [map_sum]

omit [DecidableEq I] in
theorem constrainedDet_reindex (K : EdgeMat I n) (e : Equiv.Perm (Fin n)) :
    constrainedDet (K.submatrix e e) = constrainedDet K := by
  rw [constrainedDet_eq, constrainedDet_eq, Matrix.adjugate_submatrix_equiv_self]
  simp only [Matrix.submatrix_apply]
  exact (Equiv.sum_comp e (fun i ↦ ∑ j, K.adjugate i (e j))).trans
    (sum_congr rfl fun i _ ↦ Equiv.sum_comp e (K.adjugate i))

end NHBandPoisson.RevisedRing
