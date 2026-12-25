module

public import NHBandPoisson.AlignedAmplitudeForm
public import NHBandPoisson.WeightedDifferenceMoment
public import NHBandPoisson.CycleAmplitudeComparison

/-! The spectral minor is the pullback of the oriented bond covariance. -/

@[expose] public section

open scoped BigOperators Matrix ComplexConjugate

namespace NHBandPoisson

/-- The evaluation functional of a pinned site, expressed in the free coordinates. -/
def pinnedSiteBasis {n : ℕ} (j : Fin (n + 1)) (i : Fin n) : ℂ := if j = i.succ then 1 else 0

private theorem weightedVectorMean_pinnedSiteBasis {n : ℕ} (p : Fin (n + 1) → ℝ) :
    weightedVectorMean p pinnedSiteBasis = fun i ↦ (p i.succ : ℂ) := by
  funext i
  simp only [weightedVectorMean, amplitudeMean, pinnedSiteBasis, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem weightedDifferenceMoment_pinnedSiteBasis {n : ℕ} (p : Fin (n + 1) → ℝ) :
    weightedDifferenceMoment p pinnedSiteBasis (-1) =
      Matrix.diagonal (fun i : Fin n ↦ (p i.succ : ℂ)) -
        Matrix.vecMulVec (fun i : Fin n ↦ (p i.succ : ℂ)) (fun i : Fin n ↦ (p i.succ : ℂ)) := by
  ext i k
  simp only [weightedDifferenceMoment, weightedVectorMean_pinnedSiteBasis, Matrix.add_apply,
    Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, Complex.star_def,
    Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_one, Complex.conj_ofReal, neg_one_mul,
    ← sub_eq_add_neg, Matrix.sub_apply, Matrix.diagonal_apply]
  congr 1
  have h (j : Fin (n + 1)) :
      (p j : ℂ) * (pinnedSiteBasis j i * conj (pinnedSiteBasis j k)) =
        if j = i.succ ∧ i = k then (p j : ℂ) else 0 := by
    by_cases hij : j = i.succ
    · subst j
      simp [pinnedSiteBasis, Fin.succ_inj]
    · simp [pinnedSiteBasis, hij]
  simp_rw [h]
  by_cases hk : i = k <;> simp [hk]

/-- The normalized site minor uses differences from the row's own block. -/
theorem amplitudeSiteMoment_minor_eq_differences {n : ℕ} (k : Fin (n + 1)) (p : Fin (n + 1) → ℝ)
    (hp : ∑ j, p j = 1) (β : ℝ) (z : ℂ) :
    (amplitudeSiteMoment 0 k p β z).submatrix Fin.succ Fin.succ =
      weightedDifferenceMoment p (fun j ↦ pinnedSiteBasis j - pinnedSiteBasis k) (β * ‖z‖ ^ 2 - 1) := by
  rw [weightedDifferenceMoment_eq_centered_add, weightedDifferenceMoment_sub_const p _ _ hp,
    weightedDifferenceMoment_pinnedSiteBasis, weightedVectorMean_sub_const p _ _ hp,
    weightedVectorMean_pinnedSiteBasis]
  ext i j
  simp only [Matrix.submatrix_apply, amplitudeSiteMoment, pinnedAmplitudeShare, Fin.succ_ne_zero,
    amplitudeSiteMean, ite_false, Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_apply,
    Matrix.vecMulVec_apply, Matrix.smul_apply, Complex.real_smul, Pi.star_apply, Pi.sub_apply,
    Complex.star_def, Complex.ofReal_mul, Complex.ofReal_pow, Complex.conj_ofReal, map_mul, map_sub,
    Fin.succ_inj, ← Complex.mul_conj', pinnedSiteBasis]
  have he (i : Fin n) : (if i.succ = k then (1 : ℂ) else 0) = if k = i.succ then 1 else 0 := by
    exact if_congr (eq_comm (a := i.succ) (b := k)) rfl rfl
  simp only [he]
  ring

/-- The vertex difference supported on its adjacent bonds, with outward signs. -/
def ringOutwardEdgeBasis {n : ℕ} (k j e : Fin (n + 1)) : ℂ :=
  if j = (finRotate (n + 1)).symm k then
    (if e = (finRotate (n + 1)).symm k then -1 else 0)
  else if j = finRotate (n + 1) k then (if e = k then 1 else 0) else 0

/-- Normalized amplitude moments after omitting the spectral coordinate, in
the full list of oriented bonds. -/
noncomputable def amplitudeBondMoment {n : ℕ} (k : Fin (n + 1)) (p : Fin (n + 1) → ℝ)
    (β : ℝ) (z : ℂ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  weightedDifferenceMoment p (ringOutwardEdgeBasis k) (β * ‖z‖ ^ 2 - 1)

private theorem bond_basis_pull {n : ℕ} (hn : 3 ≤ n + 1) (k j : Fin (n + 1))
    (hj : j = (finRotate (n + 1)).symm k ∨ j = k ∨ j = finRotate (n + 1) k) :
    (cycleIncidenceMatrix ℂ n)ᵀ *ᵥ ringOutwardEdgeBasis k j = pinnedSiteBasis j - pinnedSiteBasis k := by
  let ρ := finRotate (n + 1)
  have hprev : ρ.symm k ≠ k := by
    intro h
    exact finRotate_ne_self hn k (by simpa [ρ] using (congrArg ρ h).symm)
  have hnext := finRotate_ne_self hn k
  have hpn := finRotate_prev_ne_next hn k
  rcases hj with h | h | h
  · subst j
    funext i
    simp only [ringOutwardEdgeBasis, ite_true, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      cycleIncidenceMatrix, Matrix.of_apply, Pi.sub_apply, pinnedSiteBasis,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Equiv.apply_symm_apply]
    ring
  · subst j
    have he : ringOutwardEdgeBasis k k = 0 := by
      funext e
      simp only [ringOutwardEdgeBasis, show k ≠ (finRotate (n + 1)).symm k from Ne.symm hprev,
        Ne.symm hnext, ite_false, Pi.zero_apply]
    rw [he, Matrix.mulVec_zero, sub_self]
  · subst j
    funext i
    simp only [ringOutwardEdgeBasis, Ne.symm hpn, ite_false, ite_true, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, cycleIncidenceMatrix, Matrix.of_apply, Pi.sub_apply, pinnedSiteBasis,
      mul_ite, mul_zero, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Pull back the bond moment by the cycle incidence matrix to recover the
spectral minor of the normalized site moment. -/
theorem amplitudeSiteMoment_minor_eq_bond {n : ℕ} (hn : 3 ≤ n + 1)
    (k : Fin (n + 1)) (p : Fin (n + 1) → ℝ) (hs : ∑ j, p j = 1)
    (hp : ∀ j, p j ≠ 0 → j = (finRotate (n + 1)).symm k ∨ j = k ∨ j = finRotate (n + 1) k)
    (β : ℝ) (z : ℂ) :
    (amplitudeSiteMoment 0 k p β z).submatrix Fin.succ Fin.succ =
      (cycleIncidenceMatrix ℂ n)ᵀ * amplitudeBondMoment k p β z * ((cycleIncidenceMatrix ℂ n)ᵀ)ᴴ := by
  rw [amplitudeSiteMoment_minor_eq_differences k p hs,
    amplitudeBondMoment, mul_weightedDifferenceMoment_mul_conjTranspose]
  exact weightedDifferenceMoment_congr_support _ _ _ _ fun j h ↦ (bond_basis_pull hn k j (hp j h)).symm

/-- The weights on the left and right incident bonds of a block. -/
noncomputable def outwardBondShare {n : ℕ} (k : Fin (n + 1)) (p : Fin (n + 1) → ℝ)
    (e : Fin (n + 1)) : ℝ :=
  if e = (finRotate (n + 1)).symm k then p ((finRotate (n + 1)).symm k)
  else if e = k then p (finRotate (n + 1) k) else 0

/-- The diagonal sign converting the two incident bonds to outward differences. -/
def outwardBondSign {n : ℕ} (k : Fin (n + 1)) (e : Fin (n + 1)) : ℂ :=
  if e = (finRotate (n + 1)).symm k then -1 else 1

private theorem sum_mul_ringOutwardEdgeBasis {n : ℕ} (k : Fin (n + 1))
    (p : Fin (n + 1) → ℝ) (hn : 3 ≤ n + 1) (i : Fin (n + 1)) :
    weightedVectorMean p (ringOutwardEdgeBasis k) i =
      outwardBondSign k i * (outwardBondShare k p i : ℂ) := by
  let l := (finRotate (n + 1)).symm k
  let r := finRotate (n + 1) k
  have hlr : l ≠ r := finRotate_prev_ne_next hn k
  have h (j : Fin (n + 1)) :
      (p j : ℂ) * ringOutwardEdgeBasis k j i =
        (if j = l then (p j : ℂ) * (if i = l then -1 else 0) else 0) +
          (if j = r then (p j : ℂ) * (if i = k then 1 else 0) else 0) := by
    change (p j : ℂ) * (if j = l then (if i = l then -1 else 0)
      else if j = r then (if i = k then 1 else 0) else 0) = _
    by_cases hj : j = l
    · subst j
      simp only [ite_true, hlr, ite_false, add_zero]
    · by_cases hr : j = r
      · subst j
        simp only [Ne.symm hlr, ite_false, ite_true, zero_add]
      · simp only [hj, hr, ite_false, mul_zero, zero_add]
  simp only [weightedVectorMean, amplitudeMean, h, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  change _ = (if i = l then (-1 : ℂ) else 1) * ((if i = l then p l else if i = k then p r else 0 : ℝ) : ℂ)
  have hlk : l ≠ k := by
    intro h'
    exact finRotate_ne_self hn k (by simpa only [l, Equiv.apply_symm_apply] using
      (congrArg (finRotate (n + 1)) h').symm)
  by_cases hi : i = l
  · subst i
    simp only [ite_true, hlk, ite_false, mul_zero, add_zero]
    ring
  · by_cases hik : i = k
    · subst i
      simp only [Ne.symm hlk, ite_false, ite_true, mul_zero, zero_add, mul_one, one_mul]
    · simp only [hi, hik, ite_false, mul_zero, add_zero, Complex.ofReal_zero]

private theorem weightedGram_ringOutwardEdgeBasis {n : ℕ} (k : Fin (n + 1))
    (p : Fin (n + 1) → ℝ) (hn : 3 ≤ n + 1) :
    (∑ j, p j • Matrix.vecMulVec (ringOutwardEdgeBasis k j) (star (ringOutwardEdgeBasis k j))) =
      Matrix.diagonal (fun i ↦ (outwardBondShare k p i : ℂ)) := by
  let l := (finRotate (n + 1)).symm k
  let r := finRotate (n + 1) k
  have hlr : l ≠ r := finRotate_prev_ne_next hn k
  have hlk : l ≠ k := by
    intro h'
    exact finRotate_ne_self hn k (by simpa only [l, Equiv.apply_symm_apply] using
      (congrArg (finRotate (n + 1)) h').symm)
  ext i t
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    Complex.star_def, Complex.real_smul, Matrix.diagonal_apply]
  have h (j : Fin (n + 1)) :
      (p j : ℂ) * (ringOutwardEdgeBasis k j i * conj (ringOutwardEdgeBasis k j t)) =
        (if j = l ∧ i = l ∧ t = l then (p j : ℂ) else 0) +
          (if j = r ∧ i = k ∧ t = k then (p j : ℂ) else 0) := by
    change (p j : ℂ) * ((if j = l then (if i = l then -1 else 0)
      else if j = r then (if i = k then 1 else 0) else 0) *
      conj (if j = l then (if t = l then -1 else 0)
      else if j = r then (if t = k then 1 else 0) else 0)) = _
    by_cases hj : j = l
    · subst j
      simp only [ite_true, hlr, false_and, ite_false, add_zero, true_and]
      by_cases hi : i = l <;> by_cases ht : t = l <;>
        simp only [hi, ht, ite_true, ite_false, map_neg, map_one, map_zero, neg_mul_neg,
          mul_one, mul_zero, zero_mul, true_and, and_false, false_and]
    · by_cases hr : j = r
      · subst j
        simp only [Ne.symm hlr, ite_false, ite_true, false_and, zero_add, true_and]
        by_cases hi : i = k <;> by_cases ht : t = k <;>
          simp only [hi, ht, ite_true, ite_false, map_one, map_zero,
            mul_one, mul_zero, true_and, and_false, false_and]
      · simp only [hj, hr, ite_false, map_zero, mul_zero, false_and, add_zero]
  simp_rw [h, Finset.sum_add_distrib]
  by_cases hi : i = t
  · subst t
    change _ = if i = i then
      ((if i = l then p l else if i = k then p r else 0 : ℝ) : ℂ) else 0
    by_cases hil : i = l
    · subst i
      simp only [hlk, and_false, and_true, ite_false, ite_true, Finset.sum_ite_eq', Finset.mem_univ,
        Finset.sum_const_zero, add_zero]
    · by_cases hik : i = k
      · subst i
        simp only [Ne.symm hlk, and_false, and_true, ite_false, ite_true, Finset.sum_ite_eq', Finset.mem_univ,
          Finset.sum_const_zero, zero_add]
      · simp only [hil, hik, and_false, ite_false, ite_true, Finset.sum_const_zero, add_zero, Complex.ofReal_zero]
  · have hleft : ¬ (i = l ∧ t = l) := fun h ↦ hi (h.1.trans h.2.symm)
    have hright : ¬ (i = k ∧ t = k) := fun h ↦ hi (h.1.trans h.2.symm)
    simp only [hi, hleft, hright, and_false, ite_false, Finset.sum_const_zero, add_zero]

/-- In oriented coordinates the two-bond moment is a diagonal plus a
rank-one term, with no entries outside the two incident bonds. -/
theorem amplitudeBondMoment_eq_diagonal_add_rankOne {n : ℕ} (k : Fin (n + 1))
    (p : Fin (n + 1) → ℝ) (β : ℝ) (z : ℂ) (hn : 3 ≤ n + 1) :
    let v (j : Fin (n + 1)) := outwardBondSign k j * (outwardBondShare k p j : ℂ)
    amplitudeBondMoment k p β z =
      Matrix.diagonal (fun j ↦ (outwardBondShare k p j : ℂ)) +
        (β * ‖z‖ ^ 2 - 1) • Matrix.vecMulVec v (star v) := by
  have hm : weightedVectorMean p (ringOutwardEdgeBasis k) =
      fun i ↦ outwardBondSign k i * (outwardBondShare k p i : ℂ) :=
    funext (sum_mul_ringOutwardEdgeBasis k p hn)
  simp only [amplitudeBondMoment, weightedDifferenceMoment, weightedGram_ringOutwardEdgeBasis k p hn, hm]

end NHBandPoisson
