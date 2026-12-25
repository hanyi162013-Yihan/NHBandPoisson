module

public import NHBandPoisson.DeterminantSpread

/-! Column scaling, transverse diagonal extraction, and identical row moments. -/

@[expose] public section

open scoped BigOperators ComplexConjugate Matrix

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Scale the underlying columns before taking row moments. -/
def scaleMomentColumns (d : I → ℂ) (M : I → Matrix I I ℂ) (i : I) : Matrix I I ℂ :=
  Matrix.of fun j k ↦ d j * conj (d k) * M i j k

/-- A scalar multiple in each row contributes the product of the scalars. -/
theorem determinantMoment_scaleRows (d : I → ℂ) (M : I → Matrix I I ℂ) :
    determinantMoment (fun i ↦ d i • M i) = (∏ i, d i) * determinantMoment M := by
  unfold determinantMoment
  simp only [Finset.mul_sum, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  apply Finset.sum_congr rfl
  intro τ _
  ring

/-- Column scaling extracts exactly the squared modulus of the product of
the column factors. -/
theorem determinantMoment_scaleColumns (d : I → ℂ) (M : I → Matrix I I ℂ) :
    determinantMoment (scaleMomentColumns d M) =
      ((‖∏ j, d j‖ ^ 2 : ℝ) : ℂ) * determinantMoment M := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj']
  unfold determinantMoment
  simp only [Finset.mul_sum, scaleMomentColumns, Matrix.of_apply, Finset.prod_mul_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  apply Finset.sum_congr rfl
  intro τ _
  rw [Equiv.prod_comp σ d, Equiv.prod_comp τ (fun i ↦ conj (d i)), map_prod]
  ring

private theorem permSign_conj_mul_self (σ : Equiv.Perm I) :
    conj (((Equiv.Perm.sign σ : ℤ) : ℂ)) * (((Equiv.Perm.sign σ : ℤ) : ℂ)) = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

/-- Identical row moments give the ordinary determinant times the factorial
of the number of rows. -/
theorem determinantMoment_const (H : Matrix I I ℂ) :
    determinantMoment (fun _ ↦ H) = ((Fintype.card I).factorial : ℂ) * H.det := by
  unfold determinantMoment
  calc
    _ = ∑ _σ : Equiv.Perm I, H.det := by
      apply Finset.sum_congr rfl
      intro σ _
      let ε (p : Equiv.Perm I) : ℂ := (Equiv.Perm.sign p : ℤ)
      have hf : (∑ τ : Equiv.Perm I, ε τ * ∏ i, H (σ i) (τ i)) = (H.submatrix σ id).det := by
        rw [← Matrix.det_transpose, Matrix.det_apply']
        rfl
      change (∑ τ : Equiv.Perm I, ε σ * conj (ε τ) * ∏ i, H (σ i) (τ i)) = _
      have hreal (τ : Equiv.Perm I) : conj (ε τ) = ε τ := by
        simp [ε]
      simp_rw [hreal, mul_assoc]
      rw [← Finset.mul_sum, hf, Matrix.det_permute, ← mul_assoc]
      change ε σ * ε σ * H.det = H.det
      have h : ε σ * ε σ = 1 := by
        have hsign : conj (ε σ) * ε σ = 1 := permSign_conj_mul_self σ
        rwa [hreal σ] at hsign
      rw [h, one_mul]
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

/-- The row moment for a deterministic contribution concentrated in one column. -/
def coordinateMoment (i : I) (c : ℂ) : Matrix I I ℂ :=
  Matrix.of fun j k ↦ if j = i ∧ k = i then c else 0

private def fixedPointPermEquiv (i : I) :
    Equiv.Perm {j : I // j ≠ i} ≃ {σ : Equiv.Perm I // σ i = i} :=
  (Equiv.Perm.subtypeEquivSubtypePerm (fun j : I ↦ j ≠ i)).trans
    (Equiv.subtypeEquivRight (fun σ ↦ by
      constructor
      · intro h
        exact h i (not_not_intro rfl)
      · intro h j hj
        rcases not_ne_iff.mp hj with rfl
        exact h))

private theorem sum_fixedPoint_perms (i : I) (f : Equiv.Perm I → ℂ)
    (hf : ∀ σ, σ i ≠ i → f σ = 0) :
    (∑ σ : Equiv.Perm I, f σ) =
      ∑ σ : Equiv.Perm {j : I // j ≠ i}, f (Equiv.Perm.ofSubtype σ) := by
  classical
  let s : Finset (Equiv.Perm I) := Finset.univ.filter (fun σ ↦ σ i = i)
  have hs : ∑ σ ∈ s, f σ = ∑ σ : Equiv.Perm I, f σ := by
    apply Finset.sum_subset (Finset.subset_univ s)
    intro σ _ hσ
    exact hf σ (by simpa [s] using hσ)
  rw [← hs, Finset.sum_subtype (p := fun σ ↦ σ i = i) s (fun _ ↦ by simp [s])]
  exact (Equiv.sum_comp (fixedPointPermEquiv i) (fun σ ↦ f σ.val)).symm

/-- Selecting a transverse diagonal moment removes its row and its matching
column, with the diagonal weight multiplying the mixed determinant of the minor. -/
theorem determinantMoment_update_coordinate (M : I → Matrix I I ℂ) (i : I) (c : ℂ) :
    determinantMoment (Function.update M i (coordinateMoment i c)) =
      c * determinantMoment (fun j : {k : I // k ≠ i} ↦ (M j.val).submatrix Subtype.val Subtype.val) := by
  let ε (σ : Equiv.Perm I) : ℂ := (Equiv.Perm.sign σ : ℤ)
  let U := Function.update M i (coordinateMoment i c)
  let P (σ τ : Equiv.Perm I) : ℂ := ε σ * conj (ε τ) * ∏ k, U k (σ k) (τ k)
  have hprod (σ τ : Equiv.Perm I) :
      (∏ k, U k (σ k) (τ k)) = coordinateMoment i c (σ i) (τ i) *
        ∏ k : {k : I // k ≠ i}, M k.val (σ k.val) (τ k.val) := by
    rw [prod_updated_row_moment]
    rw [Finset.prod_subtype (p := fun k ↦ k ≠ i) _ (fun _ ↦ by simp)]
  have hσ (σ τ : Equiv.Perm I) (h : σ i ≠ i) : P σ τ = 0 := by
    simp [P, hprod, coordinateMoment, h]
  have hτ (σ τ : Equiv.Perm I) (h : τ i ≠ i) : P σ τ = 0 := by
    simp [P, hprod, coordinateMoment, h]
  change (∑ σ : Equiv.Perm I, ∑ τ : Equiv.Perm I, P σ τ) = _
  rw [sum_fixedPoint_perms i (fun σ ↦ ∑ τ, P σ τ) (fun σ h ↦ Finset.sum_eq_zero fun τ _ ↦ hσ σ τ h)]
  simp_rw [sum_fixedPoint_perms i (P _) (hτ _)]
  unfold determinantMoment
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  apply Finset.sum_congr rfl
  intro τ _
  have hfix (e : Equiv.Perm {k : I // k ≠ i}) : Equiv.Perm.ofSubtype e i = i :=
    Equiv.Perm.ofSubtype_apply_of_not_mem _ (not_not_intro rfl)
  simp only [P, hprod, coordinateMoment, Matrix.of_apply, hfix, and_self, ite_true, ε,
    Equiv.Perm.sign_ofSubtype, Equiv.Perm.ofSubtype_apply_coe, Matrix.submatrix_apply]
  ring

/-- Multilinear expansion by the set of rows in which the second moment
contribution is selected. -/
theorem determinantMoment_add_rows (A B : I → Matrix I I ℂ) :
    determinantMoment (fun i ↦ A i + B i) =
      ∑ s : Finset I, determinantMoment (fun i ↦ if i ∈ s then B i else A i) := by
  classical
  let ε (σ : Equiv.Perm I) : ℂ := (Equiv.Perm.sign σ : ℤ)
  let P (s : Finset I) (σ τ : Equiv.Perm I) : ℂ :=
    ε σ * conj (ε τ) * ∏ i, (if i ∈ s then B i else A i) (σ i) (τ i)
  calc
    _ = ∑ σ : Equiv.Perm I, ∑ τ : Equiv.Perm I, ∑ s : Finset I, P s σ τ := by
      unfold determinantMoment
      apply Finset.sum_congr rfl
      intro σ _
      apply Finset.sum_congr rfl
      intro τ _
      simp only [Matrix.add_apply, P, ε, ← Finset.mul_sum]
      congr 1
      rw [show (∏ i, (A i (σ i) (τ i) + B i (σ i) (τ i))) =
          (∏ i, (B i (σ i) (τ i) + A i (σ i) (τ i))) by simp only [add_comm]]
      rw [Fintype.prod_add]
      apply Finset.sum_congr rfl
      intro s _
      rw [← Finset.prod_mul_prod_compl s (fun i ↦ (if i ∈ s then B i else A i) (σ i) (τ i))]
      congr 1
      · exact Finset.prod_congr rfl fun i hi ↦ by simp [hi]
      · exact Finset.prod_congr rfl fun i hi ↦ by simp [Finset.mem_compl.mp hi]
    _ = ∑ s : Finset I, ∑ σ : Equiv.Perm I, ∑ τ : Equiv.Perm I, P s σ τ := by
      trans ∑ σ : Equiv.Perm I, ∑ s : Finset I, ∑ τ : Equiv.Perm I, P s σ τ
      · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      · exact Finset.sum_comm
    _ = _ := rfl

end NHBandPoisson
