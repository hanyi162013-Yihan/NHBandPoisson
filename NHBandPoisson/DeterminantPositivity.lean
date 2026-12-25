module

public import NHBandPoisson.DeterminantMoment
public import Mathlib.Analysis.Matrix.Order

/-! Positivity and monotonicity of the mixed determinant. -/

@[expose] public section

open scoped BigOperators ComplexConjugate ComplexOrder Matrix MatrixOrder

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- For Gram row moments the mixed determinant is a finite sum of squared
determinants, one for each independent selection of a Gram column per row. -/
theorem determinantMoment_gram {J : I → Type*} [∀ i, Fintype (J i)]
    (A : ∀ i, Matrix I (J i) ℂ) :
    determinantMoment (fun i ↦ A i * (A i)ᴴ) =
      ∑ f : ∀ i, J i, ((‖(Matrix.of fun i j ↦ A i j (f i)).det‖ ^ 2 : ℝ) : ℂ) := by
  let ε (σ : Equiv.Perm I) : ℂ := (Equiv.Perm.sign σ : ℤ)
  let P (f : ∀ i, J i) (σ τ : Equiv.Perm I) : ℂ :=
    ε σ * conj (ε τ) * ∏ i, A i (σ i) (f i) * conj (A i (τ i) (f i))
  calc
    _ = ∑ σ : Equiv.Perm I, ∑ τ : Equiv.Perm I, ∑ f : ∀ i, J i, P f σ τ := by
      unfold determinantMoment
      apply Finset.sum_congr rfl
      intro σ _
      apply Finset.sum_congr rfl
      intro τ _
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fintype.prod_sum, ← Finset.mul_sum, P, ε]
      rfl
    _ = ∑ f : ∀ i, J i, ∑ σ : Equiv.Perm I, ∑ τ : Equiv.Perm I, P f σ τ := by
      trans ∑ σ : Equiv.Perm I, ∑ f : ∀ i, J i, ∑ τ : Equiv.Perm I, P f σ τ
      · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      · exact Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      rw [ofReal_norm_det_sq_eq]
      rfl

/-- A positive semidefinite complex matrix has a Gram factorization. -/
theorem exists_gram_of_posSemidef (M : Matrix I I ℂ) (hM : M.PosSemidef) :
    ∃ A : Matrix I I ℂ, M = A * Aᴴ := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.nonneg
  refine ⟨Bᴴ, ?_⟩
  change M = Bᴴ * B at hB
  simpa only [Matrix.conjTranspose_conjTranspose] using hB

/-- The mixed determinant of positive semidefinite row moments has
nonnegative real part. -/
theorem determinantMoment_nonneg (M : I → Matrix I I ℂ) (hM : ∀ i, (M i).PosSemidef) :
    0 ≤ (determinantMoment M).re := by
  choose A hA using fun i ↦ exists_gram_of_posSemidef (M i) (hM i)
  have hA' : M = (fun i ↦ A i * (A i)ᴴ) := funext hA
  rw [hA', determinantMoment_gram, Complex.re_sum]
  apply Finset.sum_nonneg
  intro f _
  have hf : 0 ≤ ‖(Matrix.of fun i j ↦ A i j (f i)).det‖ ^ 2 := sq_nonneg _
  simpa only [Complex.ofReal_re] using
    (show 0 ≤ (((‖(Matrix.of fun i j ↦ A i j (f i)).det‖ ^ 2 : ℝ) : ℂ)).re from
      (Complex.ofReal_re _).symm ▸ hf)

/-- The mixed determinant of positive semidefinite row moments is real. -/
theorem determinantMoment_im_eq_zero (M : I → Matrix I I ℂ) (hM : ∀ i, (M i).PosSemidef) :
    (determinantMoment M).im = 0 := by
  choose A hA using fun i ↦ exists_gram_of_posSemidef (M i) (hM i)
  rw [show M = _ from funext hA, determinantMoment_gram, Complex.im_sum]
  simp only [Complex.ofReal_im, Finset.sum_const_zero]

/-- Increasing a single row moment in the positive semidefinite order increases
the mixed determinant. -/
theorem determinantMoment_update_mono (M : I → Matrix I I ℂ)
    (hM : ∀ i, (M i).PosSemidef) (i : I) {A B : Matrix I I ℂ}
    (hAB : (B - A).PosSemidef) :
    (determinantMoment (Function.update M i A)).re ≤
      (determinantMoment (Function.update M i B)).re := by
  have h : B = A + (B - A) := by abel
  rw [h, determinantMoment_update_add, Complex.add_re]
  apply le_add_of_nonneg_right
  apply determinantMoment_nonneg
  intro j
  by_cases hj : j = i
  · subst j
    simpa only [Function.update_self] using hAB
  · simpa only [Function.update_of_ne hj] using hM j

/-- Rowwise positive semidefinite domination transfers to the mixed determinant. -/
theorem determinantMoment_mono {A B : I → Matrix I I ℂ}
    (hA : ∀ i, (A i).PosSemidef) (hAB : ∀ i, (B i - A i).PosSemidef) :
    (determinantMoment A).re ≤ (determinantMoment B).re := by
  classical
  have hB (i : I) : (B i).PosSemidef := by
    have h : B i = A i + (B i - A i) := by abel
    rw [h]
    exact (hA i).add (hAB i)
  let M (s : Finset I) (i : I) := if i ∈ s then B i else A i
  have hM (s : Finset I) (i : I) : (M s i).PosSemidef := by
    unfold M
    split_ifs
    · exact hB i
    · exact hA i
  have h (s : Finset I) : (determinantMoment A).re ≤ (determinantMoment (M s)).re := by
    induction s using Finset.induction_on with
    | empty =>
      have he : M ∅ = A := by funext i; simp [M]
      rw [he]
    | insert j s hj ih =>
      refine ih.trans ?_
      have hbase : Function.update (M s) j (A j) = M s := by
        rw [Function.update_eq_self_iff]
        simp [M, hj]
      have hnew : Function.update (M s) j (B j) = M (insert j s) := by
        funext i
        by_cases hi : i = j
        · subst i
          simp [M]
        · simp [M, hi, Function.update_of_ne]
      rw [← hbase, ← hnew]
      exact determinantMoment_update_mono _ (hM s) j (hAB j)
  have hAll : M Finset.univ = B := by funext i; simp [M]
  simpa only [hAll] using h Finset.univ

end NHBandPoisson
