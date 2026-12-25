module

public import NHBandPoisson.DeterminantMoment

/-! Spreading a rank-one mean among rows with identical centered covariances. -/

@[expose] public section

open scoped BigOperators ComplexConjugate

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Simultaneously relabelling the rows on the two sides of the squared
determinant leaves the mixed moment unchanged. -/
theorem determinantMoment_permute_rows (M : I → Matrix I I ℂ) (e : Equiv.Perm I) :
    determinantMoment (M ∘ e) = determinantMoment M := by
  let ε (σ : Equiv.Perm I) : ℂ := (Equiv.Perm.sign σ : ℤ)
  let P (σ τ : Equiv.Perm I) := ε σ * conj (ε τ) * ∏ i, M i (σ i) (τ i)
  change (∑ σ : Equiv.Perm I, ∑ τ : Equiv.Perm I,
    ε σ * conj (ε τ) * ∏ i, M (e i) (σ i) (τ i)) = ∑ σ, ∑ τ, P σ τ
  rw [← Equiv.sum_comp (Equiv.mulRight e⁻¹) (fun σ ↦ ∑ τ, P σ τ)]
  apply Finset.sum_congr rfl
  intro σ _
  change _ = ∑ τ, P (σ * e⁻¹) τ
  rw [← Equiv.sum_comp (Equiv.mulRight e⁻¹) (P (σ * e⁻¹))]
  apply Finset.sum_congr rfl
  intro τ _
  have hε (s : Equiv.Perm I) : ε (s * e⁻¹) = ε s * ε e⁻¹ := by simp [ε, map_mul]
  have he : ε e⁻¹ * conj (ε e⁻¹) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign e⁻¹) with h | h <;> simp [ε, h]
  have hp : (∏ i, M (e i) (σ i) (τ i)) =
      ∏ i, M i ((σ * e⁻¹) i) ((τ * e⁻¹) i) := by
    rw [← Equiv.prod_comp e (fun i ↦ M i ((σ * e⁻¹) i) ((τ * e⁻¹) i))]
    have hinv (i : I) : e⁻¹ (e i) = i := e.symm_apply_apply i
    simp only [Equiv.Perm.mul_apply, hinv]
  change ε σ * conj (ε τ) * (∏ i, M (e i) (σ i) (τ i)) = P (σ * e⁻¹) (τ * e⁻¹)
  unfold P
  rw [hp, hε, hε, map_mul]
  have h : ε σ * ε e⁻¹ * (conj (ε τ) * conj (ε e⁻¹)) =
      ε σ * conj (ε τ) * (ε e⁻¹ * conj (ε e⁻¹)) := by ring
  rw [h, he, mul_one]

/-- Add a multiple of a common matrix to each row moment in a chosen set. -/
def spreadRows (M : I → Matrix I I ℂ) (s : Finset I) (R : Matrix I I ℂ)
    (a : I → ℂ) (i : I) : Matrix I I ℂ :=
  if i ∈ s then M i + a i • R else M i

omit [Fintype I] in
private theorem spreadRows_insert (M : I → Matrix I I ℂ) (s : Finset I) (i : I)
    (R : Matrix I I ℂ) (a : I → ℂ) :
    spreadRows M (insert i s) R a =
      Function.update (spreadRows M s R a) i (M i + a i • R) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [spreadRows]
  · simp [spreadRows, hj, Function.update_of_ne]

private theorem determinantMoment_spreadRows_forced
    (M : I → Matrix I I ℂ) (s : Finset I) (i : I) (hi : i ∉ s)
    (a : I → ℂ) (v w : I → ℂ) :
    determinantMoment (Function.update (spreadRows M s (Matrix.vecMulVec v w) a)
      i (Matrix.vecMulVec v w)) =
    determinantMoment (Function.update M i (Matrix.vecMulVec v w)) := by
  let R := Matrix.vecMulVec v w
  induction s using Finset.induction_on with
  | empty =>
    have he : spreadRows M ∅ R a = M := by funext j; simp [spreadRows]
    change determinantMoment (Function.update (spreadRows M ∅ R a) i R) = _
    rw [he]
  | insert j s hjs ih =>
    have hji : j ≠ i := fun h ↦ hi (h ▸ Finset.mem_insert_self _ _)
    have his : i ∉ s := fun h ↦ hi (Finset.mem_insert_of_mem h)
    rw [spreadRows_insert M s j, Function.update_comm hji,
      determinantMoment_update_add, determinantMoment_update_smul]
    have hbase : Function.update (Function.update (spreadRows M s R a) i R) j (M j) =
        Function.update (spreadRows M s R a) i R := by
      rw [Function.update_eq_self_iff]
      simp [spreadRows, hji, hjs]
    rw [hbase, ih his]
    have hz := determinantMoment_eq_zero_of_repeated_rankOne
      (Function.update (Function.update (spreadRows M s R a) i R) j R) j i hji v w
      (Function.update_self _ _ _) (by simp [Function.update_of_ne hji.symm, R])
    rw [hz, mul_zero, add_zero]

/-- Expanding simultaneous rank-one updates leaves only the baseline and terms
that choose the rank-one summand in exactly one row. -/
theorem determinantMoment_spreadRows (M : I → Matrix I I ℂ) (s : Finset I)
    (a : I → ℂ) (v w : I → ℂ) :
    determinantMoment (spreadRows M s (Matrix.vecMulVec v w) a) =
      determinantMoment M +
        ∑ i ∈ s, a i * determinantMoment (Function.update M i (Matrix.vecMulVec v w)) := by
  let R := Matrix.vecMulVec v w
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, add_zero]
    congr 1
  | insert j s hjs ih =>
    rw [spreadRows_insert M s j, determinantMoment_update_add, determinantMoment_update_smul,
      Finset.sum_insert hjs]
    have hbase : Function.update (spreadRows M s R a) j (M j) = spreadRows M s R a := by
      rw [Function.update_eq_self_iff]
      simp [spreadRows, hjs]
    rw [hbase, ih, determinantMoment_spreadRows_forced M s j hjs]
    ac_rfl

private theorem determinantMoment_update_eq_of_equal_rows (M : I → Matrix I I ℂ)
    (i j : I) (h : M i = M j) (R : Matrix I I ℂ) :
    determinantMoment (Function.update M i R) = determinantMoment (Function.update M j R) := by
  by_cases hij : i = j
  · subst j
    rfl
  · have hs : (Function.update M i R) ∘ Equiv.swap i j = Function.update M j R := by
      funext k
      by_cases hki : k = i
      · subst k
        simp [Function.update_of_ne, hij, Ne.symm hij, h]
      · by_cases hkj : k = j
        · subst k
          simp
        · simp [Equiv.swap_apply_of_ne_of_ne hki hkj, Function.update_of_ne hki, Function.update_of_ne hkj]
    rw [← hs, determinantMoment_permute_rows]

/-- For rows with a common centered moment, distributing one rank-one mean
evenly across the rows preserves the mixed determinant. -/
theorem determinantMoment_spread_rankOne (M : I → Matrix I I ℂ) (s : Finset I)
    (i : I) (hi : i ∈ s) (h : ∀ j ∈ s, M j = M i) (v w : I → ℂ) :
    determinantMoment (Function.update M i (M i + Matrix.vecMulVec v w)) =
      determinantMoment (spreadRows M s (Matrix.vecMulVec v w) (fun _ ↦ (s.card : ℂ)⁻¹)) := by
  rw [determinantMoment_update_add, Function.update_eq_self, determinantMoment_spreadRows]
  congr 1
  rw [Finset.sum_congr rfl (fun j hj ↦ congrArg ((s.card : ℂ)⁻¹ * ·)
    (determinantMoment_update_eq_of_equal_rows M j i (h j hj) _)),
    Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀, one_mul]
  exact_mod_cast (Finset.card_pos.mpr ⟨i, hi⟩).ne'

end NHBandPoisson
