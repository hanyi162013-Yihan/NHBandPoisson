module

public import NHBandPoisson.AmplitudeVariance
public import NHBandPoisson.DeterminantPositivity
public import NHBandPoisson.DeterminantReductions

/-! The normalized amplitude row is a quadratic form on pinned sites and the spectral coordinate. -/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder ComplexConjugate

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The share-coordinate covariance obtained by removing the spectral
position from the centered part. -/
noncomputable def pinnedAmplitudeShare (b : I) (p : I → ℝ) (j : I) : ℝ :=
  if j = b then 0 else p j

/-- The normalized mean of the amplitude row in its pinned site coordinates. -/
noncomputable def amplitudeSiteMean (b k : I) (p : I → ℝ) (z : ℂ) (j : I) : ℂ :=
  if j = b then -1 else z * ((p j : ℂ) - if j = k then 1 else 0)

/-- The normalized amplitude moment, with the spectral column at slot `b`. -/
noncomputable def amplitudeSiteMoment (b k : I) (p : I → ℝ) (β : ℝ) (z : ℂ) : Matrix I I ℂ :=
  let q (j : I) := (pinnedAmplitudeShare b p j : ℂ)
  let m := amplitudeSiteMean b k p z
  Matrix.diagonal q - Matrix.vecMulVec q q + β • Matrix.vecMulVec m (star m)

/-- The value of a diagonal real matrix on a complex test vector. -/
theorem quadratic_diagonal_real (p : I → ℝ) (x : I → ℂ) :
    star x ⬝ᵥ (Matrix.diagonal (fun j ↦ (p j : ℂ)) *ᵥ x) =
      ((∑ j, p j * ‖x j‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Matrix.mulVec_diagonal, Complex.ofReal_sum, Pi.star_apply, Complex.star_def]
  apply Finset.sum_congr rfl
  intro j _
  rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj']
  ring

omit [DecidableEq I] in
/-- A rank-one Gram matrix takes the squared modulus of one linear form. -/
theorem quadratic_vecMulVec_star (v x : I → ℂ) :
    star x ⬝ᵥ (Matrix.vecMulVec v (star v) *ᵥ x) =
      ((‖star x ⬝ᵥ v‖ ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.vecMulVec_mulVec, dotProduct_smul, Complex.ofReal_pow, ← Complex.mul_conj']
  have h : star v ⬝ᵥ x = conj (star x ⬝ᵥ v) := by
    simp only [dotProduct, map_sum, map_mul, Pi.star_apply, Complex.star_def, Complex.conj_conj]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [h, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]

omit [DecidableEq I] in
theorem amplitudeMean_sub_const (p : I → ℝ) (x : I → ℂ) (u : ℂ) (hp : ∑ j, p j = 1) :
    amplitudeMean p (fun j ↦ x j - u) = amplitudeMean p x - u := by
  have hpc : ∑ j, (p j : ℂ) = 1 := by exact_mod_cast hp
  simp only [amplitudeMean, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hpc, one_mul]

omit [DecidableEq I] in
theorem amplitudeVariance_sub_const (p : I → ℝ) (x : I → ℂ) (u : ℂ) (hp : ∑ j, p j = 1) :
    amplitudeVariance p (fun j ↦ x j - u) = amplitudeVariance p x := by
  have hsum : (∑ j, p j * (x j * conj u).re) = (amplitudeMean p x * conj u).re := by
    unfold amplitudeMean
    rw [Finset.sum_mul, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_assoc, Complex.re_ofReal_mul]
  simp only [amplitudeVariance, amplitudeMean_sub_const p x u hp, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_sub, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, hp, one_mul]
  rw [show (∑ j, p j * (2 * (x j * conj u).re)) = 2 * ∑ j, p j * (x j * conj u).re by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ mul_left_comm _ _ _]
  rw [hsum]
  ring

/-- The pinned site matrix realizes the scalar amplitude form. -/
theorem quadratic_amplitudeSiteMoment (b k : I) (p : I → ℝ) (β : ℝ) (z : ℂ)
    (hp : ∑ j, p j = 1) (x : I → ℂ) :
    let a (j : I) := if j = b then 0 else conj (x j)
    star x ⬝ᵥ (amplitudeSiteMoment b k p β z *ᵥ x) =
      (amplitudeVariance p (fun j ↦ a j - a k) +
        β * ‖z * amplitudeMean p (fun j ↦ a j - a k) - conj (x b)‖ ^ 2 : ℝ) := by
  let a (j : I) := if j = b then 0 else conj (x j)
  let q (j : I) := pinnedAmplitudeShare b p j
  let v := amplitudeSiteMean b k p z
  let d (j : I) := a j - a k
  have hdiag : (∑ j, q j * ‖x j‖ ^ 2) = ∑ j, p j * ‖a j‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j = b <;> simp [q, a, pinnedAmplitudeShare, hj]
  have hqstar : star (fun j ↦ (q j : ℂ)) = (fun j ↦ (q j : ℂ)) := by
    funext j
    simp [Pi.star_apply]
  have hpair : star x ⬝ᵥ (fun j ↦ (q j : ℂ)) = amplitudeMean p a := by
    unfold dotProduct amplitudeMean
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j = b <;>
      simp [q, a, pinnedAmplitudeShare, hj, Pi.star_apply, mul_comm]
  have hv : star x ⬝ᵥ v = z * amplitudeMean p d - conj (x b) := by
    rw [show amplitudeMean p d = amplitudeMean p a - a k from amplitudeMean_sub_const _ _ _ hp]
    unfold dotProduct
    have h (j : I) : star x j * v j =
        z * ((p j : ℂ) * a j) - (if j = k then z * a j else 0) -
          (if j = b then conj (x j) else 0) := by
      by_cases hb : j = b
      · simp [v, amplitudeSiteMean, a, hb, Pi.star_apply]
      · by_cases hk : j = k
        · subst k
          simp [v, amplitudeSiteMean, a, hb, Pi.star_apply]
          ring
        · simp [v, amplitudeSiteMean, a, hb, hk, Pi.star_apply]
          ring
    simp_rw [h, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, amplitudeMean, mul_sub]
  change star x ⬝ᵥ (amplitudeSiteMoment b k p β z *ᵥ x) = _
  unfold amplitudeSiteMoment
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_sub,
    dotProduct_smul, quadratic_diagonal_real]
  change _ - (star x ⬝ᵥ (Matrix.vecMulVec (fun j ↦ (q j : ℂ)) (fun j ↦ (q j : ℂ)) *ᵥ x)) +
      β • (star x ⬝ᵥ (Matrix.vecMulVec v (star v) *ᵥ x)) = _
  have hqGram : Matrix.vecMulVec (fun j ↦ (q j : ℂ)) (fun j ↦ (q j : ℂ)) =
      Matrix.vecMulVec (fun j ↦ (q j : ℂ)) (star (fun j ↦ (q j : ℂ))) :=
    congrArg (Matrix.vecMulVec (fun j ↦ (q j : ℂ))) hqstar.symm
  rw [hqGram, quadratic_vecMulVec_star, quadratic_vecMulVec_star, hpair, hv, hdiag,
    Complex.real_smul, ← Complex.ofReal_mul, ← Complex.ofReal_sub, ← Complex.ofReal_add]
  congr 1
  change amplitudeVariance p a + β * ‖z * amplitudeMean p d - conj (x b)‖ ^ 2 = _
  rw [amplitudeVariance_sub_const p a (a k) hp]

omit [Fintype I] in
@[simp]
theorem amplitudeSiteMoment_at_pin (b k : I) (p : I → ℝ) (β : ℝ) (z : ℂ) :
    amplitudeSiteMoment b k p β z b b = (β : ℂ) := by
  simp [amplitudeSiteMoment, pinnedAmplitudeShare, amplitudeSiteMean, Matrix.vecMulVec_apply,
    Complex.real_smul]

/-- The normalized row dominates a positive contribution supported at the
spectral coordinate. -/
theorem amplitudeSiteMoment_sub_spectral_posSemidef (b k : I) (p : I → ℝ)
    (hp : ∀ j, 0 ≤ p j) (hs : ∑ j, p j = 1) {ν γ : ℝ} (hν : 3 ≤ ν)
    (hγ₀ : 0 ≤ γ) (hγ : γ ≤ (3 / 4 : ℝ) * p k) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    (amplitudeSiteMoment b k p (ν * p k) z - coordinateMoment b (γ : ℂ)).PosSemidef := by
  let q := pinnedAmplitudeShare b p
  let v := amplitudeSiteMean b k p z
  let r (j : I) : ℝ := if j = b then γ else 0
  have hr (j : I) : 0 ≤ r j := by
    by_cases hj : j = b <;> simp [r, hj, hγ₀]
  have hq (j : I) : 0 ≤ q j := by
    by_cases hj : j = b <;> simp [q, pinnedAmplitudeShare, hj, hp]
  have hV : (Matrix.vecMulVec v (star v)).PosSemidef := Matrix.posSemidef_vecMulVec_self_star v
  have hQ : (Matrix.vecMulVec (fun j ↦ (q j : ℂ)) (fun j ↦ (q j : ℂ))).PosSemidef := by
    have hstar : star (fun j ↦ (q j : ℂ)) = (fun j ↦ (q j : ℂ)) := by
      funext j
      simp [Pi.star_apply]
    simpa only [hstar] using Matrix.posSemidef_vecMulVec_self_star (fun j ↦ (q j : ℂ))
  have hC : coordinateMoment b (γ : ℂ) = Matrix.diagonal (fun j ↦ (r j : ℂ)) := by
    ext j l
    by_cases h : j = l
    · subst l
      by_cases hj : j = b <;> simp [r, coordinateMoment, hj]
    · have hl : ¬ (j = b ∧ l = b) := fun w ↦ h (w.1.trans w.2.symm)
      simp [r, coordinateMoment, Matrix.diagonal_apply_ne _ h, hl]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · rw [hC]
    unfold amplitudeSiteMoment
    exact ((((Matrix.PosSemidef.diagonal (fun j ↦ Complex.zero_le_real.mpr (hq j))).isHermitian).sub
      hQ.isHermitian).add (hV.smul (mul_nonneg (by linarith only [hν]) (hp k))).isHermitian).sub
        (Matrix.PosSemidef.diagonal (fun j ↦ Complex.zero_le_real.mpr (hr j))).isHermitian
  · intro x
    rw [hC, Matrix.sub_mulVec, dotProduct_sub, quadratic_amplitudeSiteMoment b k p _ z hs,
      quadratic_diagonal_real, ← Complex.ofReal_sub]
    apply Complex.zero_le_real.mpr
    apply sub_nonneg.mpr
    let a (j : I) := if j = b then 0 else conj (x j)
    let d (j : I) := a j - a k
    have hspec : (∑ j, r j * ‖x j‖ ^ 2) = γ * ‖conj (x b)‖ ^ 2 := by
      simp only [r, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        Complex.norm_conj]
    rw [hspec]
    exact (mul_le_mul_of_nonneg_right hγ (sq_nonneg _)).trans
      (amplitudeForm_spectral_lower p d hp hs k (sub_self _) hν z (conj (x b)) hz)

end NHBandPoisson
