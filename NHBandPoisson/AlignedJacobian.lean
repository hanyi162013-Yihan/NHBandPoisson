module

public import NHBandPoisson.RegressionEquivariance

/-! The conditional Jacobian depends only on the block masses up to scale. -/

@[expose] public section

open scoped BigOperators Matrix ComplexConjugate

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem keepBlocks_smul (p : Fin ℓ → Prop) [DecidablePred p] (c : ℂ) (v : BandVector W ℓ) :
    keepBlocks p (c • v) = c • keepBlocks p v := by
  funext i
  by_cases hi : p i.1 <;> simp [keepBlocks, hi]

theorem directionLengthSq_smul {I : Type*} [Fintype I] (c : ℂ) (v : I → ℂ) :
    directionLengthSq (c • v) = ‖c‖ ^ 2 * directionLengthSq v := by
  simp only [directionLengthSq, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

/-- Simultaneous nonzero rescaling of a constraint vector and action leaves
the regressed matrix unchanged. -/
theorem matrixRegression_smul {c : ℂ} (hc : c ≠ 0) (v s : BandVector W ℓ) (A : BandMatrix W ℓ) :
    matrixRegression (c • v) (c • s) A = matrixRegression v s A := by
  unfold matrixRegression
  rw [Matrix.mulVec_smul, ← smul_sub]
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  dsimp only [actionCorrectionTerm]
  simp only [keepBlocks_smul, directionLengthSq_smul]
  ext r j
  simp only [Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, map_mul, Complex.ofReal_mul]
  have hnorm : (((‖c‖ ^ 2 : ℝ) : ℂ)) = c * conj c := by
    rw [Complex.mul_conj', Complex.ofReal_pow]
  rw [hnorm, mul_inv_rev, mul_inv_rev]
  have hconj : conj c ≠ 0 := (map_ne_zero _).2 hc
  calc
    _ = (c * c⁻¹) * (conj c * (conj c)⁻¹) *
        (((directionLengthSq (keepBlocks (Adjacent b) v) : ℂ)⁻¹) *
          keepBlocks (fun j ↦ j = b) (s - A *ᵥ v) r * conj (keepBlocks (Adjacent b) v j)) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hc, mul_inv_cancel₀ hconj, one_mul, one_mul]

theorem expectedInvariantJacobian_smul (z : ℂ) {c : ℂ} (hc : c ≠ 0) (v : BandVector W ℓ) :
    expectedInvariantJacobian z (c • v) = expectedInvariantJacobian z v := by
  unfold expectedInvariantJacobian
  apply MeasureTheory.lintegral_congr
  intro A
  rw [smul_comm z c v, matrixRegression_smul hc]

private theorem exists_unitary_mulVec_eq_single {I : Type*} [Fintype I] [DecidableEq I]
    (j : I) (v : I → ℂ) :
    ∃ U : Matrix I I ℂ, U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
      U *ᵥ v = Pi.single j (Real.sqrt (directionLengthSq v) : ℂ) := by
  rcases (directionLengthSq_nonneg v).eq_or_lt with hzero | hv
  · have hf := (directionLengthSq_eq_zero_iff v).1 hzero.symm
    subst v
    refine ⟨1, by simp, by simp, ?_⟩
    simp [directionLengthSq]
  let r := Real.sqrt (directionLengthSq v)
  have hr : 0 < r := Real.sqrt_pos_of_pos hv
  have hr₂ : r ^ 2 = directionLengthSq v := Real.sq_sqrt hv.le
  let w : I → ℂ := ((r : ℂ)⁻¹) • v
  have hw : ∑ i, ‖w i‖ ^ 2 = 1 := by
    change directionLengthSq w = _
    rw [show w = ((r : ℂ)⁻¹) • v from rfl, directionLengthSq_smul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr, ← hr₂, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hr.ne')]
  obtain ⟨U, hU, hU', hrow⟩ := exists_unitary_row j w hw
  refine ⟨U, hU, hU', ?_⟩
  let s := U *ᵥ v
  have hj : s j = (r : ℂ) := by
    unfold s
    simp only [Matrix.mulVec, dotProduct, hrow, w, Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀,
      Complex.conj_ofReal, mul_assoc, ← Finset.mul_sum]
    have hs : (∑ x, conj (v x) * v x) = (directionLengthSq v : ℂ) := by
      simpa only [mul_comm, directionLengthSq] using sum_mul_conj_eq_norm_sq v
    rw [hs, ← hr₂, Complex.ofReal_pow, pow_two, inv_mul_cancel_left₀ (by exact_mod_cast hr.ne')]
  have hm : directionLengthSq s = directionLengthSq v :=
    sum_norm_sq_mulVec_of_conjTranspose_mul_eq_one U hU' v
  have hsum : (∑ i ∈ Finset.univ.erase j, ‖s i‖ ^ 2) = 0 := by
    have hsplit := Finset.sum_erase_add (s := (Finset.univ : Finset I))
      (fun i ↦ ‖s i‖ ^ 2) (Finset.mem_univ j)
    change _ + ‖s j‖ ^ 2 = directionLengthSq s at hsplit
    rw [hm, hj, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, hr₂] at hsplit
    linarith only [hsplit]
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg ‖s i‖)).1 hsum
  funext i
  by_cases hi : i = j
  · subst i
    simpa only [Pi.single_eq_same] using hj
  · have hz := norm_eq_zero.mp (sq_eq_zero_iff.mp (hzero i (Finset.mem_erase.2 ⟨hi, Finset.mem_univ _⟩)))
    change s i = _
    simpa [Pi.single_apply, hi] using hz

/-- Representative whose mass in each block lies on the same distinguished site. -/
noncomputable def alignedVector (a : Fin W) (μ : Fin ℓ → ℝ) : BandVector W ℓ :=
  fun i ↦ (Pi.single a (Real.sqrt (μ i.1) : ℂ) : Fin W → ℂ) i.2

theorem continuous_alignedVector (a : Fin W) : Continuous (alignedVector (ℓ := ℓ) a) := by
  apply continuous_pi
  intro i
  by_cases hi : i.2 = a
  · simp only [alignedVector, Pi.single_apply, hi, ite_true]
    exact Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (continuous_apply i.1))
  · simpa [alignedVector, Pi.single_apply, hi] using
      (continuous_const : Continuous (fun _ : Fin ℓ → ℝ ↦ (0 : ℂ)))

theorem blockMass_alignedVector (a : Fin W) (μ : Fin ℓ → ℝ) (b : Fin ℓ) (hb : 0 ≤ μ b) :
    blockMass (alignedVector a μ) b = μ b := by
  unfold blockMass alignedVector
  have hsum : (∑ j : Fin W, ‖(Pi.single a (Real.sqrt (μ b) : ℂ) : Fin W → ℂ) j‖ ^ 2) =
      ‖(Real.sqrt (μ b) : ℂ)‖ ^ 2 := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  rw [hsum, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hb]

/-- Every vector is sent to its block-mass representative by block unitary conjugation. -/
theorem exists_diagonalBlock_mulVec_eq_aligned (a : Fin W) (v : BandVector W ℓ) :
    ∃ U : Fin ℓ → Matrix (Fin W) (Fin W) ℂ,
      (∀ b, U b * (U b)ᴴ = 1) ∧ (∀ b, (U b)ᴴ * U b = 1) ∧
      diagonalBlockMatrix U *ᵥ v = alignedVector a (blockMass v) := by
  choose U hU hU' hUv using fun b : Fin ℓ ↦
    exists_unitary_mulVec_eq_single a (fun j : Fin W ↦ v (b, j))
  refine ⟨U, hU, hU', ?_⟩
  funext i
  rcases i with ⟨b, j⟩
  rw [diagonalBlockMatrix_mulVec_block, hUv]
  rfl

theorem expectedInvariantJacobian_eq_aligned (z : ℂ) (a : Fin W) (v : BandVector W ℓ) :
    expectedInvariantJacobian z v = expectedInvariantJacobian z (alignedVector a (blockMass v)) := by
  obtain ⟨U, hU, hU', hUv⟩ := exists_diagonalBlock_mulVec_eq_aligned a v
  rw [← hUv, expectedInvariantJacobian_diagonalBlock_mulVec z U hU hU']

end NHBandPoisson
