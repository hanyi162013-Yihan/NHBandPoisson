module

public import NHBandPoisson.BondCovariance
public import NHBandPoisson.EdgeSparseComparison

/-! Local covariance bounds give a uniform cost for the bond sign average. -/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder

namespace NHBandPoisson

/-- The coordinate projection onto the support of a bond row. -/
def bondSupportProjection {I : Type*} [DecidableEq I] (S : Finset I) : Matrix I I ℂ :=
  Matrix.diagonal (fun j ↦ if j ∈ S then 1 else 0)

theorem bondLocalMoment_apply_eq_zero {I : Type*} [DecidableEq I]
    (p : I → ℝ) (s : I → ℂ) (t : ℝ) (i j : I) (h : p i = 0 ∨ p j = 0) :
    bondLocalMoment p s t i j = 0 := by
  have hdiag : Matrix.diagonal (fun j ↦ (p j : ℂ)) i j = 0 := by
    by_cases hij : i = j
    · subst j
      simpa using h
    · exact Matrix.diagonal_apply_ne _ hij
  rcases h with h | h <;>
    simp [bondLocalMoment, Matrix.vecMulVec_apply, hdiag, h]

theorem bondLocalMoment_support_bounds {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → ℝ) (s : I → ℂ) (t p₀ c T : ℝ) (S : Finset I)
    (hp : ∀ i, 0 ≤ p i) (hs : ∀ i, ‖s i‖ = 1) (ht : 0 ≤ t) (hT : t ≤ T)
    (hc : 0 ≤ c) (hc₀ : c ≤ p₀) (hsum : (∑ i, p i) ≤ 1 - p₀)
    (hfloor : ∀ i ∈ S, c ≤ p i) (hzero : ∀ i ∉ S, p i = 0) :
    (bondLocalMoment p s t - c ^ 2 • bondSupportProjection S).PosSemidef ∧
      ((1 + T) • bondSupportProjection S - bondLocalMoment p s t).PosSemidef := by
  let P := bondSupportProjection S
  let K := bondLocalMoment p s t
  let L := Matrix.diagonal (fun i ↦ ((p₀ * p i : ℝ) : ℂ))
  let U := Matrix.diagonal (fun i ↦ (((1 + t) * p i : ℝ) : ℂ))
  have hp₀ := hc.trans hc₀
  have hdiag := bondLocalMoment_diagonal_bounds p s t p₀ hp hs ht hp₀ hsum
  have hL : (L - c ^ 2 • P).PosSemidef := by
    simp only [L, P, bondSupportProjection, ← Matrix.diagonal_smul]
    rw [Matrix.diagonal_sub]
    apply Matrix.PosSemidef.diagonal
    intro i
    by_cases hi : i ∈ S
    · simp only [Pi.zero_apply, Pi.smul_apply, hi, ite_true, Complex.real_smul, mul_one,
        ← Complex.ofReal_sub, Complex.zero_le_real]
      exact sub_nonneg.mpr (by
        rw [pow_two]
        exact mul_le_mul hc₀ (hfloor i hi) hc hp₀)
    · simp [hi, hzero i hi]
  have hU : ((1 + T) • P - U).PosSemidef := by
    simp only [U, P, bondSupportProjection, ← Matrix.diagonal_smul]
    rw [Matrix.diagonal_sub]
    apply Matrix.PosSemidef.diagonal
    intro i
    by_cases hi : i ∈ S
    · simp only [Pi.zero_apply, Pi.smul_apply, hi, ite_true, Complex.real_smul, mul_one,
        ← Complex.ofReal_sub, Complex.zero_le_real]
      apply sub_nonneg.mpr
      have hi₁ : p i ≤ 1 := (Finset.single_le_sum (fun j _ ↦ hp j) (Finset.mem_univ i)).trans
        (hsum.trans (sub_le_self _ hp₀))
      exact mul_le_of_le_one_right (by linarith only [ht]) hi₁ |>.trans
        (add_le_add_right hT 1)
    · simp [hi, hzero i hi]
  exact ⟨by
      rw [show K - c ^ 2 • P = (K - L) + (L - c ^ 2 • P) by abel]
      exact hdiag.1.add hL,
    by
      rw [show (1 + T) • P - K = ((1 + T) • P - U) + (U - K) by abel]
      exact hU.add hdiag.2⟩

private theorem edgeFlip_bondSupportProjection {n : ℕ} (e : Fin (n + 1))
    (S : Finset (Fin (n + 1))) :
    edgeFlip e * bondSupportProjection S * edgeFlip e = bondSupportProjection S := by
  rw [edgeFlip, bondSupportProjection, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases hi : i = e
  · subst i
    by_cases he : e ∈ S <;> simp [edgeSign, he]
  · simp [edgeSign, hi]

/-- Upper and lower bounds by the same support projection give the
comparison with the sign-averaged covariance. -/
theorem scaled_sub_symmetrizeEdgeMoment_posSemidef {n : ℕ} (e : Fin (n + 1))
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (S : Finset (Fin (n + 1))) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hL : (A - a • bondSupportProjection S).PosSemidef)
    (hU : (b • bondSupportProjection S - A).PosSemidef) :
    ((b / a) • A - symmetrizeEdgeMoment e A).PosSemidef := by
  let P := bondSupportProjection S
  let F := edgeFlip e
  have hflip : F * P * F = P := edgeFlip_bondSupportProjection e S
  have hU' : (b • P - F * A * F).PosSemidef := by
    have H := hU.mul_mul_conjTranspose_same F
    change (F * (b • P - A) * Fᴴ).PosSemidef at H
    have hF : Fᴴ = F := edgeFlip_conjTranspose e
    simpa only [hF, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hflip] using H
  have hU'' : (b • P - symmetrizeEdgeMoment e A).PosSemidef := by
    convert (hU.add hU').smul (show (0 : ℝ) ≤ 1 / 2 by norm_num) using 1
    change b • P - (1 / 2 : ℝ) • (A + F * A * F) =
      (1 / 2 : ℝ) • ((b • P - A) + (b • P - F * A * F))
    module
  have he : (b / a) • (A - a • P) + (b • P - symmetrizeEdgeMoment e A) =
      (b / a) • A - symmetrizeEdgeMoment e A := by
    rw [smul_sub, smul_smul, div_mul_cancel₀ _ ha.ne']
    abel
  rw [← he]
  exact (hL.smul (div_nonneg hb ha.le)).add hU''

end NHBandPoisson
