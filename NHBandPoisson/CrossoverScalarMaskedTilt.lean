module

public import NHBandPoisson.CrossoverDefectGaussianCovariance
public import NHBandPoisson.CrossoverScalarLocalRemainders
public import NHBandPoisson.GinibreAffineCyclicClippedTilt

/-! For both scalar fields, the nonlinear interactions on unaffected
edges cost an exponential of order L/W under the Gaussian used
for the specified crossover defect set. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal BigOperators

namespace NHBandPoisson

local notation "E" => EuclideanSpace ℝ (Fin 2 × Unit)

theorem crossoverPositiveScalarRemainder_affine (q : ℝ) (z : E) :
    crossoverPositiveScalarRemainder q z =
      (1-q)*crossoverPositiveScalarRemainder 0 z+q*crossoverPositiveScalarRemainder 1 z := by
  unfold crossoverPositiveScalarRemainder crossoverScalarFrameStepEnergy localEnergy ratioEnergy
    crossoverScalarActionQuadratic
  ring

private theorem crossoverCompactScalarRemainder_affine (q : ℝ) (z : E) :
    crossoverCompactScalarRemainder q z =
      (1-q)*crossoverCompactScalarRemainder 0 z+q*crossoverCompactScalarRemainder 1 z := by
  simp only [crossoverCompactScalarRemainder, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  unfold crossoverScalarActionQuadratic
  ring

/-- The scalar clipped remainder bound is uniform in the number and
positions of the removed edges and over bulk parameters. -/
theorem exists_crossoverMaskedScalarTilt_bounds {δ c : ℝ}
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hc : 0 < c) (hc₁ : c ≤ 1) {P : ℝ} (hP : 0 < P) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      ∀ {n : ℕ} (e : Equiv.Perm (Fin n)), (∀ i, e.symm i ≠ i) →
      ∀ {q W d ε : ℝ}, 0 ≤ q → q ≤ 1-δ → 0 < W → d ≤ min (δ/9) c/2 →
        0 < ε → ε ≤ r →
      ∀ (D I : Finset (Fin n)) (s : ℝ), |s| ≤ P*W →
        let A := crossoverDefectPrecision q c D-d • 1
        let S := ((2*W)⁻¹ • A⁻¹).submatrix
          (Prod.fst : Fin n × Unit → Fin n) Prod.fst
        let μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n × Unit)) S
        let Fpos := ginibreAdjacentSumOn I e (crossoverPositiveScalarRemainder q ∘ ginibreEuclideanClip ε)
        let Fcompact := ginibreAdjacentSumOn I e (crossoverCompactScalarRemainder q ∘ ginibreEuclideanClip ε)
        (Integrable (fun x ↦ Real.exp (s * Fpos x)) μ ∧
          (∫ x, Real.exp (s * Fpos x) ∂μ) ≤ Real.exp (C*(n:ℝ)/W)) ∧
        (Integrable (fun x ↦ Real.exp (s * Fcompact x)) μ ∧
          (∫ x, Real.exp (s * Fcompact x) ∂μ) ≤ Real.exp (C*(n:ℝ)/W)) := by
  let a := min (δ/9) c
  have ha : 0 < a := lt_min (by positivity) hc
  let B := P/a
  obtain ⟨r₀,C₀,hr₀,hC₀,H₀⟩ := exists_ginibreAffineAdjacentClippedCubicTiltOn_bounds
    crossoverPositiveScalarRemainder crossoverPositiveScalarRemainder_affine
    (contDiffAt_crossoverPositiveScalarRemainder 0) (contDiffAt_crossoverPositiveScalarRemainder 1)
    (isBigO_crossoverPositiveScalarRemainder (by norm_num) (by norm_num))
    (isBigO_crossoverPositiveScalarRemainder (by norm_num) (by norm_num)) B
  obtain ⟨r₁,C₁,hr₁,hC₁,H₁⟩ := exists_ginibreAffineAdjacentClippedCubicTiltOn_bounds
    crossoverCompactScalarRemainder crossoverCompactScalarRemainder_affine
    (contDiffAt_crossoverCompactScalarRemainder 0) (contDiffAt_crossoverCompactScalarRemainder 1)
    (isBigO_crossoverCompactScalarRemainder (by norm_num) (by norm_num))
    (isBigO_crossoverCompactScalarRemainder (by norm_num) (by norm_num)) B
  let C := max C₀ C₁*P/a^2
  have hC : 0 < C := by unfold C; positivity [hC₀.trans_le (le_max_left C₀ C₁)]
  refine ⟨min r₀ r₁,C,lt_min hr₀ hr₁,hC,?_⟩
  intro n e he q W d ε hq hBulk hW hd hε hCut D I s hs A S μ Fpos Fcompact
  let v : ℝ≥0 := ⟨(a*W)⁻¹, by positivity⟩
  have hv : 0 < v := by exact inv_pos.mpr (mul_pos ha hW)
  obtain ⟨hPos,hCov⟩ := crossoverDefectPrecision_shifted_covariance_bounds hq hδ hδ₁ hBulk hc hc₁ hW hd D
  let p : Fin n × Unit → Fin n := Prod.fst
  have hp : Function.Injective p := fun x y h ↦ Prod.ext h (Subsingleton.elim _ _)
  have hS : S.PosSemidef := hPos.posSemidef.submatrix p
  have hU : ((v:ℝ) • (1 : Matrix (Fin n × Unit) (Fin n × Unit) ℝ)-S).PosSemidef := by
    have h := hCov.submatrix p
    simp only [Matrix.submatrix_sub, Matrix.submatrix_smul] at h
    change ((v:ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ).submatrix p p-S).PosSemidef at h
    simpa only [Matrix.submatrix_one p hp] using h
  have hB : (v:ℝ)*|s| ≤ B := by
    refine (mul_le_mul_of_nonneg_left hs v.coe_nonneg).trans_eq ?_
    unfold v B
    change (a*W)⁻¹ * (P*W) = P/a
    field_simp
  have hq' : q ≤ 1 := hBulk.trans (sub_le_self _ hδ.le)
  have hScale {K : ℝ} (hK : 0 ≤ K) (hK' : K ≤ max C₀ C₁) :
      K * |s| * (v:ℝ)^2 * (n:ℝ) ≤ C*(n:ℝ)/W := by
    calc
      _ ≤ max C₀ C₁*(P*W)*(v:ℝ)^2*(n:ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul hK' hs (abs_nonneg _) (hK.trans hK')) (sq_nonneg _)) (by positivity)
      _ = _ := by
        change max C₀ C₁*(P*W)*((a*W)⁻¹)^2*(n:ℝ) = max C₀ C₁ * P / a^2 * (n:ℝ) / W
        field_simp
  have h₀ := H₀ hv hS hU I e he hε (hCut.trans (min_le_left _ _)) hq hq' s hB
  have h₁ := H₁ hv hS hU I e he hε (hCut.trans (min_le_right _ _)) hq hq' s hB
  dsimp only at h₀ h₁
  simp only [Fintype.card_fin] at h₀ h₁
  exact ⟨⟨h₀.1,h₀.2.2.trans (Real.exp_le_exp.mpr (hScale hC₀.le (le_max_left _ _)))⟩,
    ⟨h₁.1,h₁.2.2.trans (Real.exp_le_exp.mpr (hScale hC₁.le (le_max_right _ _)))⟩⟩

end NHBandPoisson
