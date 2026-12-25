module

public import NHBandPoisson.CrossoverDefectGaussianCovariance
public import NHBandPoisson.CrossoverDefectGaussianVolume
public import NHBandPoisson.CrossoverPositiveSymmetricRemainder

/-! The Gaussian completion at a prescribed set of positive-frame
defects acts separately on each Frobenius coordinate. The retained
nonlinear interactions have uniformly bounded exponential moments. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Kronecker NNReal

namespace NHBandPoisson

local notation "J[" n "]" => Fin n
local notation "K[" k "]" => GinibreHermitianComponent (k+1)
local notation "M[" i "]" => Matrix i i ℝ

def crossoverPositiveDefectPrecision (k : ℕ) {n : ℕ} (q c : ℝ)
    (D : Finset (Fin n)) : M[J[n] × K[k]] :=
  crossoverDefectPrecision q c D ⊗ₖ (1 : M[K[k]])

theorem crossoverPositiveDefectPrecision_form (k : ℕ) {n : ℕ} (q c : ℝ)
    (D : Finset (Fin n)) (x : J[n] × K[k] → ℝ) :
    x ⬝ᵥ (crossoverPositiveDefectPrecision k q c D) *ᵥ x =
      ∑ p : K[k], (fun i ↦ x (i,p)) ⬝ᵥ (crossoverDefectPrecision q c D) *ᵥ (fun i ↦ x (i,p)) := by
  let A := crossoverDefectPrecision q c D
  have h (i : J[n]) (p : K[k]) :
      (crossoverPositiveDefectPrecision k q c D *ᵥ x) (i,p) =
        (A *ᵥ (fun j ↦ x (j,p))) i := by
    classical
    simp [crossoverPositiveDefectPrecision, A, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, Matrix.one_apply]
  change (∑ j, x j * (crossoverPositiveDefectPrecision k q c D *ᵥ x) j) = _
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [h,A,dotProduct]

theorem posDef_crossoverPositiveDefectPrecision (k : ℕ) {n : ℕ} {q c δ : ℝ}
    (hq : 0 ≤ q) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hbulk : q ≤ 1-δ)
    (hc : 0 < c) (hc₁ : c ≤ 1) (D : Finset (Fin n)) :
    (crossoverPositiveDefectPrecision k q c D).PosDef :=
  (posDef_crossoverDefectPrecision hq hδ hδ₁ hbulk hc hc₁ D).kronecker Matrix.PosDef.one

theorem crossoverPositiveDefectPrecision_lower (k : ℕ) {n : ℕ} {q c δ : ℝ}
    (hq : 0 ≤ q) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hbulk : q ≤ 1-δ)
    (hc₁ : c ≤ 1) (D : Finset (Fin n)) (x : Fin n × K[k] → ℝ) :
    min (δ/9) c * (∑ p, (x p)^2) ≤ x ⬝ᵥ (crossoverPositiveDefectPrecision k q c D) *ᵥ x := by
  rw [Fintype.sum_prod_type,Finset.sum_comm,Finset.mul_sum,crossoverPositiveDefectPrecision_form]
  exact Finset.sum_le_sum fun p _ ↦
    (crossoverDefectPrecision_form_bounds hq hδ hδ₁ hbulk hc₁ D (fun i ↦ x (i,p))).1

theorem crossoverPositiveDefectPrecision_det_ratio_le (k : ℕ) {n : ℕ} {q c δ : ℝ}
    (hq : 0 ≤ q) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hbulk : q ≤ 1-δ)
    (hc : 0 < c) (hc₁ : c ≤ 1) (D : Finset (Fin n)) :
    (crossoverPositiveDefectPrecision k (n := n) q c ∅).det /
      (crossoverPositiveDefectPrecision k q c D).det ≤
      (min (δ/9) c)⁻¹ ^ (3 * D.card * Fintype.card K[k]) := by
  let A := crossoverDefectPrecision q c ∅ (n := n)
  let B := crossoverDefectPrecision q c D
  have hA := posDef_crossoverDefectPrecision (n := n) hq hδ hδ₁ hbulk hc hc₁ ∅
  have hB := posDef_crossoverDefectPrecision hq hδ hδ₁ hbulk hc hc₁ D
  have h := (crossoverDefectPrecision_det_ratios_le hq hδ hδ₁ hbulk hc hc₁ D).1
  change A.det / B.det ≤ _ at h
  simp only [crossoverPositiveDefectPrecision, Matrix.det_kronecker, Matrix.det_one, one_pow, mul_one]
  rw [← div_pow, pow_mul]
  exact pow_le_pow_left₀ (div_nonneg hA.det_pos.le hB.det_pos.le) h _

theorem exists_crossoverPositiveDefectTilt_bound (k : ℕ) {δ c P : ℝ}
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hc : 0 < c) (hc₁ : c ≤ 1) (hP : 0 < P) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      ∀ {n : ℕ} (e : Equiv.Perm (Fin n)), (∀ i, e.symm i ≠ i) →
        ∀ {q W ε : ℝ}, 0 ≤ q → q ≤ 1-δ → 0 < W → 0 < ε → ε ≤ r →
        ∀ (D I : Finset (Fin n)) (s : ℝ), |s| ≤ P*W →
        let A := crossoverPositiveDefectPrecision k q c D
        let μ := multivariateGaussian (0 : EuclideanSpace ℝ (J[n] × K[k])) ((2*W)⁻¹ • A⁻¹)
        let F := ginibreAdjacentSumOn I e (crossoverPositivePairCoordinateRemainder (k := k) q ∘
          ginibreEuclideanClip ε)
        Integrable (fun x ↦ Real.exp (s*F x)) μ ∧
          (∫ x, Real.exp (s*F x) ∂μ) ≤ Real.exp (C*(n:ℝ)/W) := by
  let a := min (δ/9) c
  have ha : 0 < a := lt_min (by positivity) hc
  obtain ⟨r,C,hr,hC,H⟩ := exists_ginibreAffineAdjacentClippedCubicTiltOn_bounds
    (crossoverPositivePairCoordinateRemainder (k := k)) crossoverPositivePairCoordinateRemainder_affine
    (contDiffAt_crossoverPositivePairCoordinateRemainder 0) (contDiffAt_crossoverPositivePairCoordinateRemainder 1)
    (isBigO_crossoverPositivePairCoordinateRemainder (by norm_num) (by norm_num))
    (isBigO_crossoverPositivePairCoordinateRemainder (by norm_num) (by norm_num)) (P/a)
  refine ⟨r,C*P/a^2,hr,by positivity,?_⟩
  intro n e he q W ε hq hBulk hW hε hCut D I s hs A μ F
  let v : ℝ≥0 := ⟨(a*W)⁻¹,by positivity⟩
  let B := crossoverDefectPrecision q c D
  let S : M[J[n]] := (2*W)⁻¹ • B⁻¹
  let T := S ⊗ₖ (1 : M[K[k]])
  have hv : 0 < v := inv_pos.mpr (mul_pos ha hW)
  obtain ⟨hS,hCov⟩ := crossoverDefectPrecision_shifted_covariance_bounds
    hq hδ hδ₁ hBulk hc hc₁ hW (d := 0) (by positivity : 0 ≤ min (δ/9) c/2) D
  simp only [zero_smul,sub_zero] at hS hCov
  have hT : T.PosSemidef := hS.posSemidef.kronecker Matrix.PosSemidef.one
  have hTU : ((v:ℝ) • (1:M[J[n] × K[k]])-T).PosSemidef := by
    have hh := hCov.kronecker (Matrix.PosSemidef.one : (1:M[K[k]]).PosSemidef)
    refine (show ((v:ℝ) • (1:M[J[n] × K[k]])-T) =
      (((v:ℝ) • (1:M[J[n]])-S) ⊗ₖ (1:M[K[k]])) from ?_) ▸ hh
    rw [← Matrix.one_kronecker_one, ← Matrix.smul_kronecker]
    ext i j
    simp only [T,Matrix.sub_apply,Matrix.kroneckerMap_apply,sub_mul]
  have hTA : (2*W)⁻¹ • A⁻¹ = T := by
    change (2*W)⁻¹ • (B ⊗ₖ (1:M[K[k]]))⁻¹ = T
    rw [Matrix.inv_kronecker,inv_one,← Matrix.smul_kronecker]
  have hBnd : (v:ℝ)*|s| ≤ P/a := by
    refine (mul_le_mul_of_nonneg_left hs v.coe_nonneg).trans_eq ?_
    change (a*W)⁻¹*(P*W) = P/a
    field_simp
  have h := H hv hT hTU I e he hε hCut hq (by linarith only [hBulk,hδ]) s hBnd
  change Integrable (fun x ↦ Real.exp (s*F x))
      (multivariateGaussian (0 : EuclideanSpace ℝ (J[n] × K[k])) T) ∧ _ at h
  change Integrable (fun x ↦ Real.exp (s*F x))
      (multivariateGaussian (0 : EuclideanSpace ℝ (J[n] × K[k])) ((2*W)⁻¹ • A⁻¹)) ∧
      (∫ x, Real.exp (s*F x) ∂(multivariateGaussian (0 : EuclideanSpace ℝ (J[n] × K[k]))
        ((2*W)⁻¹ • A⁻¹))) ≤ _
  rw [hTA]
  refine ⟨h.1,h.2.2.trans (Real.exp_le_exp.mpr ?_)⟩
  rw [Fintype.card_fin]
  calc
    _ ≤ C*(P*W)*(v:ℝ)^2*(n:ℝ) := by gcongr
    _ = C*P/a^2*(n:ℝ)/W := by
      change C*(P*W)*((a*W)⁻¹)^2*(n:ℝ) = _
      field_simp

end NHBandPoisson
