module

public import NHBandPoisson.FlatScoreInversePrefix
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! The Gaussian quadratic approximation to the log-mass increments
in Section 1.3, with an explicit finite-size covariance error. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix InnerProductSpace

namespace NHBandPoisson

def flatScorePrecision (q : ℝ) (ℓ : ℕ) : Matrix (Fin ℓ) (Fin ℓ) ℝ :=
  LinearMap.toMatrix' (flatScoreLinear q ℓ)

theorem flatScorePrecision_mulVec (q : ℝ) {ℓ : ℕ} (v : Fin ℓ → ℝ) :
    flatScorePrecision q ℓ *ᵥ v = flatScoreLinear q ℓ v :=
  LinearMap.toMatrix'_mulVec _ _

theorem posDef_flatScorePrecision {q δ : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ)
    (hδ' : δ ≤ 1) (hBulk : q ≤ 1-δ) (ℓ : ℕ) :
    (flatScorePrecision q ℓ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_,?_⟩
  · apply Matrix.isHermitian_iff_isSymm.mpr
    change (flatScorePrecision q ℓ)ᵀ = flatScorePrecision q ℓ
    ext i j
    simp only [Matrix.transpose_apply,flatScorePrecision,LinearMap.toMatrix'_apply]
    have h := flatScoreLinear_symmetric q (Pi.single j (1:ℝ)) (Pi.single i (1:ℝ))
    simpa only [Pi.single_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',
      Finset.mem_univ,ite_true] using h
  · intro x hx
    rw [flatScorePrecision_mulVec]
    change 0 < ∑ i, x i*flatScoreLinear q ℓ x i
    refine lt_of_lt_of_le (mul_pos (by positivity : 0 < 2*δ/9) ?_)
      (flatScoreLinear_coercive hq hδ.le hδ' hBulk x)
    by_contra! h
    apply hx
    funext i
    have hi := Finset.single_le_sum (f:=fun j ↦ x j^2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    change x i = 0
    nlinarith only [hi.trans h]

/-- Ambient Gaussian with precision equal to the flat Hessian times
the width. The zero-sum projection supplies the ring increments. -/
def quadraticRingReferenceGaussian (q W : ℝ) (ℓ : ℕ) :
    Measure (EuclideanSpace ℝ (Fin ℓ)) :=
  multivariateGaussian 0 (W⁻¹ • (flatScorePrecision q ℓ)⁻¹)

def quadraticRingCenteredIncrement {ℓ : ℕ} (x : EuclideanSpace ℝ (Fin ℓ)) (i : Fin ℓ) : ℝ :=
  x i-(∑ j, x j)/(ℓ : ℝ)

theorem sum_quadraticRingCenteredIncrement {ℓ : ℕ} (x : EuclideanSpace ℝ (Fin ℓ)) :
    (∑ i, quadraticRingCenteredIncrement x i) = 0 := by
  classical
  by_cases h : ℓ = 0
  · subst ℓ
    simp
  · simp only [quadraticRingCenteredIncrement,Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp [show (ℓ : ℝ) ≠ 0 by exact_mod_cast h]
    ring

def quadraticRingPrefix {ℓ : ℕ} (j : Fin ℓ) (x : EuclideanSpace ℝ (Fin ℓ)) : ℝ :=
  ∑ i ∈ prefixBonds j, quadraticRingCenteredIncrement x i

theorem quadraticRingPrefix_eq_inner {ℓ : ℕ} (j : Fin ℓ) (x : EuclideanSpace ℝ (Fin ℓ)) :
    quadraticRingPrefix j x =
      ⟪WithLp.toLp 2 (centeredIndicatorDirection (prefixBonds j)).val,x⟫_ℝ := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply',RCLike.conj_to_real]
  simp_rw [centeredIndicatorDirection_apply,sub_mul,ite_mul,one_mul,zero_mul]
  rw [Finset.sum_sub_distrib,← Finset.sum_filter,← Finset.mul_sum]
  unfold quadraticRingPrefix quadraticRingCenteredIncrement
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
  have h : Finset.univ.filter (fun i ↦ i ∈ prefixBonds j) = prefixBonds j := by ext; simp
  rw [h]
  ring

theorem covariance_quadraticRingPrefix {q δ W : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ)
    (hδ' : δ ≤ 1) (hBulk : q ≤ 1-δ) (hW : 0 < W) {ℓ : ℕ} (j k : Fin ℓ) :
    cov[quadraticRingPrefix j, quadraticRingPrefix k; quadraticRingReferenceGaussian q W ℓ] =
      W⁻¹ * ∑ i, (centeredIndicatorDirection (prefixBonds j)).val i *
        ((flatScorePrecision q ℓ)⁻¹ *ᵥ (centeredIndicatorDirection (prefixBonds k)).val) i := by
  let K : Matrix (Fin ℓ) (Fin ℓ) ℝ := W⁻¹ • (flatScorePrecision q ℓ)⁻¹
  have hK : K.PosSemidef :=
    (posDef_flatScorePrecision hq hδ hδ' hBulk ℓ).inv.posSemidef.smul (inv_nonneg.mpr hW.le)
  let μ := (multivariateGaussian (0 : EuclideanSpace ℝ (Fin ℓ)) K)
  have hJ : quadraticRingPrefix j = fun x ↦
      ⟪WithLp.toLp 2 (centeredIndicatorDirection (prefixBonds j)).val,x⟫_ℝ :=
    funext (quadraticRingPrefix_eq_inner j)
  have hK' : quadraticRingPrefix k = fun x ↦
      ⟪WithLp.toLp 2 (centeredIndicatorDirection (prefixBonds k)).val,x⟫_ℝ :=
    funext (quadraticRingPrefix_eq_inner k)
  change cov[quadraticRingPrefix j,quadraticRingPrefix k;μ] = _
  rw [hJ,hK',← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
    covarianceBilin_multivariateGaussian hK]
  change (centeredIndicatorDirection (prefixBonds j)).val ⬝ᵥ
    ((W⁻¹ • (flatScorePrecision q ℓ)⁻¹) *ᵥ (centeredIndicatorDirection (prefixBonds k)).val) = _
  rw [Matrix.smul_mulVec,dotProduct_smul]
  rfl

theorem abs_covariance_quadraticRingPrefix_sub_bridgeKernel {q δ W : ℝ} (hq : 0 ≤ q)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hBulk : q ≤ 1-δ) (hW : 0 < W) {ℓ : ℕ} (j k : Fin ℓ) :
    let a := 2*(1-q)/3
    let b := (2*q-1)/9
    |cov[quadraticRingPrefix j,quadraticRingPrefix k;quadraticRingReferenceGaussian q W ℓ]-
      ((min j.val k.val : ℝ)-(j.val : ℝ)*(k.val : ℝ)/(ℓ : ℝ))/(W*a)| ≤
      2*|b| / (W*a*(2*δ/9)) := by
  intro a b
  let H := flatScorePrecision q ℓ
  let u := (centeredIndicatorDirection (prefixBonds j)).val
  let y := (centeredIndicatorDirection (prefixBonds k)).val
  let v := H⁻¹ *ᵥ y
  have ha : 0 < a := by unfold a; linarith
  have hc : 0 < 2*δ/9 := by positivity
  have hDet : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp
    (posDef_flatScorePrecision hq hδ hδ' hBulk ℓ).isUnit
  have hv : flatScoreLinear q ℓ v = y := by
    change flatScoreLinear q ℓ (H⁻¹ *ᵥ y) = y
    rw [← flatScorePrecision_mulVec,Matrix.mulVec_mulVec]
    change (H*H⁻¹) *ᵥ y = y
    rw [H.mul_nonsing_inv hDet,Matrix.one_mulVec]
  have h := abs_flatScore_inversePrefixDot_sub_bridgeKernel hq hδ hδ' hBulk j k v hv
  rw [covariance_quadraticRingPrefix hq hδ hδ' hBulk hW]
  let Z := (min j.val k.val : ℝ)-(j.val : ℝ)*(k.val : ℝ)/(ℓ : ℝ)
  change |W⁻¹ * (∑ i, u i*v i)-Z/(W*a)| ≤ _
  change |(∑ i, u i*v i)-Z/a| ≤ 2 * |b| / (a*(2*δ/9)) at h
  rw [show W⁻¹ * (∑ i, u i*v i)-Z/(W*a) =
      W⁻¹ *((∑ i, u i*v i)-Z/a) by field_simp,
    abs_mul,abs_of_pos (inv_pos.mpr hW)]
  exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hW.le)).trans_eq (by
    rw [inv_mul_eq_div,div_div,mul_comm (a*(2*δ/9)) W,← mul_assoc])

end NHBandPoisson
