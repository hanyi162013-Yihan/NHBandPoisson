module

public import NHBandPoisson.GaussianBoundedCovarianceLinearMoment
public import NHBandPoisson.QuadraticRingIncrementCubeTail

/-! A bound on the covariance gives sub-Gaussian linear readouts and all fixed absolute moments. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "E" => EuclideanSpace ℝ I
local notation "M" => Matrix I I ℝ

theorem hasSubgaussianMGF_multivariateGaussian_dual_of_covariance_bound
    {v a : ℝ≥0} {S : M} (hS : S.PosSemidef)
    (hCov : ((v:ℝ) • (1:M)-S).PosSemidef) (L : E →L[ℝ] ℝ)
    (hA : (v:ℝ)*‖L‖^2≤a) :
    HasSubgaussianMGF (fun x ↦ L x) a (multivariateGaussian (0:E) S) := by
  refine ⟨?_,?_⟩
  · intro t
    exact (integral_exp_multivariateGaussian_dual_le hS hCov (t • L)).1
  · intro t
    have h := (integral_exp_multivariateGaussian_dual_le hS hCov (t • L)).2
    change (∫ x, Real.exp (t*L x) ∂multivariateGaussian (0:E) S)≤_
    refine h.trans (Real.exp_le_exp.mpr ?_)
    rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    calc
      _ = ((v:ℝ)*‖L‖^2)*(t^2/2) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hA (by positivity)).trans_eq (by ring)

theorem integral_abs_pow_multivariateGaussian_dual_le
    {v : ℝ≥0} {S : M} (hS : S.PosSemidef)
    (hCov : ((v:ℝ) • (1:M)-S).PosSemidef) (L : E →L[ℝ] ℝ)
    {σ : ℝ} (hσ : 0<σ) (hVar : (v:ℝ)*‖L‖^2≤σ^2) (p : ℕ) :
    let μ := multivariateGaussian (0:E) S
    Integrable (fun x ↦ |L x|^p) μ ∧
      (∫ x, |L x|^p ∂μ)≤2*(p.factorial:ℝ)*Real.exp (1/2)*σ^p := by
  intro μ
  let T := σ⁻¹ • L
  let G (x : E) := Real.exp (T x)+Real.exp (-T x)
  let c := (p.factorial:ℝ)*σ^p
  have hT : (v:ℝ)*‖T‖^2≤1 := by
    unfold T
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hσ.le),mul_pow,inv_pow]
    calc
      _ = ((v:ℝ)*‖L‖^2)/(σ^2) := by ring
      _ ≤ _ := (div_le_one₀ (sq_pos_of_pos hσ)).mpr hVar
  have hG₁ := integral_exp_multivariateGaussian_dual_le hS hCov T
  have hG₂ := integral_exp_multivariateGaussian_dual_le hS hCov (-T)
  have hQ : (v:ℝ)/2*‖T‖^2≤1/2 := by linarith only [hT]
  have hG : Integrable G μ := hG₁.1.add hG₂.1
  have hMean : (∫ x, G x ∂μ)≤2*Real.exp (1/2) := by
    have h₁ := hG₁.2.trans (Real.exp_le_exp.mpr hQ)
    have h₂ := hG₂.2
    rw [norm_neg] at h₂
    have h₂' : (∫ x, Real.exp (-T x) ∂μ)≤Real.exp (1/2) := by
      simpa only [neg_apply] using h₂.trans (Real.exp_le_exp.mpr hQ)
    have he := integral_add hG₁.1 hG₂.1
    change (∫ x, G x ∂μ)≤_
    rw [show (∫ x, G x ∂μ)=(∫ x, Real.exp (T x) ∂μ)+(∫ x, Real.exp (-T x) ∂μ) from he]
    linarith only [h₁,h₂']
  have hDom (x : E) : |L x|^p≤c*G x := by
    have hPow := Real.pow_div_factorial_le_exp |T x| (abs_nonneg _) p
    have hFac : 0<(p.factorial:ℝ) := by positivity
    rw [div_le_iff₀ hFac] at hPow
    have hX : L x=σ*(T x) := by
      unfold T
      rw [smul_apply,smul_eq_mul,← mul_assoc,mul_inv_cancel₀ hσ.ne',one_mul]
    rw [hX,abs_mul,abs_of_pos hσ,mul_pow]
    have hExp : Real.exp |T x|≤G x := by
      unfold G
      rcases le_or_gt 0 (T x) with h | h
      · rw [abs_of_nonneg h]
        exact le_add_of_nonneg_right (Real.exp_nonneg _)
      · rw [abs_of_neg h]
        exact le_add_of_nonneg_left (Real.exp_nonneg _)
    calc
      _ ≤ σ^p*(Real.exp |T x| *(p.factorial:ℝ)) :=
        mul_le_mul_of_nonneg_left hPow (by positivity)
      _ ≤ σ^p*(G x*(p.factorial:ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hExp hFac.le) (by positivity)
      _ = _ := by unfold c; ring
  have hI : Integrable (fun x ↦ |L x|^p) μ := (hG.const_mul c).mono'
    (L.continuous.abs.pow p).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hDom x)
  refine ⟨hI,(integral_mono hI (hG.const_mul c) hDom).trans ?_⟩
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hMean (by unfold c; positivity)).trans_eq (by unfold c; ring)

end NHBandPoisson
