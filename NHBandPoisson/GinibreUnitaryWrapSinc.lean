module

public import NHBandPoisson.SchurFlagJacobian
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Pi.Bounds

/-! The product of the positive-root sinc factors is continuous at
eigenangle collisions and has a uniform quadratic logarithmic error
on a fixed neighborhood of the identity. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

theorem neg_log_sinc_le_sq {x : ℝ} (hx : |x| ≤ 1/2) :
    0 ≤ -Real.log (Real.sinc x) ∧ -Real.log (Real.sinc x) ≤ x^2 := by
  have hsmall : |x| < Real.pi/2 := by linarith only [hx,Real.pi_gt_three]
  have hl := Real.one_sub_sq_div_two_le_cos.trans (Real.cos_le_sinc hsmall)
  have hu := Real.sinc_le_one x
  have hx₂ : x^2 ≤ 1/4 := by
    have h := pow_le_pow_left₀ (abs_nonneg x) hx 2
    rw [sq_abs] at h
    norm_num at h ⊢
    exact h
  have hs : (1/2:ℝ) ≤ Real.sinc x := by linarith only [hl,hx₂]
  have hs₀ : 0 < Real.sinc x := lt_of_lt_of_le (by norm_num) hs
  constructor
  · exact neg_nonneg.mpr (Real.log_nonpos hs₀.le hu)
  · rw [← Real.log_inv]
    refine (Real.log_le_sub_one_of_pos (inv_pos.mpr hs₀)).trans ?_
    rw [inv_eq_one_div,div_sub_one hs₀.ne']
    apply (div_le_iff₀ hs₀).2
    have hprod := mul_le_mul_of_nonneg_left hs (sq_nonneg x)
    linarith only [hl,hprod]

def ginibreUnitaryWrapSinc {k : ℕ} (θ : Fin k → ℝ) : ℝ :=
  ∏ p : FlagLowerEntry k, Real.sinc ((θ p.1-θ p.2.val)/2)

theorem continuous_ginibreUnitaryWrapSinc (k : ℕ) :
    Continuous (ginibreUnitaryWrapSinc (k:=k)) := by
  unfold ginibreUnitaryWrapSinc
  exact continuous_finsetProd _ fun p _ ↦ Real.continuous_sinc.comp
    (((continuous_apply p.1).sub (continuous_apply p.2.val)).div_const 2)

theorem ginibreUnitaryWrapSinc_zero (k : ℕ) :
    ginibreUnitaryWrapSinc (0 : Fin k → ℝ)=1 := by simp [ginibreUnitaryWrapSinc]

theorem ginibreUnitaryWrapSinc_neg_log_bounds {k : ℕ} (θ : Fin k → ℝ)
    {δ : ℝ} (_hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2) (hθ : ∀ i, |θ i| ≤ δ) :
    0 < ginibreUnitaryWrapSinc θ ∧
      0 ≤ -Real.log (ginibreUnitaryWrapSinc θ) ∧
      -Real.log (ginibreUnitaryWrapSinc θ) ≤ (Fintype.card (FlagLowerEntry k):ℝ)*δ^2 := by
  let ψ (p : FlagLowerEntry k) := (θ p.1-θ p.2.val)/2
  have hp (p : FlagLowerEntry k) : |ψ p| ≤ δ := by
    unfold ψ
    rw [abs_div,show |(2:ℝ)|=2 by norm_num]
    exact (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
      ((abs_sub _ _).trans (by linarith only [hθ p.1,hθ p.2.val]))
  have hp₀ (p : FlagLowerEntry k) : 0 < Real.sinc (ψ p) :=
    Real.sinc_pos ((hp p).trans_lt (hδ'.trans_lt (by linarith [Real.pi_gt_three])))
  refine ⟨Finset.prod_pos (fun p _ ↦ hp₀ p),?_⟩
  have he : -Real.log (ginibreUnitaryWrapSinc θ) = ∑ p, -Real.log (Real.sinc (ψ p)) := by
    change -Real.log (∏ p, Real.sinc (ψ p))=_
    rw [Real.log_prod (fun p _ ↦ (hp₀ p).ne'),← Finset.sum_neg_distrib]
  rw [he]
  constructor
  · exact Finset.sum_nonneg fun p _ ↦ (neg_log_sinc_le_sq ((hp p).trans hδ')).1
  · calc
      _ ≤ ∑ _p : FlagLowerEntry k, δ^2 := Finset.sum_le_sum fun p _ ↦
        (neg_log_sinc_le_sq ((hp p).trans hδ')).2.trans
          (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hp p) 2)
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

theorem ginibreUnitaryWrapSinc_inverse_bounds {k : ℕ} (θ : Fin k → ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2) (hθ : ∀ i, |θ i| ≤ δ) :
    1 ≤ (ginibreUnitaryWrapSinc θ)⁻¹ ∧
      (ginibreUnitaryWrapSinc θ)⁻¹ ≤ Real.exp ((Fintype.card (FlagLowerEntry k):ℝ)*δ^2) := by
  obtain ⟨hPos,hLo,hHi⟩ := ginibreUnitaryWrapSinc_neg_log_bounds θ hδ hδ' hθ
  rw [← Real.exp_log (inv_pos.mpr hPos),Real.log_inv]
  exact ⟨(Real.one_le_exp_iff).mpr hLo,Real.exp_le_exp.mpr hHi⟩

end NHBandPoisson
