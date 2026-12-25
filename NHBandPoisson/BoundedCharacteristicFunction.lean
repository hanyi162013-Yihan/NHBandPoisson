module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance

/-! The characteristic function of a small centered summand is close
to that of a Gaussian with the same variance. The error is linear in
the variance and in the pointwise bound on the summand. -/

@[expose] public noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace NHBandPoisson

private theorem norm_exp_sub_quadratic_le {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖exp z - (1+z+z^2/2)‖ ≤ ‖z‖^3 := by
  have h := Complex.exp_bound (n:=3) hz (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  exact h.trans (by nlinarith [pow_nonneg (norm_nonneg z) 3])

theorem norm_charFun_map_sub_gaussianReal_le_of_bounded_centered
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : Measurable X) (h0 : (∫ p, X p ∂μ) = 0)
    {b : ℝ} (hb : 0 ≤ b) (hBound : ∀ᵐ p ∂μ, |X p| ≤ b)
    {t : ℝ} (hSmall : |t| * b ≤ 1) :
    ‖charFun (μ.map X) t - charFun (gaussianReal 0 (Var[X;μ]).toNNReal) t‖ ≤
      2*(|t| * b)*t^2*Var[X;μ] := by
  let v := Var[X;μ]
  let e := |t| * b
  let u := t^2*v/2
  let z (p : Ω) := (↑(t*X p):ℂ)*I
  let L := (t:ℂ)*I
  let Q := -(t:ℂ)^2/2
  let P (p : Ω) := (1:ℂ)+L*(X p:ℂ)+Q*((X p)^2:ℝ)
  have hv : 0 ≤ v := variance_nonneg _ _
  have he : 0 ≤ e := mul_nonneg (abs_nonneg _) hb
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hL₂ : MemLp X 2 μ :=
    (memLp_const b).mono' hX.aestronglyMeasurable (hBound.mono fun p hp ↦ by simpa only [Real.norm_eq_abs] using hp)
  have hX₁ := hL₂.integrable (by norm_num)
  have hX₂ := (memLp_two_iff_integrable_sq hL₂.aestronglyMeasurable).mp hL₂
  have hVar : (∫ p, (X p)^2 ∂μ) = v := by
    simp [v,variance_eq_sub hL₂,h0]
  have hVb : v ≤ b^2 := by
    have hConst : (∫ _ : Ω, b^2 ∂μ) = b^2 := by simp
    rw [← hVar,← hConst]
    refine integral_mono_ae hX₂ (integrable_const _) ?_
    filter_upwards [hBound] with p hp
    rw [← sq_abs (X p)]
    exact pow_le_pow_left₀ (abs_nonneg _) hp 2
  have hUe : u ≤ e := by
    have h₁ : t^2*v ≤ e^2 := by
      calc
        _ ≤ t^2*b^2 := mul_le_mul_of_nonneg_left hVb (sq_nonneg _)
        _ = _ := by dsimp [e]; rw [mul_pow,sq_abs]
    have h₂ : e^2 ≤ e := by
      simpa only [pow_two,mul_one] using mul_le_mul_of_nonneg_left hSmall he
    change t^2*v/2 ≤ e
    linarith
  have hZ : Measurable z := by dsimp [z]; fun_prop
  have hExp : Integrable (fun p ↦ exp (z p)) μ :=
    (integrable_const (1:ℝ)).mono' (Complex.continuous_exp.measurable.comp hZ).aestronglyMeasurable
      (ae_of_all _ fun p ↦ by
        change ‖exp ((↑(t*X p):ℂ)*I)‖ ≤ 1
        rw [Complex.norm_exp_ofReal_mul_I])
  have hP : Integrable P μ :=
    ((integrable_const (1:ℂ)).add (hX₁.ofReal.const_mul L)).add (hX₂.ofReal.const_mul Q)
  have hChar : charFun (μ.map X) t = ∫ p, exp (z p) ∂μ := by
    rw [charFun_apply_real,integral_map hX.aemeasurable]
    · simp only [z,ofReal_mul]
    · exact (show Measurable (fun x : ℝ ↦ exp ((t:ℂ)*(x:ℂ)*I)) by fun_prop).aestronglyMeasurable
  have hPInt : (∫ p, P p ∂μ) = 1-(u:ℂ) := by
    let C : Ω → ℂ := fun _ ↦ 1
    let M (p : Ω) : ℂ := L*(X p:ℂ)
    let S (p : Ω) : ℂ := Q*((X p)^2:ℝ)
    have hC : Integrable C μ := integrable_const (1:ℂ)
    have hM : Integrable M μ := hX₁.ofReal.const_mul L
    have hS : Integrable S μ := hX₂.ofReal.const_mul Q
    calc
      (∫ p, P p ∂μ) = (∫ p, C p+M p ∂μ)+(∫ p, S p ∂μ) := integral_add (hC.add hM) hS
      _ = ((∫ p, C p ∂μ)+(∫ p, M p ∂μ))+(∫ p, S p ∂μ) := by rw [integral_add hC hM]
      _ = _ := by
        simp only [C,M,S,integral_const,probReal_univ,one_smul,integral_const_mul,integral_complex_ofReal,
          h0,hVar,ofReal_zero,mul_zero,add_zero]
        push_cast [u]
        unfold Q
        ring
  have hFirst : ‖charFun (μ.map X) t - (1-(u:ℂ))‖ ≤ e*t^2*v := by
    rw [hChar,← hPInt,← integral_sub hExp hP]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hR : Integrable (fun p ↦ (e*t^2)*(X p)^2) μ := hX₂.const_mul _
    calc
      _ ≤ ∫ p, (e*t^2)*(X p)^2 ∂μ := by
        apply integral_mono_ae (hExp.sub hP).norm hR
        filter_upwards [hBound] with p hp
        have hz : ‖z p‖ = |t| * |X p| := by simp [z]
        have hzb : ‖z p‖ ≤ e := by rw [hz]; exact mul_le_mul_of_nonneg_left hp (abs_nonneg _)
        have hPoly : P p = 1+z p+(z p)^2/2 := by
          dsimp [P,L,Q,z]
          push_cast
          rw [mul_pow ((t:ℂ)*(X p:ℂ)),Complex.I_sq]
          ring
        change ‖exp (z p)-P p‖ ≤ _
        rw [hPoly]
        calc
          _ ≤ ‖z p‖^3 := norm_exp_sub_quadratic_le (hzb.trans hSmall)
          _ = ‖z p‖*‖z p‖^2 := by ring
          _ ≤ e * ‖z p‖^2 := mul_le_mul_of_nonneg_right hzb (sq_nonneg _)
          _ = _ := by rw [hz,mul_pow,sq_abs,sq_abs]; ring
      _ = _ := by rw [integral_const_mul,hVar]
  have hGauss : charFun (gaussianReal 0 v.toNNReal) t = exp (-(u:ℂ)) := by
    rw [charFun_gaussianReal]
    push_cast [u,Real.coe_toNNReal v hv]
    congr 1
    ring
  have hU : ‖-(u:ℂ)‖ ≤ 1 := by
    rw [norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hu]
    exact hUe.trans hSmall
  have hSecond : ‖(1-(u:ℂ)) - exp (-(u:ℂ))‖ ≤ u^2 := by
    rw [norm_sub_rev,show exp (-(u:ℂ))-(1-(u:ℂ)) = exp (-(u:ℂ))-1-(-(u:ℂ)) by ring]
    have h := Complex.norm_exp_sub_one_sub_id_le hU
    simpa only [norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hu] using h
  change ‖charFun (μ.map X) t - charFun (gaussianReal 0 v.toNNReal) t‖ ≤ 2*e*t^2*v
  rw [hGauss]
  calc
    _ ≤ ‖charFun (μ.map X) t - (1-(u:ℂ))‖ + ‖(1-(u:ℂ)) - exp (-(u:ℂ))‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ e*t^2*v+u^2 := add_le_add hFirst hSecond
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right hUe hu
      dsimp [u] at h ⊢
      nlinarith only [h,mul_nonneg (mul_nonneg he (sq_nonneg t)) hv]

end NHBandPoisson
