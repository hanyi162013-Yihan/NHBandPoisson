module

public import NHBandPoisson.GinibreDeterminantPhaseMoments
public import NHBandPoisson.GinibreFrameQuadraticTransferTail
public import NHBandPoisson.UniformPowerIntegralBounds

/-! Fixed power and exponential moments can be joined on one measure
without requiring independence of the marked fields. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

variable {Ω : Type*} [MeasurableSpace Ω]

theorem lintegral_pow_add_ginibre_le (μ : Measure Ω) (f g : Ω → ℝ)
    (hf : Measurable f) (hg : Measurable g) (hf₀ : ∀ x, 0≤f x) (hg₀ : ∀ x, 0≤g x) (p : ℕ) :
    (∫⁻ x, ENNReal.ofReal ((f x+g x)^p) ∂μ)≤ENNReal.ofReal ((2:ℝ)^p)*
      ((∫⁻ x, ENNReal.ofReal ((f x)^p) ∂μ)+(∫⁻ x, ENNReal.ofReal ((g x)^p) ∂μ)) := by
  let F (x : Ω) := ENNReal.ofReal ((f x)^p)
  let G (x : Ω) := ENNReal.ofReal ((g x)^p)
  let C := ENNReal.ofReal ((2:ℝ)^p)
  have hmF : Measurable F := (hf.pow_const _).ennreal_ofReal
  have hmG : Measurable G := (hg.pow_const _).ennreal_ofReal
  refine (lintegral_mono (g:=fun x ↦ C*(F x+G x)) ?_).trans_eq ?_
  · intro x
    change ENNReal.ofReal ((f x+g x)^p)≤C*(F x+G x)
    unfold C F G
    rw [← ENNReal.ofReal_add (pow_nonneg (hf₀ x) _) (pow_nonneg (hg₀ x) _),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    simpa only [abs_of_nonneg (hf₀ x),abs_of_nonneg (hg₀ x),abs_of_nonneg (add_nonneg (hf₀ x) (hg₀ x))]
      using UniformPowerIntegralBounds.abs_add_pow_le (f x) (g x) p
  · have hSum : Measurable (fun x ↦ F x+G x) := hmF.add hmG
    rw [lintegral_const_mul C hSum,lintegral_add_left hmF]

theorem lintegral_exp_add_ginibre_le (μ : Measure Ω) (f g : Ω → ℝ)
    (hf : Measurable f) (hg : Measurable g) (a : ℝ) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (a*(f x+g x))) ∂μ)≤
      (∫⁻ x, ENNReal.ofReal (Real.exp ((2*a)*f x)) ∂μ)^(1/2:ℝ)*
      (∫⁻ x, ENNReal.ofReal (Real.exp ((2*a)*g x)) ∂μ)^(1/2:ℝ) := by
  let F (x : Ω) := ENNReal.ofReal (Real.exp (a*f x))
  let G (x : Ω) := ENNReal.ofReal (Real.exp (a*g x))
  have hmF : Measurable F := (Real.measurable_exp.comp (hf.const_mul a)).ennreal_ofReal
  have hmG : Measurable G := (Real.measurable_exp.comp (hg.const_mul a)).ennreal_ofReal
  have he (b : ℝ) : (ENNReal.ofReal (Real.exp (a*b)))^2=ENNReal.ofReal (Real.exp ((2*a)*b)) := by
    rw [← ENNReal.ofReal_pow (Real.exp_nonneg _),← Real.exp_nat_mul]
    norm_num
    rw [mul_assoc]
  have h := ginibreLIntegral_mul_le_sq μ hmF.aemeasurable hmG.aemeasurable
  simp only [F,G,← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add,← mul_add] at h
  simpa only [he] using h

set_option maxHeartbeats 3000000 in
theorem lintegral_pow_ginibreExtensive_error_le_of_moments (μ : Measure Ω)
    (Z : Ω → ℂ) (u θ E : Ω → ℝ) (hu : Measurable u) (hθ : Measurable θ) (hE : Measurable E)
    (hE₀ : ∀ x, 0≤E x) (p : ℕ) (hp : 0<p)
    (h : ∀ᵐ x ∂μ, ∃ r : ℂ, ‖r‖≤E x ∧ Z x=Complex.exp ((u x:ℂ)+Complex.I*(θ x:ℂ)+r))
    {s A B P Q K : ℝ} (hs : 0≤s) (hA : 0≤A) (hB : 0≤B) (hP : 0≤P) (hQ : 0≤Q)
    (hU : (∫⁻ x, ENNReal.ofReal (|u x|^(2*p)) ∂μ)≤ENNReal.ofReal (A*s^(2*p)))
    (hV : (∫⁻ x, ENNReal.ofReal ((E x)^(2*p)) ∂μ)≤ENNReal.ofReal (B*s^(2*p)))
    (hTu : (∫⁻ x, ENNReal.ofReal (Real.exp ((4*(p:ℝ))*|u x|)) ∂μ)≤ENNReal.ofReal P)
    (hTe : (∫⁻ x, ENNReal.ofReal (Real.exp ((4*(p:ℝ))*E x)) ∂μ)≤ENNReal.ofReal Q)
    (hWind : μ {x | θ x≠0}≤ENNReal.ofReal (K*s^p)) :
    (∫⁻ x, ENNReal.ofReal (‖Z x-1‖^p) ∂μ)≤
      ENNReal.ofReal ((2:ℝ)^(p-1)*Real.sqrt ((2:ℝ)^(2*p)*(A+B))*
        Real.sqrt (Real.sqrt P*Real.sqrt Q)*s^p)+
        ENNReal.ofReal ((2:ℝ)^(p-1))*ENNReal.ofReal ((2:ℝ)^p)*ENNReal.ofReal (K*s^p) := by
  let U (x : Ω) := |u x|
  let a (x : Ω) := U x+E x
  have hUmeas : Measurable U := continuous_abs.measurable.comp hu
  have hA₀ : 0≤(2:ℝ)^(2*p)*(A+B) := by positivity
  have hSum : (∫⁻ x, ENNReal.ofReal ((a x)^(2*p)) ∂μ)≤
      ENNReal.ofReal (((2:ℝ)^(2*p)*(A+B))*s^(2*p)) := by
    refine (lintegral_pow_add_ginibre_le μ U E hUmeas hE (fun _ ↦ abs_nonneg _) hE₀ (2*p)).trans ?_
    refine (mul_le_mul' le_rfl (add_le_add hU hV)).trans_eq ?_
    rw [← ENNReal.ofReal_add (mul_nonneg hA (pow_nonneg hs _)) (mul_nonneg hB (pow_nonneg hs _)),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hTilt : (∫⁻ x, ENNReal.ofReal (Real.exp ((2*(p:ℝ))*a x)) ∂μ)≤
      ENNReal.ofReal (Real.sqrt P*Real.sqrt Q) := by
    have he : 2*(2*(p:ℝ))=4*(p:ℝ) := by ring
    have hA := lintegral_exp_add_ginibre_le μ U E hUmeas hE (2*(p:ℝ))
    rw [he] at hA
    refine hA.trans ((mul_le_mul' (ENNReal.rpow_le_rpow hTu (by norm_num))
      (ENNReal.rpow_le_rpow hTe (by norm_num))).trans_eq ?_)
    rw [ENNReal.ofReal_rpow_of_nonneg hP (by norm_num),ENNReal.ofReal_rpow_of_nonneg hQ (by norm_num),
      ← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow,← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  have hEexp := lintegral_pow_ginibreDeterminant_error_of_phase_expansion_le μ Z u θ E hu hθ hE hE₀ p hp h
  dsimp only at hEexp
  rw [mul_add,← mul_assoc _ (ENNReal.ofReal ((2:ℝ)^p))] at hEexp
  refine hEexp.trans (add_le_add ?_ (mul_le_mul' le_rfl hWind))
  refine (mul_le_mul' le_rfl (mul_le_mul' (ENNReal.rpow_le_rpow hSum (by norm_num))
    (ENNReal.rpow_le_rpow hTilt (by norm_num)))).trans_eq ?_
  have he : Real.sqrt (s^(2*p))=s^p := by
    rw [Nat.mul_comm 2 p,pow_mul,Real.sqrt_sq (pow_nonneg hs _)]
  rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hA₀ (pow_nonneg hs _)) (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (by positivity : 0≤Real.sqrt P*Real.sqrt Q) (by norm_num),
    ← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow,Real.sqrt_mul hA₀,he,
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

end NHBandPoisson
