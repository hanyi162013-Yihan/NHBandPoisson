module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Tactic

/-! Removing a Schur pin energy cutoff after a strict Gaussian reserve.
The outer frame law and its integrable majorant may both vary. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

private theorem lintegral_planar_gaussian (a : ℝ) (ha : 0<a) :
    (∫⁻ z : ℂ, ENNReal.ofReal (Real.exp (-a*‖z‖^2)))=ENNReal.ofReal (Real.pi/a) := by
  let e := Complex.measurableEquivRealProd.symm
  have he : MeasurePreserving e := Complex.volume_preserving_equiv_real_prod.symm
  rw [← he.lintegral_comp_emb e.measurableEmbedding]
  let g (x : ℝ) := ENNReal.ofReal (Real.exp (-a*x^2))
  have hg : Measurable g := by dsimp only [g]; fun_prop
  have h (x : ℝ×ℝ) : ENNReal.ofReal (Real.exp (-a*‖e x‖^2))=g x.1*g x.2 := by
    have hnorm : ‖e x‖^2=x.1^2+x.2^2 := by
      rw [Complex.sq_norm,Complex.normSq_apply]
      change x.1*x.1+x.2*x.2=x.1^2+x.2^2
      ring
    rw [hnorm,mul_add,Real.exp_add,ENNReal.ofReal_mul (Real.exp_nonneg _)]
  change (∫⁻ x : ℝ×ℝ, ENNReal.ofReal (Real.exp (-a*‖e x‖^2))) = _
  simp_rw [h]
  rw [Measure.volume_eq_prod,lintegral_prod_mul hg.aemeasurable hg.aemeasurable]
  have hReal : (∫⁻ x, g x)=ENNReal.ofReal (Real.sqrt (Real.pi/a)) := by
    dsimp only [g]
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq ha)
      (.of_forall fun _ ↦ Real.exp_nonneg _),integral_gaussian]
  rw [hReal,← ENNReal.ofReal_mul (Real.sqrt_nonneg _),← pow_two,Real.sq_sqrt (by positivity)]

theorem setLIntegral_crossoverSchurPinTail_le
    {a K R : ℝ} (ha : 0<a) (hK : 0≤K) (F : ℂ → ℝ)
    (hF : ∀ u, F u≤K*Real.exp (a*‖u‖^2/2)) :
    (∫⁻ u in {u : ℂ | R < a*‖u‖^2},
      ENNReal.ofReal ((a/Real.pi)*Real.exp (-a*‖u‖^2)*F u)) ≤
      ENNReal.ofReal (4*K*Real.exp (-R/4)) := by
  let E := {u : ℂ | R < a*‖u‖^2}
  let C := (a/Real.pi)*K*Real.exp (-R/4)
  have hC : 0≤C := by dsimp only [C]; positivity
  have hE : MeasurableSet E := by
    dsimp only [E]
    exact measurableSet_lt measurable_const (by fun_prop)
  have hpoint (u : ℂ) (hu : u∈E) :
      (a/Real.pi)*Real.exp (-a*‖u‖^2)*F u ≤ C*Real.exp (-(a/4)*‖u‖^2) := by
    have hu' : R < a*‖u‖^2 := hu
    calc
      _ ≤ (a/Real.pi)*Real.exp (-a*‖u‖^2)*(K*Real.exp (a*‖u‖^2/2)) :=
        mul_le_mul_of_nonneg_left (hF u) (by positivity)
      _ = ((a/Real.pi)*K)*Real.exp (-(a*‖u‖^2)/2) := by
        rw [show -(a*‖u‖^2)/2= -a*‖u‖^2+a*‖u‖^2/2 by ring,Real.exp_add]
        ring
      _ ≤ ((a/Real.pi)*K)*Real.exp (-R/4-(a/4)*‖u‖^2) := by
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        linarith only [hu']
      _ = _ := by rw [sub_eq_add_neg,Real.exp_add]; dsimp only [C]; ring
  have h : (∫⁻ u in E, ENNReal.ofReal ((a/Real.pi)*Real.exp (-a*‖u‖^2)*F u)) ≤
      ∫⁻ u, ENNReal.ofReal (C*Real.exp (-(a/4)*‖u‖^2)) :=
    (lintegral_mono_ae (by
      filter_upwards [ae_restrict_mem hE] with u hu
      exact ENNReal.ofReal_le_ofReal (hpoint u hu))).trans
        (lintegral_mono' Measure.restrict_le_self le_rfl)
  apply h.trans_eq
  simp_rw [ENNReal.ofReal_mul hC]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_planar_gaussian _ (by positivity),
    ← ENNReal.ofReal_mul hC]
  congr 1
  dsimp only [C]
  field_simp [ha.ne',Real.pi_ne_zero]

theorem lintegral_crossoverSchurPinTail_over_frames_le
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (a K : X → ℝ) (F : X → ℂ → ℝ) (R : ℝ)
    (ha : ∀ᵐ x ∂μ, 0<a x) (hK : ∀ x, 0≤K x)
    (hF : ∀ᵐ x ∂μ, ∀ u, F x u≤K x*Real.exp (a x*‖u‖^2/2)) :
    (∫⁻ x, (∫⁻ u in {u : ℂ | R < a x*‖u‖^2},
      ENNReal.ofReal ((a x/Real.pi)*Real.exp (-a x*‖u‖^2)*F x u)) ∂μ) ≤
      ENNReal.ofReal (4*Real.exp (-R/4))*(∫⁻ x, ENNReal.ofReal (K x) ∂μ) := by
  have h : (∫⁻ x, (∫⁻ u in {u : ℂ | R < a x*‖u‖^2},
      ENNReal.ofReal ((a x/Real.pi)*Real.exp (-a x*‖u‖^2)*F x u)) ∂μ) ≤
      ∫⁻ x, ENNReal.ofReal (4*Real.exp (-R/4))*ENNReal.ofReal (K x) ∂μ := by
    apply lintegral_mono_ae
    filter_upwards [ha,hF] with x hx hf
    apply (setLIntegral_crossoverSchurPinTail_le hx (hK x) (F x) hf).trans_eq
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  apply h.trans_eq
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- A bound on the residual energy linear in the Gaussian energy
is enough to remove the pin cutoff. The frame envelope includes the
extensive determinant and can be integrated under the true frame law. -/
theorem lintegral_crossoverSchurPinTail_of_residual_energy
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (a K : X → ℝ) (F E : X → ℂ → ℝ)
    (R : ℝ) {θ b c : ℝ} (hθ : 0≤θ) (hReserve : θ*c≤1/2)
    (ha : ∀ᵐ x ∂μ, 0<a x) (hK : ∀ x, 0≤K x)
    (hF : ∀ᵐ x ∂μ, ∀ u, F x u≤K x*Real.exp (θ*E x u))
    (hE : ∀ᵐ x ∂μ, ∀ u, E x u≤b+c*(a x*‖u‖^2)) :
    (∫⁻ x, (∫⁻ u in {u : ℂ | R < a x*‖u‖^2},
      ENNReal.ofReal ((a x/Real.pi)*Real.exp (-a x*‖u‖^2)*F x u)) ∂μ) ≤
      ENNReal.ofReal (4*Real.exp (θ*b-R/4))*(∫⁻ x, ENNReal.ofReal (K x) ∂μ) := by
  let L (x : X) := Real.exp (θ*b)*K x
  have hL (x : X) : 0≤L x := mul_nonneg (Real.exp_nonneg _) (hK x)
  have hf : ∀ᵐ x ∂μ, ∀ u, F x u≤L x*Real.exp (a x*‖u‖^2/2) := by
    filter_upwards [ha,hF,hE] with x hx hf he
    intro u
    have h := mul_le_mul_of_nonneg_left (he u) hθ
    have hh := mul_le_mul_of_nonneg_right hReserve
      (mul_nonneg hx.le (sq_nonneg ‖u‖))
    have hexp : θ*E x u≤θ*b+a x*‖u‖^2/2 := by nlinarith only [h,hh]
    apply (hf u).trans
    apply (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (hK x)).trans_eq
    rw [Real.exp_add]
    dsimp only [L]
    ring
  apply (lintegral_crossoverSchurPinTail_over_frames_le μ a L F R ha hL hf).trans_eq
  simp_rw [L,ENNReal.ofReal_mul (Real.exp_nonneg _)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [sub_eq_add_neg,Real.exp_add]
  ring

end NHBandPoisson
