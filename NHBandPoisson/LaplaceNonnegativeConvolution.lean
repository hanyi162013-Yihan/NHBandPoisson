module

public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! The nonnegative Laplace integral factors over convolution. -/

@[expose] public noncomputable section

open Function MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

def realLaplaceWeight (u x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-u*x))

theorem measurable_realLaplaceWeight (u : ℝ) : Measurable (realLaplaceWeight u) :=
  (Real.continuous_exp.measurable.comp (measurable_id.const_mul (-u))).ennreal_ofReal

theorem realLaplaceWeight_add (u x y : ℝ) :
    realLaplaceWeight u (x+y) = realLaplaceWeight u x*realLaplaceWeight u y := by
  unfold realLaplaceWeight
  rw [mul_add,Real.exp_add,ENNReal.ofReal_mul (Real.exp_pos _).le]

def nonnegativeRealConvolution (μ : Measure ℝ) (f g : ℝ → ℝ≥0∞) (x : ℝ) : ℝ≥0∞ :=
  ∫⁻ y, f y*g (x-y) ∂μ

theorem measurable_nonnegativeRealConvolution {μ : Measure ℝ} [SFinite μ] {f g : ℝ → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (nonnegativeRealConvolution μ f g) := by
  apply Measurable.lintegral_prod_right
  exact (hf.comp measurable_snd).mul (hg.comp (measurable_fst.sub measurable_snd))

theorem lintegral_realLaplaceWeight_mul_nonnegativeRealConvolution
    (μ : Measure ℝ) [SFinite μ] {f g : ℝ → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (u : ℝ) :
    (∫⁻ z, realLaplaceWeight u z*nonnegativeRealConvolution μ f g z) =
      (∫⁻ x, realLaplaceWeight u x*f x ∂μ)*(∫⁻ y, realLaplaceWeight u y*g y) := by
  let E := realLaplaceWeight u
  have hE := measurable_realLaplaceWeight u
  have hF (z : ℝ) : Measurable (fun x ↦ f x*g (z-x)) :=
    hf.mul (hg.comp (measurable_const.sub measurable_id))
  have hProd : Measurable (uncurry (fun z x ↦ E z*(f x*g (z-x)))) :=
    (hE.comp measurable_fst).mul ((hf.comp measurable_snd).mul (hg.comp (measurable_fst.sub measurable_snd)))
  have hInner (x : ℝ) :
      (∫⁻ z, E z*(f x*g (z-x))) = E x*f x*(∫⁻ y, E y*g y) := by
    calc
      _ = ∫⁻ y, E (x+y)*(f x*g (x+y-x)) :=
        (lintegral_add_left_eq_self (μ:=volume) (fun z ↦ E z*(f x*g (z-x))) x).symm
      _ = ∫⁻ y, (E x*f x)*(E y*g y) := by
        apply lintegral_congr
        intro y
        rw [add_sub_cancel_left,show E (x+y) = E x*E y from realLaplaceWeight_add u x y]
        ac_rfl
      _ = _ := lintegral_const_mul _ (hE.mul hg)
  calc
    _ = ∫⁻ z, ∫⁻ x, E z*(f x*g (z-x)) ∂μ := by
      apply lintegral_congr
      intro z
      exact (lintegral_const_mul _ (hF z)).symm
    _ = ∫⁻ x, (∫⁻ z, E z*(f x*g (z-x))) ∂μ := lintegral_lintegral_swap hProd.aemeasurable
    _ = ∫⁻ x, E x*f x*(∫⁻ y, E y*g y) ∂μ := lintegral_congr hInner
    _ = _ := lintegral_mul_const _ (hE.mul hf)

end NHBandPoisson
