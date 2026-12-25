module

public import NHBandPoisson.RegularFiberArea
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! The weighted area formula for a square constraint solved in its pivot
coordinates. Its Jacobian divides the chart determinant by the pivot determinant. -/

@[expose] public section

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal Topology

namespace NHBandPoisson

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem implicit_pivot_comp_eq_neg
    {F : E × E → E} {p : E → E} {x : E}
    {D : E × E →L[ℝ] E} {P : E →L[ℝ] E}
    (hF : HasFDerivAt F D (x,p x)) (hp : HasFDerivAt p P x)
    (hzero : ∀ᶠ y in 𝓝 x, F (y,p y) = 0) :
    (D.comp (ContinuousLinearMap.inr ℝ E E)).comp P =
      -D.comp (ContinuousLinearMap.inl ℝ E E) := by
  have hg := (hasFDerivAt_id (𝕜 := ℝ) x).prodMk hp
  have h := hF.comp x hg
  have hc : HasFDerivAt (F ∘ fun y ↦ (id y,p y)) (0 : E →L[ℝ] E) x :=
    (hasFDerivAt_const (𝕜 := ℝ) (0 : E) x).congr_of_eventuallyEq hzero
  have he := h.unique hc
  apply ContinuousLinearMap.ext
  intro y
  have hz : D (y,P y) = 0 := DFunLike.congr_fun he y
  change D (0,P y) = -D (y,0)
  have hadd : D (y,0) + D (0,P y) = 0 := by
    rw [← map_add]
    simpa only [Prod.mk_add_mk,add_zero,zero_add] using hz
  exact eq_neg_of_add_eq_zero_right hadd

theorem abs_det_implicit_pivot
    {F : E × E → E} {p : E → E} {x : E}
    {D : E × E →L[ℝ] E} {P : E →L[ℝ] E}
    (hF : HasFDerivAt F D (x,p x)) (hp : HasFDerivAt p P x)
    (hzero : ∀ᶠ y in 𝓝 x, F (y,p y) = 0)
    (hPiv : (D.comp (ContinuousLinearMap.inr ℝ E E)).det ≠ 0) :
    |P.det| = |(D.comp (ContinuousLinearMap.inl ℝ E E)).det| /
      |(D.comp (ContinuousLinearMap.inr ℝ E E)).det| := by
  let U := D.comp (ContinuousLinearMap.inl ℝ E E)
  let V := D.comp (ContinuousLinearMap.inr ℝ E E)
  have h := congrArg (fun Q : E →L[ℝ] E ↦ |Q.det|) (implicit_pivot_comp_eq_neg hF hp hzero)
  change |LinearMap.det (V.toLinearMap.comp P.toLinearMap)| =
    |LinearMap.det (-U.toLinearMap)| at h
  rw [LinearMap.det_comp,abs_mul,← neg_one_smul ℝ U.toLinearMap,
    LinearMap.det_smul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] at h
  apply (eq_div_iff (abs_ne_zero.mpr hPiv)).2
  simpa only [mul_comm] using h

/-- On a measurable open-chart subset, integration over pivot entries counts
each chart solution with the absolute chart-to-pivot determinant ratio. -/
theorem implicit_pivot_fiber_area [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsAddHaarMeasure μ]
    {F : E × E → E} {p : E → E} {s : Set E}
    {D : E → E × E →L[ℝ] E} {P : E → E →L[ℝ] E}
    (hs : MeasurableSet s) (hF : ∀ x ∈ s, HasFDerivAt F (D x) (x,p x))
    (hp : ∀ x ∈ s, HasStrictFDerivAt p (P x) x)
    (hzero : ∀ x ∈ s, ∀ᶠ y in 𝓝 x, F (y,p y) = 0)
    (hChart : ∀ x ∈ s, ((D x).comp (ContinuousLinearMap.inl ℝ E E)).det ≠ 0)
    (hPiv : ∀ x ∈ s, ((D x).comp (ContinuousLinearMap.inr ℝ E E)).det ≠ 0)
    (g : E → ℝ≥0∞) (hg : Measurable g) :
    Measurable (fun w ↦ ∑' x : {x : E | x ∈ s ∧ p x = w}, g x) ∧
      (∫⁻ w, (∑' x : {x : E | x ∈ s ∧ p x = w}, g x) ∂μ) =
        ∫⁻ x in s, ENNReal.ofReal
          (|((D x).comp (ContinuousLinearMap.inl ℝ E E)).det| /
            |((D x).comp (ContinuousLinearMap.inr ℝ E E)).det|) * g x ∂μ := by
  have hdet (x : E) (hx : x ∈ s) :=
    abs_det_implicit_pivot (hF x hx) (hp x hx).hasFDerivAt (hzero x hx) (hPiv x hx)
  have hReg (x : E) (hx : x ∈ s) : (P x).det ≠ 0 := by
    apply abs_ne_zero.mp
    rw [hdet x hx]
    exact div_ne_zero (abs_ne_zero.mpr (hChart x hx)) (abs_ne_zero.mpr (hPiv x hx))
  obtain ⟨hmeas,harea⟩ := regular_fiber_area μ hs hp hReg g hg
  refine ⟨hmeas,harea.trans ?_⟩
  apply setLIntegral_congr_fun hs
  intro x hx
  simp only [hdet x hx]

end NHBandPoisson
