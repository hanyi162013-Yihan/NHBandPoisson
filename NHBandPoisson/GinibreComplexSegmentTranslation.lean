module

public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Translating a complex integral along a finite real segment leaves only boundary terms. -/

@[expose] public noncomputable section

open MeasureTheory Set intervalIntegral
open scoped Interval

namespace NHBandPoisson

variable (f : ℂ → ℂ) (hf : Differentiable ℂ f)

include hf

private theorem ginibre_entire_segment_integral
    (F : ℂ → ℂ) (hF : ∀ x, HasDerivAt F (f x) x) (a b : ℝ) (z v : ℂ) :
    (∫ x in a..b, f (z+(x:ℂ)*v)*v) = F (z+(b:ℂ)*v)-F (z+(a:ℂ)*v) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x _
    have hInner : HasDerivAt (fun s : ℝ ↦ z+(s:ℂ)*v) v x := by
      have h := (Complex.ofRealCLM.hasDerivAt (x:=x)).mul_const v
      simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one,one_mul] using h.const_add z
    exact (hF _).comp x hInner
  · exact (hf.continuous.comp
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).mul continuous_const
      |>.intervalIntegrable _ _

/-- Exact boundary identity for a complex displacement of a real segment. -/
theorem integral_ginibreComplexSegment_translate_sub (a b : ℝ) (e : ℂ) :
    (∫ x in a..b, f ((x:ℂ)+e))-(∫ x in a..b, f (x:ℂ)) =
      e*(∫ s in (0:ℝ)..1, (f ((b:ℂ)+(s:ℂ)*e)-f ((a:ℂ)+(s:ℂ)*e))) := by
  obtain ⟨F,hF₀⟩ := hf.isExactOn_univ
  have hF (x : ℂ) : HasDerivAt F (f x) x := hF₀ x (mem_univ _)
  have hRe (z : ℂ) : (∫ x in a..b, f ((x:ℂ)+z)) = F ((b:ℂ)+z)-F ((a:ℂ)+z) := by
    simpa only [mul_one,add_comm] using ginibre_entire_segment_integral f hf F hF a b z 1
  have hIm (z : ℂ) : e*(∫ s in (0:ℝ)..1, f (z+(s:ℂ)*e)) = F (z+e)-F z := by
    have h := ginibre_entire_segment_integral f hf F hF 0 1 z e
    rw [intervalIntegral.integral_mul_const] at h
    simpa only [Complex.ofReal_zero,Complex.ofReal_one,zero_mul,one_mul,mul_zero,mul_one,
      add_zero,mul_comm] using h
  have hI (z : ℂ) : IntervalIntegrable (fun s : ℝ ↦ f (z+(s:ℂ)*e)) volume 0 1 :=
    (hf.continuous.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).intervalIntegrable _ _
  have hR₀ : (∫ x in a..b, f (x:ℂ)) = F (b:ℂ)-F (a:ℂ) := by
    simpa only [add_zero] using hRe 0
  rw [hRe e,hR₀,intervalIntegral.integral_sub (hI _) (hI _),mul_sub,hIm,hIm]
  abel

/-- Bound the shifted segment error from the two endpoint strips. -/
theorem norm_integral_ginibreComplexSegment_translate_sub_le (a b : ℝ) (e : ℂ)
    {Cₐ Cᵦ : ℝ}
    (hₐ : ∀ s ∈ Icc (0:ℝ) 1, ‖f ((a:ℂ)+(s:ℂ)*e)‖ ≤ Cₐ)
    (hᵦ : ∀ s ∈ Icc (0:ℝ) 1, ‖f ((b:ℂ)+(s:ℂ)*e)‖ ≤ Cᵦ) :
    ‖(∫ x in a..b, f ((x:ℂ)+e))-(∫ x in a..b, f (x:ℂ))‖ ≤ ‖e‖*(Cₐ+Cᵦ) := by
  rw [integral_ginibreComplexSegment_translate_sub f hf a b e,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have h (s : ℝ) (hs : s ∈ Ι (0:ℝ) 1) :
      ‖f ((b:ℂ)+(s:ℂ)*e)-f ((a:ℂ)+(s:ℂ)*e)‖ ≤ Cₐ+Cᵦ := by
    have hs' : s ∈ Icc (0:ℝ) 1 := by
      rw [Set.uIoc_of_le zero_le_one] at hs
      exact Ioc_subset_Icc_self hs
    exact (norm_sub_le _ _).trans (by simpa only [add_comm] using add_le_add (hᵦ s hs') (hₐ s hs'))
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const h

end NHBandPoisson
