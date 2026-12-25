module

public import NHBandPoisson.PathLocalMinors
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Width-independent relative derivatives of the local determinants. -/

@[expose] public section

open scoped BigOperators Topology

namespace NHBandPoisson

theorem differentiableAt_maskedReferenceLocalMinor (J E : Finset (Fin 3)) (hJ : J.Nonempty)
    (x y u v β q t : ℝ) :
    DifferentiableAt ℝ (fun s : ℝ ↦ maskedReferenceLocalMinor J (x+u*s) (y+v*s) β q E) t := by
  have hN (j : Fin 3) : DifferentiableAt ℝ
      (fun s : ℝ ↦ maskedShareNumerator J (x+u*s) (y+v*s) j) t := by
    unfold maskedShareNumerator shareNumerator
    split_ifs <;> fun_prop
  have hR (j : Fin 3) : DifferentiableAt ℝ
      (fun s : ℝ ↦ shareRootRatio (x+u*s) (y+v*s) j) t := by
    unfold shareRootRatio
    split_ifs <;> fun_prop
  have hS (j : Fin 3) : DifferentiableAt ℝ
      (fun s : ℝ ↦ maskedLocalShare J (x+u*s) (y+v*s) j) t := by
    unfold maskedLocalShare
    exact (hN j).div (DifferentiableAt.fun_sum fun i _ ↦ hN i)
      (maskedShareDenominator_pos J hJ _ _).ne'
  have hSum (P : Finset (Fin 3)) : DifferentiableAt ℝ
      (fun s : ℝ ↦ ∑ j ∈ P, maskedLocalShare J (x+u*s) (y+v*s) j) t :=
    DifferentiableAt.fun_sum fun j _ ↦ hS j
  unfold maskedReferenceLocalMinor
  exact (DifferentiableAt.fun_finsetProd fun j _ ↦ hR j).mul
    ((hSum Eᶜ).add (((differentiableAt_const (β*q)).mul (hS 1)).mul (hSum E)))

theorem abs_log_maskedReferenceLocalMinor_sub_le
    (J E : Finset (Fin 3)) (hJ : 1 ∈ J) (hE : 1 ∉ E) (x y x' y' β q : ℝ)
    (hβ : 0 ≤ β) (hq : 0 ≤ q) :
    |Real.log (maskedReferenceLocalMinor J x y β q E) -
      Real.log (maskedReferenceLocalMinor J x' y' β q E)| ≤ 7*(|x-x'|+|y-y'|) := by
  let f := maskedReferenceLocalMinor J x y β q E
  let g := maskedReferenceLocalMinor J x' y' β q E
  have hf : 0 < f := maskedReferenceLocalMinor_pos J hJ x y hβ hq hE
  have hg : 0 < g := maskedReferenceLocalMinor_pos J hJ x' y' hβ hq hE
  have H₁ := Real.log_le_log hf (maskedReferenceLocalMinor_le J ⟨1,hJ⟩ x y x' y' hβ hq E)
  have H₂ := Real.log_le_log hg (maskedReferenceLocalMinor_le J ⟨1,hJ⟩ x' y' x y hβ hq E)
  rw [Real.log_mul (Real.exp_ne_zero _) hg.ne',Real.log_exp] at H₁
  rw [Real.log_mul (Real.exp_ne_zero _) hf.ne',Real.log_exp,abs_sub_comm x' x,abs_sub_comm y' y] at H₂
  exact abs_sub_le_iff.mpr ⟨by linarith only [H₁],by linarith only [H₂]⟩

/-- Even an atypical row has a bounded relative derivative along the
common shift, including after multiplying by a zero marked occupancy. -/
theorem abs_deriv_maskedReferenceLocalMinor_le
    (J E : Finset (Fin 3)) (hJ : 1 ∈ J) (hE : 1 ∉ E)
    (x y u v β q : ℝ) (hβ : 0 ≤ β) (hq : 0 ≤ q) :
    |deriv (fun s : ℝ ↦ maskedReferenceLocalMinor J (x+u*s) (y+v*s) β q E) 0| ≤
      7*(|u|+|v|)*maskedReferenceLocalMinor J x y β q E := by
  let f (s : ℝ) := maskedReferenceLocalMinor J (x+u*s) (y+v*s) β q E
  have hf : 0 < f 0 := maskedReferenceLocalMinor_pos J hJ _ _ hβ hq hE
  have hfd : DifferentiableAt ℝ f 0 := differentiableAt_maskedReferenceLocalMinor J E ⟨1,hJ⟩ _ _ _ _ _ _ _
  have hLog := hfd.hasDerivAt.log hf.ne'
  have hC : 0 ≤ 7*(|u|+|v|) := by positivity
  have hBound := norm_deriv_le_of_lip' (f := fun s : ℝ ↦ Real.log (f s)) (x₀ := 0) hC
    (Filter.Eventually.of_forall (fun t ↦ by
      rw [Real.norm_eq_abs,Real.norm_eq_abs,sub_zero]
      have h := abs_log_maskedReferenceLocalMinor_sub_le J E hJ hE
        (x+u*t) (y+v*t) (x+u*0) (y+v*0) β q hβ hq
      change |Real.log (f t) - Real.log (f 0)| ≤ _
      refine h.trans_eq ?_
      rw [show x+u*t-(x+u*0)=u*t by ring,show y+v*t-(y+v*0)=v*t by ring,abs_mul,abs_mul]
      ring))
  rw [hLog.deriv,Real.norm_eq_abs,abs_div,abs_of_nonneg hf.le,div_le_iff₀ hf] at hBound
  simpa only [f,mul_zero,add_zero] using hBound

end NHBandPoisson
