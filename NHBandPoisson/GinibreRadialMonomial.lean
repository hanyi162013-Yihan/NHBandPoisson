module

public import NHBandPoisson.GinibreRadialTranslation

/-! Uniform translation and moment bounds for the monomials in the radial insertion. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal BigOperators Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {k p : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ

/-- A product of at most `p` entries. Unused slots contribute the factor one. -/
def ginibreRadialMonomial (a : Fin p → Option (F × F)) (A : M) : ℂ :=
  ∏ i, (a i).elim 1 (fun j ↦ A j.1 j.2)

theorem differentiable_ginibreRadialMonomial (a : Fin p → Option (F × F)) :
    Differentiable ℂ (ginibreRadialMonomial a) := by
  have hEntry (i : Fin p) : Differentiable ℂ (fun A : M ↦ (a i).elim 1 (fun j ↦ A j.1 j.2)) := by
    rcases h : a i with _ | ⟨r,c⟩
    · simpa only [h,Option.elim_none] using differentiable_const (c := (1:ℂ)) (E := M)
    · simp only [Option.elim_some]
      exact (differentiable_apply (𝕜 := ℂ) (F' := fun _ : F ↦ ℂ) c).comp
        (show Differentiable ℂ (fun A : M ↦ A r) from differentiable_apply r)
  have hProd (s : Finset (Fin p)) :
      Differentiable ℂ (fun A : M ↦ ∏ i ∈ s, (a i).elim 1 (fun j ↦ A j.1 j.2)) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using differentiable_const (c := (1:ℂ))
    | insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact (hEntry i).fun_mul ih
  exact hProd Finset.univ

theorem norm_ginibreRadialMonomial_le (a : Fin p → Option (F × F)) (A : M) :
    ‖ginibreRadialMonomial a A‖ ≤ (1+‖A‖)^p := by
  unfold ginibreRadialMonomial
  rw [norm_prod]
  have hNN (i : Fin p) (_ : i ∈ Finset.univ) :
      0 ≤ ‖(a i).elim 1 (fun j ↦ A j.1 j.2)‖ := norm_nonneg _
  have hTerm (i : Fin p) (_ : i ∈ Finset.univ) :
      ‖(a i).elim 1 (fun j ↦ A j.1 j.2)‖ ≤ 1+‖A‖ := by
    rcases h : a i with _ | ⟨r,c⟩
    · simp [norm_nonneg]
    · simp only [Option.elim_some]
      exact (Matrix.norm_entry_le_entrywise_sup_norm A).trans (by linarith)
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
    Finset.prod_le_prod₀ hNN hTerm

theorem norm_integral_ginibreWishart_shifted_monomial_le (W : ℕ) (hk : 0 < k)
    (hkw : k ≤ W) (hp : 2*p ≤ W) (a : Fin p → Option (F × F)) (Ξ : M)
    {c : ℝ} (hΞ : ‖Ξ‖ ≤ c) :
    ‖∫ A, ginibreRadialMonomial a (A-Ξ) ∂ginibreScaledWishartLaw (W:ℝ) W k‖ ≤
      (1+c)^p*Real.exp (2*(k:ℝ)*(p:ℝ)) := by
  let μ := ginibreScaledWishartLaw (W:ℝ) W k
  have hc : 0 ≤ c := (norm_nonneg _).trans hΞ
  let g (A : M) := ENNReal.ofReal ((1+‖A‖)^p)
  have hg' : Continuous (fun A : M ↦ (1+‖A‖)^p) := (continuous_const.add continuous_norm).pow p
  have hg : Measurable g := hg'.measurable.ennreal_ofReal
  have hp₁ (A : M) : 1+‖A-Ξ‖ ≤ (1+c)*(1+‖A‖) := by
    have h := (norm_sub_le A Ξ).trans (add_le_add le_rfl hΞ)
    nlinarith only [h,mul_nonneg hc (norm_nonneg A)]
  have hb (A : M) : ENNReal.ofReal ‖ginibreRadialMonomial a (A-Ξ)‖ ≤
      ENNReal.ofReal ((1+c)^p)*g A := by
    unfold g
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal ((norm_ginibreRadialMonomial_le a _).trans
      (by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (hp₁ A) p))
  have hInt := (lintegral_mono (μ:=μ) hb).trans_eq (lintegral_const_mul _ hg)
  have h := hInt.trans (mul_le_mul_right
    (lintegral_ginibreScaledWishartLaw_one_add_norm_pow_le hk hkw p hp) _)
  refine (norm_integral_le_lintegral_norm _).trans ?_
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) h
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity : 0 ≤ (1+c)^p),
    ENNReal.toReal_ofReal (Real.exp_nonneg _)] using h'

end NHBandPoisson
