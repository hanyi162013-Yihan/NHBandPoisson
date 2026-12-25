module

public import NHBandPoisson.MeasureTotalVariationBoundedIntegral
public import Mathlib.MeasureTheory.Integral.Prod

/-! A bounded observable of both variables can be tested against a
centered first-coordinate function if replacing its first coordinate
changes the observable by a small amount under the product law. -/

@[expose] public noncomputable section

open MeasureTheory

namespace NHBandPoisson

private theorem boundedResamplingIntegrable {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsFiniteMeasure μ] {f : Z → ℝ} {K : ℝ}
    (hf : Measurable f) (hK : ∀ x, |f x| ≤ K) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable K (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hK x)

set_option maxHeartbeats 3000000 in
theorem abs_integral_mul_sub_product_le_of_resampling {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (X × Y)) [IsProbabilityMeasure P]
    (γ : Measure X) [IsProbabilityMeasure γ] (ν : Measure Y) [IsProbabilityMeasure ν]
    {F : X × Y → ℝ} {R : Y → ℝ} {g e : X → ℝ}
    (hF : Measurable F) (hR : Measurable R) (hg : Measurable g) (he : Measurable e)
    {B C : ℝ} (hB : 0 ≤ B) (_hC : 0 ≤ C)
    (hFB : ∀ p, |F p| ≤ B) (hRB : ∀ y, |R y| ≤ B) (hgB : ∀ x, |g x| ≤ C)
    (heB : ∀ x, 0 ≤ e x ∧ e x ≤ 2*B) (hErr : ∀ p, |F p-R p.2| ≤ e p.1) :
    |(∫ p, F p*g p.1 ∂P)-(∫ p, F p ∂P)*(∫ x, g x ∂γ)| ≤
      (2*B*C)*tvDist P (γ.prod ν)+(2*C)*(∫ x, e x ∂γ) := by
  let Q := γ.prod ν
  let a := ∫ x, g x ∂γ
  let G (x : X) := g x-a
  let A (p : X × Y) := F p*G p.1
  let D (p : X × Y) := R p.2*G p.1
  have hAB : |a| ≤ C := by
    rw [← Real.norm_eq_abs]
    have h := norm_integral_le_of_norm_le_const (μ := γ) (f := g) (C := C) (ae_of_all _
      fun x ↦ by rw [Real.norm_eq_abs]; exact hgB x)
    simpa only [probReal_univ,mul_one] using h
  have hGB (x : X) : |G x| ≤ 2*C := (abs_sub _ _).trans
    ((add_le_add (hgB x) hAB).trans_eq (by ring))
  have hG := hg.sub_const a
  have hA : Measurable A := hF.mul (hG.comp measurable_fst)
  have hAM (p : X × Y) : |A p| ≤ 2*B*C := by
    unfold A
    rw [abs_mul]
    exact (mul_le_mul (hFB p) (hGB p.1) (abs_nonneg _) hB).trans_eq (by ring)
  have hD : Measurable D := (hR.comp measurable_snd).mul (hG.comp measurable_fst)
  have hDM (p : X × Y) : |D p| ≤ 2*B*C := by
    unfold D
    rw [abs_mul]
    exact (mul_le_mul (hRB p.2) (hGB p.1) (abs_nonneg _) hB).trans_eq (by ring)
  have hCenter : (∫ x, G x ∂γ) = 0 := by
    have hgI : Integrable g γ := boundedResamplingIntegrable γ hg hgB
    have hConst : Integrable (fun _ : X ↦ a) γ := integrable_const _
    have h : (∫ x, G x ∂γ) = (∫ x, g x ∂γ)-(∫ _x, a ∂γ) := integral_sub hgI hConst
    rw [h,integral_const,probReal_univ,one_smul]
    exact sub_self _
  have hProd : (∫ p, D p ∂Q) = 0 := by
    have hEq (p : X × Y) : D p = G p.1*R p.2 := mul_comm _ _
    simp_rw [hEq]
    rw [integral_prod_mul (μ := γ) (ν := ν) G R,hCenter,zero_mul]
  have hE : Q.map Prod.fst = γ := by unfold Q; rw [Measure.map_fst_prod,measure_univ,one_smul]
  have hEI : Integrable (fun p : X × Y ↦ e p.1) Q :=
    (integrable_map_measure he.aestronglyMeasurable measurable_fst.aemeasurable).mp (hE.symm ▸
      boundedResamplingIntegrable γ he (fun x ↦ by rw [abs_of_nonneg (heB x).1]; exact (heB x).2))
  have hEb : |(∫ p, A p ∂Q)-(∫ p, D p ∂Q)| ≤ (2*C)*(∫ x, e x ∂γ) := by
    rw [← integral_sub (boundedResamplingIntegrable Q hA hAM) (boundedResamplingIntegrable Q hD hDM),← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hEI.const_mul (2*C)) (ae_of_all _ fun p ↦ ?_)).trans_eq ?_
    · change ‖A p-D p‖ ≤ (2*C)*e p.1
      rw [Real.norm_eq_abs,show A p-D p = (F p-R p.2)*G p.1 by dsimp [A,D]; ring,abs_mul]
      exact (mul_le_mul (hErr p) (hGB p.1) (abs_nonneg _) (heB p.1).1).trans_eq (by ring)
    · change (∫ p, (2*C)*e p.1 ∂Q) = _
      rw [integral_const_mul,← integral_map measurable_fst.aemeasurable he.aestronglyMeasurable,hE]
  have hP : (∫ p, A p ∂P) = (∫ p, F p*g p.1 ∂P)-(∫ p, F p ∂P)*a := by
    have hFG : Measurable (fun p : X × Y ↦ F p*g p.1) := hF.mul (hg.comp measurable_fst)
    have hAB' : ∀ p : X × Y, |F p*g p.1| ≤ B*C := by
      intro p
      rw [abs_mul]
      exact mul_le_mul (hFB p) (hgB _) (abs_nonneg _) hB
    have hEq (p : X × Y) : A p = F p*g p.1-a*F p := by dsimp [A,G]; ring
    simp_rw [hEq]
    rw [integral_sub (boundedResamplingIntegrable P hFG hAB') ((boundedResamplingIntegrable P hF hFB).const_mul _),integral_const_mul,mul_comm a]
  rw [hProd,sub_zero] at hEb
  rw [← hP]
  have h := abs_integral_sub_le_mul_tvDist_of_bound P Q hA hAM
  calc
    _ = |((∫ x, A x ∂P)-(∫ x, A x ∂Q))+(∫ x, A x ∂Q)| := by
      congr 1
      ring
    _ ≤ |(∫ x, A x ∂P)-(∫ x, A x ∂Q)|+|(∫ x, A x ∂Q)| := abs_add_le _ _
    _ ≤ _ := add_le_add h hEb

end NHBandPoisson
