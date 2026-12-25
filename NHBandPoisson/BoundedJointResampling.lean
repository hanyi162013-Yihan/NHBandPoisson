module

public import NHBandPoisson.MeasureTotalVariationBoundedIntegral
public import NHBandPoisson.GaussianLipschitzExponentialMoment

/-! A joint test can be averaged over a fresh first coordinate when
the original law is close to a product and the test depends weakly
on that coordinate through its remaining argument. -/

@[expose] public noncomputable section

open MeasureTheory

namespace NHBandPoisson

theorem abs_integral_le_bound_of_forall_abs_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {f : X → ℝ} {B : ℝ}
    (h : ∀ x, |f x| ≤ B) : |∫ x, f x ∂μ| ≤ B := by
  rw [← Real.norm_eq_abs]
  simpa only [probReal_univ,mul_one] using
    norm_integral_le_of_norm_le_const (μ := μ) (C := B)
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact h x)

set_option maxHeartbeats 4500000 in
theorem abs_integral_joint_sub_average_le_of_resampling {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (X × Y)) [IsProbabilityMeasure P]
    (γ : Measure X) [IsProbabilityMeasure γ] (ν : Measure Y) [IsProbabilityMeasure ν]
    {G : (X × Y) × X → ℝ} {R : Y × X → ℝ} {e : X → ℝ}
    (hG : Measurable G) (hR : Measurable R) (he : Measurable e) {B : ℝ}
    (hGB : ∀ p, |G p| ≤ B) (hRB : ∀ p, |R p| ≤ B)
    (heB : ∀ x, 0 ≤ e x ∧ e x ≤ 2*B)
    (hErr : ∀ (p : X × Y) x, |G (p,x)-R (p.2,x)| ≤ e p.1) :
    |(∫ p, G (p,p.1)-(∫ x, G (p,x) ∂γ) ∂P)| ≤
      (2*B)*tvDist P (γ.prod ν)+2*(∫ x, e x ∂γ) := by
  let Q := γ.prod ν
  let A (p : X × Y) := ∫ x, G (p,x) ∂γ
  let A₀ (y : Y) := ∫ x, R (y,x) ∂γ
  let F (p : X × Y) := G (p,p.1)
  let F₀ (p : X × Y) := R (p.2,p.1)
  let D (p : X × Y) := F p-A p
  let D₀ (p : X × Y) := F₀ p-A₀ p.2
  have hA : Measurable A := hG.stronglyMeasurable.integral_prod_right'.measurable
  have hA₀ : Measurable A₀ := hR.stronglyMeasurable.integral_prod_right'.measurable
  have hF : Measurable F := hG.comp (measurable_id.prodMk measurable_fst)
  have hF₀ : Measurable F₀ := hR.comp (measurable_snd.prodMk measurable_fst)
  have hD : Measurable D := hF.sub hA
  have hD₀ : Measurable D₀ := hF₀.sub (hA₀.comp measurable_snd)
  have hAB (p : X × Y) : |A p| ≤ B := abs_integral_le_bound_of_forall_abs_le γ (fun x ↦ hGB (p,x))
  have hA₀B (y : Y) : |A₀ y| ≤ B := abs_integral_le_bound_of_forall_abs_le γ (fun x ↦ hRB (y,x))
  have hDB (p : X × Y) : |D p| ≤ 2*B :=
    (abs_sub _ _).trans ((add_le_add (hGB _) (hAB p)).trans_eq (by ring))
  have hD₀B (p : X × Y) : |D₀ p| ≤ 2*B :=
    (abs_sub _ _).trans ((add_le_add (hRB _) (hA₀B p.2)).trans_eq (by ring))
  have hE (p : X × Y) : |A p-A₀ p.2| ≤ e p.1 := by
    have hGp : Measurable (fun x ↦ G (p,x)) := hG.comp (measurable_const.prodMk measurable_id)
    have hRp : Measurable (fun x ↦ R (p.2,x)) := hR.comp (measurable_const.prodMk measurable_id)
    unfold A A₀
    rw [← integral_sub (integrable_of_measurable_abs_le hGp (fun x ↦ hGB (p,x)))
      (integrable_of_measurable_abs_le hRp (fun x ↦ hRB (p.2,x)))]
    exact abs_integral_le_bound_of_forall_abs_le γ (hErr p)
  have hErr' (p : X × Y) : ‖D p-D₀ p‖ ≤ 2*e p.1 := by
    rw [Real.norm_eq_abs,show D p-D₀ p = (F p-F₀ p)-(A p-A₀ p.2) by dsimp [D,D₀]; ring]
    exact (abs_sub _ _).trans ((add_le_add (hErr p p.1) (hE p)).trans_eq (by ring))
  have hFubini : (∫ p, D₀ p ∂Q) = 0 := by
    have hF₀I : Integrable F₀ Q := integrable_of_measurable_abs_le hF₀ (fun p ↦ hRB (p.2,p.1))
    have hA₀I : Integrable (fun p : X × Y ↦ A₀ p.2) Q :=
      integrable_of_measurable_abs_le (hA₀.comp measurable_snd) (fun p ↦ hA₀B p.2)
    change (∫ p, F₀ p-A₀ p.2 ∂Q) = 0
    rw [integral_sub hF₀I hA₀I,integral_prod_symm _ hF₀I,integral_prod_symm _ hA₀I]
    simp only [F₀,integral_const,probReal_univ,one_smul,A₀,sub_self]
  have hMap : Q.map Prod.fst = γ := by unfold Q; rw [Measure.map_fst_prod,measure_univ,one_smul]
  have heI : Integrable (e ∘ (Prod.fst : X × Y → X)) Q :=
    integrable_of_measurable_abs_le (he.comp measurable_fst) (fun p ↦ by
      rw [Function.comp_apply,abs_of_nonneg (heB p.1).1]
      exact (heB p.1).2)
  have hEq : (∫ p, 2*e p.1 ∂Q) = 2*(∫ x, e x ∂γ) := by
    rw [integral_const_mul,← integral_map measurable_fst.aemeasurable he.aestronglyMeasurable,hMap]
  have hQ : |(∫ p, D p ∂Q)-(∫ p, D₀ p ∂Q)| ≤ 2*(∫ x, e x ∂γ) := by
    rw [← integral_sub (integrable_of_measurable_abs_le hD hDB)
      (integrable_of_measurable_abs_le hD₀ hD₀B),← Real.norm_eq_abs,← hEq]
    exact norm_integral_le_of_norm_le (heI.const_mul 2) (ae_of_all _ hErr')
  rw [hFubini,sub_zero] at hQ
  change |∫ p, D p ∂P| ≤ _
  have hTV := abs_integral_sub_le_mul_tvDist_of_bound P Q hD hDB
  calc
    _ = |((∫ p, D p ∂P)-(∫ p, D p ∂Q))+(∫ p, D p ∂Q)| := by
      congr 1
      ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add hTV hQ)

end NHBandPoisson
