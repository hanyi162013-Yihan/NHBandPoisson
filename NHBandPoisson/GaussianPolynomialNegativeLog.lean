module

public import NHBandPoisson.GaussianLogNorm
public import NHBandPoisson.PolynomialNull

/-! The negative log of a nonzero polynomial of independent circular
Gaussian entries has a finite integral. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace NHBandPoisson

private theorem lintegral_negativeLogNorm_mvPolynomial_fin_lt_top {σ : ℝ≥0} (hσ : 0<σ)
    (n : ℕ) (p : MvPolynomial (Fin n) ℂ) (hp : p≠0) :
    (∫⁻ x, negativeLogNorm (MvPolynomial.eval x p) ∂Measure.pi (fun _ : Fin n ↦ circularGaussian σ))<⊤ := by
  classical
  induction n with
  | zero =>
    let e := MvPolynomial.isEmptyRingEquiv ℂ (Fin 0)
    have he (x : Fin 0 → ℂ) : MvPolynomial.eval x p=e p := by
      have h := e.symm_apply_apply p
      change e.symm (e p)=p at h
      rw [MvPolynomial.isEmptyRingEquiv_symm_apply] at h
      nth_rw 1 [← h]
      rw [MvPolynomial.eval_C]
    simp_rw [he,lintegral_const,measure_univ,mul_one]
    exact ENNReal.ofReal_lt_top
  | succ n ih =>
    let μ := circularGaussian σ
    let ν := Measure.pi (fun _ : Fin n ↦ μ)
    let T := Measure.pi (fun _ : Fin (n+1) ↦ μ)
    let q := MvPolynomial.finSuccEquiv ℂ n p
    have hq : q≠0 := fun h ↦ hp ((MvPolynomial.finSuccEquiv ℂ n).map_eq_zero_iff.mp h)
    have hLead : q.leadingCoeff≠0 := Polynomial.leadingCoeff_ne_zero.mpr hq
    let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ ℂ) 0
    have hE : MeasurePreserving E T (μ.prod ν) :=
      measurePreserving_piFinSuccAbove (fun _ ↦ μ) 0
    let F (x : Fin (n+1) → ℂ) := negativeLogNorm (MvPolynomial.eval x p)
    have hF : Measurable F := measurable_negativeLogNorm.comp p.continuous_eval.measurable
    have he (y : ℂ × (Fin n → ℂ)) : E.symm y=Fin.cons y.1 y.2 := by
      ext i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp [E,MeasurableEquiv.piFinSuccAbove_symm_apply]
      · simp [E,MeasurableEquiv.piFinSuccAbove_symm_apply]
    let H (x : Fin n → ℂ) := negativeLogNorm (MvPolynomial.eval x q.leadingCoeff)
    let C := (q.natDegree : ℝ≥0∞)*gaussianNegativeLogBound σ
    have hC : C<⊤ := ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top
    have hH : Measurable H := measurable_negativeLogNorm.comp q.leadingCoeff.continuous_eval.measurable
    have hHtop : (∫⁻ x, H x ∂ν)<⊤ := ih q.leadingCoeff hLead
    let : NullSingletonClass μ := by
      unfold μ
      rw [circularGaussian_eq_withDensity hσ.ne']
      exact ⟨fun z ↦ withDensity_absolutelyContinuous _ _ (measure_singleton z)⟩
    have hOne : ∀ᵐ x ∂ν, (∫⁻ z, F (E.symm (z,x)) ∂μ)≤H x+C := by
      filter_upwards [ae_eval_ne_zero_pi μ q.leadingCoeff hLead] with x hx
      let R := q.map (MvPolynomial.eval x)
      have hf (z : ℂ) : F (E.symm (z,x))=negativeLogNorm (R.eval z) := by
        unfold F
        rw [he,MvPolynomial.eval_eq_eval_mv_eval']
      have hLeadR : R.leadingCoeff=MvPolynomial.eval x q.leadingCoeff :=
        Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ hx
      have hDeg : (R.natDegree : ℝ≥0∞)≤(q.natDegree : ℝ≥0∞) := by
        exact_mod_cast (show R.natDegree≤q.natDegree from Polynomial.natDegree_map_le)
      simp_rw [hf]
      refine (lintegral_negativeLogNorm_polynomial_gaussian_le hσ R).trans ?_
      rw [hLeadR]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hDeg zero_le)
    change (∫⁻ x, F x ∂T)<⊤
    calc
      _ = ∫⁻ y, F (E.symm y) ∂μ.prod ν := ((hE.symm E).lintegral_comp hF).symm
      _ = ∫⁻ x, ∫⁻ z, F (E.symm (z,x)) ∂μ ∂ν :=
        lintegral_prod_symm' _ (hF.comp E.symm.measurable)
      _ ≤ ∫⁻ x, H x+C ∂ν := lintegral_mono_ae hOne
      _ = (∫⁻ x, H x ∂ν)+C := by
        rw [lintegral_add_left hH,lintegral_const,measure_univ,mul_one]
      _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hHtop,hC⟩

theorem lintegral_negativeLogNorm_mvPolynomial_gaussian_lt_top {I : Type*} [Fintype I]
    {σ : ℝ≥0} (hσ : 0<σ) (p : MvPolynomial I ℂ) (hp : p≠0) :
    (∫⁻ x, negativeLogNorm (MvPolynomial.eval x p) ∂Measure.pi (fun _ : I ↦ circularGaussian σ))<⊤ := by
  let e := Fintype.equivFin I
  let q := MvPolynomial.rename e p
  have hq : q≠0 := fun h ↦ hp (MvPolynomial.rename_injective _ e.injective (by simpa [q] using h))
  let E := MeasurableEquiv.piCongrLeft (fun _ : I ↦ ℂ) e.symm
  have hE := measurePreserving_piCongrLeft (fun _ : I ↦ circularGaussian σ) e.symm
  let F (x : I → ℂ) := negativeLogNorm (MvPolynomial.eval x p)
  have hF : Measurable F := measurable_negativeLogNorm.comp p.continuous_eval.measurable
  calc
    _ = ∫⁻ x, F (E x) ∂Measure.pi (fun _ : Fin (Fintype.card I) ↦ circularGaussian σ) :=
      (hE.lintegral_comp hF).symm
    _ = ∫⁻ x, negativeLogNorm (MvPolynomial.eval x q) ∂Measure.pi
        (fun _ : Fin (Fintype.card I) ↦ circularGaussian σ) := by
      apply lintegral_congr
      intro x
      have h (i : I) : E x i=x (e i) := by
        simpa only [Equiv.symm_apply_apply] using
          MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : I ↦ ℂ) e.symm x (e i)
      unfold F q
      rw [MvPolynomial.eval_rename,funext h]
      rfl
    _ < ⊤ := lintegral_negativeLogNorm_mvPolynomial_fin_lt_top hσ _ q hq

end NHBandPoisson
