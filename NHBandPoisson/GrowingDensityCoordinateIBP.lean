module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Pi

/-! Integrate a coordinate derivative on the full increment space. Square
and first moment test functions use the same coordinate identity. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

def growingDensityPartialDeriv {n : ℕ} (j : Fin (n+1)) (f : (Fin (n+1)→ℝ)→ℝ)
    (x : Fin (n+1)→ℝ) : ℝ :=
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ ℝ) j
  deriv (fun t ↦ f (e.symm (t,(e x).2))) (e x).1

private theorem integral_coordinateDerivative_eq_zero {n : ℕ} (j : Fin (n+1))
    {f df : (Fin (n+1)→ℝ)→ℝ} (hf : Integrable f) (hdf : Integrable df)
    (hDeriv : let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ ℝ) j
      ∀ y : Fin n→ℝ, ∀ t : ℝ, HasDerivAt (fun u ↦ f (e.symm (u,y))) (df (e.symm (t,y))) t) :
    ∫ x,df x=0 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ ℝ) j
  let F (x : ℝ×(Fin n→ℝ)) := f (e.symm x)
  let D (x : ℝ×(Fin n→ℝ)) := df (e.symm x)
  have hMP : MeasurePreserving e.symm volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) ↦ ℝ) j).symm
  have hF : Integrable F ((volume : Measure ℝ).prod (volume : Measure (Fin n→ℝ))) :=
    (hMP.integrable_comp_emb e.symm.measurableEmbedding).mpr hf
  have hD : Integrable D ((volume : Measure ℝ).prod (volume : Measure (Fin n→ℝ))) :=
    (hMP.integrable_comp_emb e.symm.measurableEmbedding).mpr hdf
  have hInt : (∫ x,df x)=∫ x,D x ∂(volume : Measure ℝ).prod (volume : Measure (Fin n→ℝ)) :=
    (hMP.integral_comp' df).symm
  rw [hInt,integral_prod_symm _ hD]
  have hN : (fun y : Fin n→ℝ ↦ ∫ t,D (t,y)) =ᵐ[volume] fun _ ↦ 0 := by
    filter_upwards [hF.prod_left_ae,hD.prod_left_ae] with y hy hy'
    exact integral_eq_zero_of_hasDerivAt_of_integrable (hDeriv y) hy' hy
  rw [integral_congr_ae hN,integral_zero]

def growingDensityGibbsMeasure {n : ℕ} (W : ℝ)
    (V L : (Fin (n+1)→ℝ)→ℝ) : Measure (Fin (n+1)→ℝ) :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (L x-W*V x)))

/-- Integration by parts for the increment density expressed through the
logarithm of its prefactor. Integrability of the weighted tests and scores is
the only condition at infinity. -/
theorem growingDensityGibbs_coordinate_ibp {n : ℕ} (j : Fin (n+1))
    (W : ℝ) (V L F : (Fin (n+1)→ℝ)→ℝ)
    (hMeasV : Measurable V) (hMeasL : Measurable L)
    (hDiff : let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ ℝ) j
      ∀ y : Fin n→ℝ, ∀ t : ℝ, DifferentiableAt ℝ (fun u ↦ V (e.symm (u,y))) t ∧
        DifferentiableAt ℝ (fun u ↦ L (e.symm (u,y))) t ∧
        DifferentiableAt ℝ (fun u ↦ F (e.symm (u,y))) t)
    (hF : Integrable (fun x ↦ Real.exp (L x-W*V x)*F x))
    (hDF : Integrable (fun x ↦ Real.exp (L x-W*V x)*growingDensityPartialDeriv j F x))
    (hDL : Integrable (fun x ↦ Real.exp (L x-W*V x)*(F x*growingDensityPartialDeriv j L x)))
    (hDV : Integrable (fun x ↦ Real.exp (L x-W*V x)*(F x*growingDensityPartialDeriv j V x))) :
    let μ := growingDensityGibbsMeasure W V L
    W*(∫ x,F x*growingDensityPartialDeriv j V x ∂μ)=
      (∫ x,growingDensityPartialDeriv j F x ∂μ)+(∫ x,F x*growingDensityPartialDeriv j L x ∂μ) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ ℝ) j
  let a (x : Fin (n+1)→ℝ) := Real.exp (L x-W*V x)
  let DF (x : Fin (n+1)→ℝ) := a x*growingDensityPartialDeriv j F x
  let DL (x : Fin (n+1)→ℝ) := a x*(F x*growingDensityPartialDeriv j L x)
  let DV (x : Fin (n+1)→ℝ) := a x*(F x*growingDensityPartialDeriv j V x)
  have ha : Measurable a := Real.measurable_exp.comp (hMeasL.sub (hMeasV.const_mul W))
  have hDF' : Integrable DF := hDF
  have hDL' : Integrable DL := hDL
  have hDV' : Integrable DV := hDV
  let D (x : Fin (n+1)→ℝ) := DF x+DL x-W*DV x
  have hD : Integrable D := (hDF'.add hDL').sub (hDV'.const_mul W)
  have hD₀ : ∫ x,D x=0 := by
    apply integral_coordinateDerivative_eq_zero j hF hD
    dsimp only
    intro y t
    have he : e (e.symm (t,y))=(t,y) := e.apply_symm_apply _
    have hAt (g : (Fin (n+1)→ℝ)→ℝ) (hg : DifferentiableAt ℝ (fun u ↦ g (e.symm (u,y))) t) :
        HasDerivAt (fun u ↦ g (e.symm (u,y))) (growingDensityPartialDeriv j g (e.symm (t,y))) t := by
      unfold growingDensityPartialDeriv
      change HasDerivAt (fun u ↦ g (e.symm (u,y))) (deriv (fun u ↦ g (e.symm (u,(e (e.symm (t,y))).2)))
        (e (e.symm (t,y))).1) t
      rw [he]
      exact hg.hasDerivAt
    obtain ⟨hV,hL,hF'⟩ := hDiff y t
    have hExp := ((hAt L hL).sub ((hAt V hV).const_mul W)).exp
    convert hExp.mul (hAt F hF') using 1
    simp only [Pi.sub_apply,D,DF,DL,DV,a]
    ring
  have hFinal : W*(∫ x,DV x)=(∫ x,DF x)+(∫ x,DL x) := by
    change (∫ x,(DF+DL) x-W*DV x)=0 at hD₀
    rw [integral_sub (hDF'.add hDL') (hDV'.const_mul W),integral_add' hDF' hDL',integral_const_mul] at hD₀
    linarith
  intro μ
  have hDensity (g : (Fin (n+1)→ℝ)→ℝ) : (∫ x,g x ∂μ)=∫ x,a x*g x := by
    change (∫ x,g x ∂volume.withDensity (fun x ↦ ENNReal.ofReal (a x)))=_
    rw [integral_withDensity_eq_integral_toReal_smul ha.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    simp only [a,ENNReal.toReal_ofReal (Real.exp_nonneg _),smul_eq_mul]
  rw [hDensity,hDensity,hDensity]
  exact hFinal

private theorem hasDerivAt_growingDensityClippedCoordinate {n : ℕ} (j k : Fin (n+1))
    {c : ℝ → ℝ} (hc : Differentiable ℝ c) (y : Fin n→ℝ) (t : ℝ) :
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ ℝ) j
    HasDerivAt (fun u ↦ c ((e.symm (u,y)) k)) (if j=k then deriv c t else 0) t := by
  intro e
  by_cases h : j=k
  · subst k
    have he (u : ℝ) : (e.symm (u,y)) j=u := by
      simp only [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
        Equiv.coe_fn_mk,Fin.insertNth_apply_same]
    simpa only [he,ite_true] using (hc t).hasDerivAt
  · obtain ⟨k',hk'⟩ := Fin.exists_succAbove_eq (Ne.symm h)
    have he (u : ℝ) : (e.symm (u,y)) k=y k' := by
      rw [← hk']
      simp only [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
        Equiv.coe_fn_mk,Fin.insertNth_apply_succAbove]
    simpa only [he,ite_eq_right h] using (hasDerivAt_const t (c (y k')))

theorem growingDensityPartialDeriv_clippedCoordinate {n : ℕ} (j k : Fin (n+1))
    {c : ℝ → ℝ} (hc : Differentiable ℝ c) (x : Fin (n+1)→ℝ) :
    growingDensityPartialDeriv j (fun y ↦ c (y k)) x =
      if j=k then deriv c (x k) else 0 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ ℝ) j
  have h := (hasDerivAt_growingDensityClippedCoordinate j k hc (e x).2 (e x).1).deriv
  have he : (e x).1=x j := rfl
  unfold growingDensityPartialDeriv
  change deriv (fun t ↦ c ((e.symm (t,(e x).2)) k)) (e x).1=_
  rw [h,he]
  split_ifs with hj
  · rw [hj]
  · rfl

/-- The first and second increment moment tests in Step 5. A bounded smooth
clipping function and bounded coordinate scores ensure the needed weighted
integrability whenever the increment density is integrable. -/
theorem growingDensityGibbs_clipped_coordinate_ibp
    {n : ℕ} (j k : Fin (n+1)) (W : ℝ) (V L : (Fin (n+1)→ℝ)→ℝ)
    {c : ℝ→ℝ} (hc : ContDiff ℝ 1 c)
    (hMeasV : Measurable V) (hMeasL : Measurable L)
    (hDiffV : let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ ℝ) j
      ∀ y : Fin n→ℝ, ∀ t : ℝ, DifferentiableAt ℝ (fun u ↦ V (e.symm (u,y))) t)
    (hDiffL : let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ ℝ) j
      ∀ y : Fin n→ℝ, ∀ t : ℝ, DifferentiableAt ℝ (fun u ↦ L (e.symm (u,y))) t)
    (hMeasDV : Measurable (growingDensityPartialDeriv j V))
    (hMeasDL : Measurable (growingDensityPartialDeriv j L))
    (hMass : Integrable (fun x ↦ Real.exp (L x-W*V x)))
    {B C A : ℝ} (hB : ∀ t, |c t|≤B) (hC : ∀ t, |deriv c t|≤C)
    (hA : ∀ x, |growingDensityPartialDeriv j V x|≤A ∧ |growingDensityPartialDeriv j L x|≤A) :
    let μ := growingDensityGibbsMeasure W V L
    W*(∫ x,c (x k)*growingDensityPartialDeriv j V x ∂μ)=
      (if j=k then ∫ x,deriv c (x k) ∂μ else 0)+(∫ x,c (x k)*growingDensityPartialDeriv j L x ∂μ) := by
  classical
  let F (x : Fin (n+1)→ℝ) := c (x k)
  let a (x : Fin (n+1)→ℝ) := Real.exp (L x-W*V x)
  have hCa : Differentiable ℝ c := hc.differentiable (by decide)
  have hW (g : (Fin (n+1)→ℝ)→ℝ) (hg : Measurable g) (D : ℝ) (hD : ∀ x, |g x| ≤ D) :
      Integrable (fun x ↦ a x*g x) := by
    have hD₀ : 0≤D := (abs_nonneg _).trans (hD 0)
    have hM : Measurable a := Real.measurable_exp.comp (hMeasL.sub (hMeasV.const_mul W))
    refine (hMass.mul_const D).mono' (hM.mul hg).aestronglyMeasurable ?_
    exact ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (hD x) (Real.exp_pos _).le
  have hF : Measurable F := hc.continuous.measurable.comp (measurable_pi_apply k)
  have hPart (x : Fin (n+1)→ℝ) : growingDensityPartialDeriv j F x =
      if j=k then deriv c (x k) else 0 := growingDensityPartialDeriv_clippedCoordinate j k hCa x
  have hI : Integrable (fun x ↦ a x*growingDensityPartialDeriv j F x) := by
    simp_rw [hPart]
    by_cases h : j=k
    · simp only [ite_eq_left h]
      exact hW _ ((hc.continuous_deriv le_rfl).measurable.comp (measurable_pi_apply k)) C (fun x ↦ hC _)
    · simp [h]
  have hScore (D : (Fin (n+1)→ℝ)→ℝ) (hD : Measurable D) (hBound : ∀ x, |D x|≤A) :
      Integrable (fun x ↦ a x*(F x*D x)) := by
    have hB₀ : 0≤B := (abs_nonneg _).trans (hB 0)
    apply hW (fun x ↦ F x*D x) (hF.mul hD) (B*A)
    intro x
    rw [abs_mul]
    exact mul_le_mul (hB _) (hBound _) (abs_nonneg _) hB₀
  have h := growingDensityGibbs_coordinate_ibp j W V L F hMeasV hMeasL
    (fun y t ↦ ⟨hDiffV y t,hDiffL y t,
      (hasDerivAt_growingDensityClippedCoordinate j k hCa y t).differentiableAt⟩)
    (hW F hF B (fun _ ↦ hB _)) hI
    (hScore _ hMeasDL fun x ↦ (hA x).2) (hScore _ hMeasDV fun x ↦ (hA x).1)
  intro μ
  dsimp only at h
  simp_rw [hPart] at h
  by_cases hj : j=k
  · simpa only [ite_eq_left hj,F] using h
  · simpa only [ite_eq_right hj,integral_zero,F] using h

theorem growingDensityGibbs_score_expectation
    {n : ℕ} (j : Fin (n+1)) (W : ℝ) (V L : (Fin (n+1)→ℝ)→ℝ)
    (hMeasV : Measurable V) (hMeasL : Measurable L)
    (hDiffV : let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ ℝ) j
      ∀ y : Fin n→ℝ, ∀ t : ℝ, DifferentiableAt ℝ (fun u ↦ V (e.symm (u,y))) t)
    (hDiffL : let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ ℝ) j
      ∀ y : Fin n→ℝ, ∀ t : ℝ, DifferentiableAt ℝ (fun u ↦ L (e.symm (u,y))) t)
    (hMeasDV : Measurable (growingDensityPartialDeriv j V))
    (hMeasDL : Measurable (growingDensityPartialDeriv j L))
    (hMass : Integrable (fun x ↦ Real.exp (L x-W*V x)))
    {A : ℝ} (hA : ∀ x, |growingDensityPartialDeriv j V x|≤A ∧ |growingDensityPartialDeriv j L x|≤A) :
    let μ := growingDensityGibbsMeasure W V L
    W*(∫ x,growingDensityPartialDeriv j V x ∂μ)=(∫ x,growingDensityPartialDeriv j L x ∂μ) := by
  have hc : ContDiff ℝ 1 (fun _ : ℝ ↦ (1:ℝ)) := contDiff_const
  have h := growingDensityGibbs_clipped_coordinate_ibp j j W V L hc hMeasV hMeasL hDiffV hDiffL
    hMeasDV hMeasDL hMass (B:=1) (C:=0) (fun _ ↦ by simp) (fun _ ↦ by simp) hA
  simpa using h

end NHBandPoisson
