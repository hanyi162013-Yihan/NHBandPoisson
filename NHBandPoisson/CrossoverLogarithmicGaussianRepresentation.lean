module

public import NHBandPoisson.CircularGaussianAffineLaplace
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Prod

/-! The scalar Frullani identity and the planar Gaussian covariance
identity used to represent logarithmic kernel energies. -/

@[expose] public noncomputable section

open Filter MeasureTheory Real Set
open scoped ENNReal

namespace NHBandPoisson

private theorem integral_Ioc_negExp_mul {a b t : ℝ} (hab : a≤b) (ht : 0<t) :
    (∫ u in Ioc a b,Real.exp (-u*t))=(Real.exp (-a*t)-Real.exp (-b*t))/t := by
  let F (u : ℝ) := Real.exp (-u*t)/(-t)
  have hF (u : ℝ) : HasDerivAt F (Real.exp (-u*t)) u := by
    have h := (((hasDerivAt_id u).neg.mul_const t).exp).div_const (-t)
    have hDeriv : Real.exp (-u*t)*(-1*t)/(-t)=Real.exp (-u*t) := by
      rw [neg_mul 1 t,one_mul,mul_div_cancel_right₀ _ (neg_ne_zero.mpr ht.ne')]
    exact hDeriv ▸ h
  rw [← intervalIntegral.integral_of_le hab,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ hF u) (by apply Continuous.intervalIntegrable; fun_prop)]
  unfold F
  ring

private theorem lintegral_Ioi_exp_difference_div_of_le {a b : ℝ} (ha : 0<a) (hab : a≤b) :
    (∫⁻ t in Ioi (0:ℝ),ENNReal.ofReal ((Real.exp (-a*t)-Real.exp (-b*t))/t))=ENNReal.ofReal (Real.log (b/a)) := by
  let G (p : ℝ × ℝ) := ENNReal.ofReal (Real.exp (-p.2*p.1))
  have hG : Measurable G := by unfold G; fun_prop
  have hOuter (t : ℝ) (ht : 0<t) :
      (∫⁻ u in Ioc a b,G (t,u))=ENNReal.ofReal ((Real.exp (-a*t)-Real.exp (-b*t))/t) := by
    change (∫⁻ u in Ioc a b,ENNReal.ofReal (Real.exp (-u*t)))=_
    rw [← ofReal_integral_eq_lintegral_ofReal ((show Continuous (fun u : ℝ ↦ Real.exp (-u*t))
      from by fun_prop).intervalIntegrable a b).1 (ae_of_all _ (fun _ ↦ Real.exp_nonneg _)),
      integral_Ioc_negExp_mul hab ht]
  have hInner (u : ℝ) (hu : 0<u) :
      (∫⁻ t in Ioi (0:ℝ),G (t,u))=ENNReal.ofReal u⁻¹ := by
    change (∫⁻ t in Ioi (0:ℝ),ENNReal.ofReal (Real.exp (-u*t)))=_
    rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi (neg_neg_of_pos hu) 0)
      (ae_of_all _ (fun _ ↦ Real.exp_nonneg _)),integral_exp_mul_Ioi (neg_neg_of_pos hu)]
    simp
  calc
    _ = ∫⁻ t in Ioi (0:ℝ),∫⁻ u in Ioc a b,G (t,u) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact (hOuter t ht).symm
    _ = ∫⁻ u in Ioc a b,∫⁻ t in Ioi (0:ℝ),G (t,u) := by
      rw [← lintegral_prod _ hG.aemeasurable,lintegral_prod_symm _ hG.aemeasurable]
    _ = ∫⁻ u in Ioc a b,ENNReal.ofReal u⁻¹ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact hInner u (ha.trans hu.1)
    _ = _ := by
      have hInt : IntervalIntegrable (fun u : ℝ ↦ u⁻¹) volume a b :=
        (continuousOn_inv₀.mono (fun u hu ↦ ne_of_gt (ha.trans_le (show u∈Icc a b from uIcc_of_le hab ▸ hu).1)))
          |>.intervalIntegrable
      rw [← ofReal_integral_eq_lintegral_ofReal hInt.1 (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        exact inv_nonneg.mpr (ha.trans hu.1).le),
        ← intervalIntegral.integral_of_le hab,integral_inv_of_pos ha (ha.trans_le hab)]

theorem integrableOn_exp_difference_div_and_integral {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    IntegrableOn (fun t : ℝ ↦ (Real.exp (-a*t)-Real.exp (-b*t))/t) (Ioi 0) ∧
      (∫ t in Ioi (0:ℝ),(Real.exp (-a*t)-Real.exp (-b*t))/t)=Real.log (b/a) := by
  have hOrdered (a b : ℝ) (ha : 0<a) (hab : a≤b) :
      IntegrableOn (fun t : ℝ ↦ (Real.exp (-a*t)-Real.exp (-b*t))/t) (Ioi 0) ∧
        (∫ t in Ioi (0:ℝ),(Real.exp (-a*t)-Real.exp (-b*t))/t)=Real.log (b/a) := by
    let f (t : ℝ) := (Real.exp (-a*t)-Real.exp (-b*t))/t
    have hf : Measurable f := by unfold f; fun_prop
    have h₀ : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioi 0),0≤f t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg hab) ht.le))) ht.le
    have hEq := lintegral_Ioi_exp_difference_div_of_le ha hab
    change (∫⁻ t in Ioi (0:ℝ),ENNReal.ofReal (f t))=_ at hEq
    have hI : IntegrableOn f (Ioi 0) := (lintegral_ofReal_ne_top_iff_integrable
      hf.aestronglyMeasurable h₀).mp (hEq.trans_ne ENNReal.ofReal_ne_top)
    refine ⟨hI,?_⟩
    change (∫ t in Ioi (0:ℝ),f t)=_
    rw [integral_eq_lintegral_of_nonneg_ae h₀ hf.aestronglyMeasurable,hEq,
      ENNReal.toReal_ofReal (Real.log_nonneg ((one_le_div ha).mpr hab))]
  by_cases hab : a≤b
  · exact hOrdered a b ha hab
  have h := hOrdered b a hb (le_of_not_ge hab)
  have he : (fun t : ℝ ↦ (Real.exp (-a*t)-Real.exp (-b*t))/t)=
      fun t ↦ -((Real.exp (-b*t)-Real.exp (-a*t))/t) := by
    funext t
    rw [← neg_div,neg_sub]
  rw [he,integral_neg, h.2,← Real.log_inv,inv_div]
  exact ⟨h.1.neg,rfl⟩

def crossoverPlaneGaussian (t : ℝ) (z : ℂ) : ℝ := Real.exp (-(t*‖z‖^2))

private theorem crossoverPlaneGaussian_product (t : ℝ) (u x y : ℂ) :
    crossoverPlaneGaussian (2*t) (u-x)*crossoverPlaneGaussian (2*t) (u-y)=
      crossoverPlaneGaussian t (x-y)*crossoverPlaneGaussian (4*t) (u-(1/2:ℝ) • (x+y)) := by
  let p := u-(1/2:ℝ) • (x+y)
  let q := (1/2:ℝ) • (y-x)
  have hp : p+q=u-x := by dsimp only [p,q]; module
  have hq : p-q=u-y := by dsimp only [p,q]; module
  have h := parallelogram_law_with_norm ℝ p q
  rw [hp,hq,show ‖q‖=(1/2:ℝ)*‖x-y‖ by
    simp only [q,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤1/2),norm_sub_rev y x]] at h
  simp only [crossoverPlaneGaussian,← Real.exp_add]
  congr 1
  change -(2*t*‖u-x‖^2)+ -(2*t*‖u-y‖^2)= -(t*‖x-y‖^2)+ -(4*t*‖p‖^2)
  nlinarith only [congrArg (fun n : ℝ ↦ 2*t*n) h]

theorem integrable_crossoverPlaneGaussian {t : ℝ} (ht : 0<t) :
    Integrable (crossoverPlaneGaussian t) (volume : Measure ℂ) := by
  by_contra h
  exact (div_pos Real.pi_pos ht).ne' ((integral_complex_exp_neg_mul_norm_sq ht).symm.trans (integral_undef h))

theorem integrable_crossoverPlaneGaussian_product {t : ℝ} (ht : 0<t) (x y : ℂ) :
    Integrable (fun u ↦ crossoverPlaneGaussian (2*t) (u-x)*crossoverPlaneGaussian (2*t) (u-y))
      (volume : Measure ℂ) := by
  simp only [crossoverPlaneGaussian_product]
  let a := (1/2:ℝ) • (x+y)
  have h := (measurePreserving_add_right (volume : Measure ℂ) (-a)).integrable_comp_of_integrable
    (integrable_crossoverPlaneGaussian (show 0<4*t from by positivity))
  exact h.const_mul _

theorem integral_crossoverPlaneGaussian_product {t : ℝ} (ht : 0<t) (x y : ℂ) :
    (∫ u,crossoverPlaneGaussian (2*t) (u-x)*crossoverPlaneGaussian (2*t) (u-y))=
      (Real.pi/(4*t))*crossoverPlaneGaussian t (x-y) := by
  simp only [crossoverPlaneGaussian_product,integral_const_mul]
  let a := (1/2:ℝ) • (x+y)
  have h := (measurePreserving_add_right (volume : Measure ℂ) (-a)).integral_comp
    (MeasurableEquiv.addRight (-a)).measurableEmbedding (crossoverPlaneGaussian (4*t))
  change (∫ u,crossoverPlaneGaussian (4*t) (u-a))=(∫ u,crossoverPlaneGaussian (4*t) u) at h
  rw [h,show (∫ u,crossoverPlaneGaussian (4*t) u)=Real.pi/(4*t) from
    integral_complex_exp_neg_mul_norm_sq (show 0<4*t from by positivity),mul_comm]

def crossoverPlaneGaussianSymmetricDifference (t : ℝ) (a z : ℂ) : ℝ :=
  crossoverPlaneGaussian t z-(crossoverPlaneGaussian t (z+a)+crossoverPlaneGaussian t (z-a))/2

def crossoverPlaneGaussianShiftFeature (t : ℝ) (a x u : ℂ) : ℝ :=
  crossoverPlaneGaussian (2*t) (u-x)-crossoverPlaneGaussian (2*t) (u-(x+a))

theorem integral_crossoverPlaneGaussianShiftFeature_product
    {t : ℝ} (ht : 0<t) (a x y : ℂ) :
    (∫ u,crossoverPlaneGaussianShiftFeature t a x u*crossoverPlaneGaussianShiftFeature t a y u)=
      (Real.pi/(2*t))*crossoverPlaneGaussianSymmetricDifference t a (x-y) := by
  let H (x y u : ℂ) := crossoverPlaneGaussian (2*t) (u-x)*crossoverPlaneGaussian (2*t) (u-y)
  have hH (x y : ℂ) : Integrable (H x y) := integrable_crossoverPlaneGaussian_product ht x y
  have hE (u : ℂ) : crossoverPlaneGaussianShiftFeature t a x u*crossoverPlaneGaussianShiftFeature t a y u=
      (H x y u-H x (y+a) u)-(H (x+a) y u-H (x+a) (y+a) u) := by
    simp only [crossoverPlaneGaussianShiftFeature,H]
    ring
  have hL : (∫ u : ℂ,H x y u-H x (y+a) u)=(∫ u,H x y u)-(∫ u,H x (y+a) u) :=
    integral_sub (hH x y) (hH x (y+a))
  have hR : (∫ u : ℂ,H (x+a) y u-H (x+a) (y+a) u)=
      (∫ u,H (x+a) y u)-(∫ u,H (x+a) (y+a) u) :=
    integral_sub (hH (x+a) y) (hH (x+a) (y+a))
  have hLR : (∫ u : ℂ,(H x y u-H x (y+a) u)-(H (x+a) y u-H (x+a) (y+a) u))=
      (∫ u,H x y u-H x (y+a) u)-(∫ u,H (x+a) y u-H (x+a) (y+a) u) :=
    integral_sub ((hH x y).sub (hH x (y+a))) ((hH (x+a) y).sub (hH (x+a) (y+a)))
  simp_rw [hE]
  rw [hLR,hL,hR]
  simp only [H,integral_crossoverPlaneGaussian_product ht,
    show x-(y+a)=x-y-a by abel,show x+a-y=x-y+a by abel,
    show x+a-(y+a)=x-y by abel,crossoverPlaneGaussianSymmetricDifference]
  ring

private theorem integrable_crossoverPlaneGaussianShiftFeature_product {t : ℝ} (ht : 0<t)
    (a x y : ℂ) : Integrable
      (fun u ↦ crossoverPlaneGaussianShiftFeature t a x u*crossoverPlaneGaussianShiftFeature t a y u) := by
  let H (x y u : ℂ) := crossoverPlaneGaussian (2*t) (u-x)*crossoverPlaneGaussian (2*t) (u-y)
  have hH (x y : ℂ) : Integrable (H x y) := integrable_crossoverPlaneGaussian_product ht x y
  refine ((hH x y).sub (hH x (y+a)) |>.sub ((hH (x+a) y).sub (hH (x+a) (y+a)))).congr (ae_of_all _ ?_)
  intro u
  simp only [Pi.sub_apply,H,crossoverPlaneGaussianShiftFeature]
  ring

/-- A symmetric translated difference of the planar Gaussian is a
positive semidefinite kernel. -/
theorem crossoverPlaneGaussianSymmetricDifference_quadratic_nonneg
    {ι : Type*} (S : Finset ι) {t : ℝ} (ht : 0<t) (a : ℂ) (x : ι→ℂ) (w : ι→ℝ) :
    0≤∑ i∈S,∑ j∈S,w i*w j*crossoverPlaneGaussianSymmetricDifference t a (x i-x j) := by
  let F (i : ι) := crossoverPlaneGaussianShiftFeature t a (x i)
  let H (i j : ι) (u : ℂ) := (w i*w j)*(F i u*F j u)
  have hH (i j : ι) : Integrable (H i j) :=
    (integrable_crossoverPlaneGaussianShiftFeature_product ht a (x i) (x j)).const_mul _
  have hI (i j : ι) : (∫ u,H i j u)=
      (Real.pi/(2*t))*(w i*w j*crossoverPlaneGaussianSymmetricDifference t a (x i-x j)) := by
    dsimp only [H,F]
    rw [integral_const_mul,integral_crossoverPlaneGaussianShiftFeature_product ht]
    ring
  have h : 0≤∫ u,∑ i∈S,∑ j∈S,H i j u := by
    apply integral_nonneg
    intro u
    have he : ∑ i∈S,∑ j∈S,H i j u=(∑ i∈S,w i*F i u)^2 := by
      rw [pow_two,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      unfold H
      ring
    change 0≤∑ i∈S,∑ j∈S,H i j u
    rw [he]
    exact sq_nonneg _
  rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hH i j))] at h
  simp_rw [integral_finsetSum _ (fun j _ ↦ hH _ j),hI,← Finset.mul_sum] at h
  exact nonneg_of_mul_nonneg_right h (div_pos Real.pi_pos (by positivity))

private theorem norm_crossoverPlaneGaussianShiftFeature_le (t : ℝ) (a x u : ℂ) :
    ‖crossoverPlaneGaussianShiftFeature t a x u‖≤
      crossoverPlaneGaussian (2*t) (u-x)+crossoverPlaneGaussian (2*t) (u-(x+a)) := by
  unfold crossoverPlaneGaussianShiftFeature
  refine (norm_sub_le _ _).trans_eq ?_
  simp only [crossoverPlaneGaussian,Real.norm_of_nonneg (Real.exp_nonneg _)]

private theorem integral_norm_crossoverPlaneGaussianShiftFeature_product_le
    {t : ℝ} (ht : 0<t) (a x y : ℂ) :
    (∫ u,‖crossoverPlaneGaussianShiftFeature t a x u*crossoverPlaneGaussianShiftFeature t a y u‖)≤
      Real.pi/t := by
  let G (x u : ℂ) := crossoverPlaneGaussian (2*t) (u-x)
  let H (x y u : ℂ) := G x u*G y u
  let J (u : ℂ) := H x y u+H x (y+a) u+(H (x+a) y u+H (x+a) (y+a) u)
  have hH (x y : ℂ) : Integrable (H x y) := integrable_crossoverPlaneGaussian_product ht x y
  have hJ : Integrable J := ((hH x y).add (hH x (y+a))).add ((hH (x+a) y).add (hH (x+a) (y+a)))
  have hI := (integrable_crossoverPlaneGaussianShiftFeature_product ht a x y).norm
  have hL : (∫ u,‖crossoverPlaneGaussianShiftFeature t a x u*crossoverPlaneGaussianShiftFeature t a y u‖)≤∫ u,J u := by
    refine integral_mono hI hJ fun u ↦ ?_
    rw [norm_mul]
    refine (mul_le_mul (norm_crossoverPlaneGaussianShiftFeature_le t a x u)
      (norm_crossoverPlaneGaussianShiftFeature_le t a y u) (norm_nonneg _)
      (add_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))).trans_eq ?_
    unfold J H G
    ring
  refine hL.trans ?_
  have hInt (x y : ℂ) : (∫ u,H x y u)≤Real.pi/(4*t) := by
    have hG : crossoverPlaneGaussian t (x-y)≤1 := Real.exp_le_one_iff.mpr (by
      exact neg_nonpos.mpr (mul_nonneg ht.le (sq_nonneg _)))
    calc
      _ = (Real.pi/(4*t))*crossoverPlaneGaussian t (x-y) := integral_crossoverPlaneGaussian_product ht x y
      _ ≤ (Real.pi/(4*t))*1 := mul_le_mul_of_nonneg_left hG (by positivity)
      _ = _ := mul_one _
  have hS : (∫ u,J u)=((∫ u,H x y u)+(∫ u,H x (y+a) u))+((∫ u,H (x+a) y u)+(∫ u,H (x+a) (y+a) u)) := by
    exact (integral_add ((hH x y).add (hH x (y+a))) ((hH (x+a) y).add (hH (x+a) (y+a)))).trans
      (congrArg₂ (·+·) (integral_add (hH x y) (hH x (y+a))) (integral_add (hH (x+a) y) (hH (x+a) (y+a))))
  rw [hS]
  have hSum := add_le_add (add_le_add (hInt x y) (hInt x (y+a)))
    (add_le_add (hInt (x+a) y) (hInt (x+a) (y+a)))
  exact hSum.trans_eq (by ring)

/-- Gaussian difference energies remain nonnegative after integrating
against a finite measure with bounded real coefficients. -/
theorem integral_crossoverPlaneGaussianSymmetricDifference_quadratic_nonneg
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {t : ℝ} (ht : 0<t) (a : ℂ) (x : Ω→ℂ) (hx : Measurable x) (w : Ω→ℝ) (hw : Measurable w)
    {B : ℝ} (hB : 0≤B) (hW : ∀ i,‖w i‖≤B) :
    0≤∫ p : Ω × Ω,(w p.1*w p.2)*crossoverPlaneGaussianSymmetricDifference t a (x p.1-x p.2)
      ∂μ.prod μ := by
  let F (u : ℂ) (i : Ω) := w i*crossoverPlaneGaussianShiftFeature t a (x i) u
  let H (p : (Ω × Ω) × ℂ) := F p.2 p.1.1*F p.2 p.1.2
  let P (p : Ω × Ω) := (w p.1*w p.2)*crossoverPlaneGaussianSymmetricDifference t a (x p.1-x p.2)
  have hH : Measurable H := by unfold H F crossoverPlaneGaussianShiftFeature crossoverPlaneGaussian; fun_prop
  have hPoint (p : Ω × Ω) (u : ℂ) : H (p,u)=
      (w p.1*w p.2)*(crossoverPlaneGaussianShiftFeature t a (x p.1) u*
        crossoverPlaneGaussianShiftFeature t a (x p.2) u) := by
    unfold H F
    ring
  have hIH (p : Ω × Ω) : Integrable (fun u ↦ H (p,u)) := by
    simp_rw [hPoint]
    exact (integrable_crossoverPlaneGaussianShiftFeature_product ht a (x p.1) (x p.2)).const_mul _
  have hBound (p : Ω × Ω) : (∫ u,‖H (p,u)‖)≤B^2*(Real.pi/t) := by
    simp_rw [hPoint,norm_mul (w p.1*w p.2),integral_const_mul]
    refine mul_le_mul ?_ (integral_norm_crossoverPlaneGaussianShiftFeature_product_le ht a (x p.1) (x p.2))
      (integral_nonneg fun _ ↦ norm_nonneg _) (sq_nonneg _)
    rw [norm_mul,pow_two]
    exact mul_le_mul (hW p.1) (hW p.2) (norm_nonneg _) hB
  have hJ : Integrable H ((μ.prod μ).prod volume) :=
    (integrable_prod_iff hH.aestronglyMeasurable).mpr ⟨ae_of_all _ hIH,
      (integrable_const (B^2*(Real.pi/t))).mono' hH.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
        (ae_of_all _ fun p ↦ (Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)).trans_le (hBound p))⟩
  have hPair (p : Ω × Ω) : (∫ u,H (p,u))=(Real.pi/(2*t))*P p := by
    simp_rw [hPoint]
    rw [integral_const_mul,integral_crossoverPlaneGaussianShiftFeature_product ht]
    unfold P
    ring
  have hPos : 0≤∫ u,∫ p : Ω × Ω,H (p,u) ∂μ.prod μ := by
    apply integral_nonneg
    intro u
    have hSquare : (∫ p : Ω × Ω,H (p,u) ∂μ.prod μ)=(∫ i,F u i ∂μ)^2 := by
      simpa only [H,pow_two] using integral_prod_mul (μ:=μ) (ν:=μ) (F u) (F u)
    change 0≤(∫ p : Ω × Ω,H (p,u) ∂μ.prod μ)
    rw [hSquare]
    exact sq_nonneg _
  rw [← integral_integral_swap hJ] at hPos
  simp_rw [hPair,integral_const_mul] at hPos
  exact nonneg_of_mul_nonneg_right hPos (div_pos Real.pi_pos (by positivity))

end NHBandPoisson
