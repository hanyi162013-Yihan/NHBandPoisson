module

public import NHBandPoisson.CrossoverIntegratedSectionLimit
public import NHBandPoisson.CrossoverProductSquareComparison

/-! An error with two separate source factors tends to zero after
integration of the signed weight and a finite outer parameter. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

set_option maxHeartbeats 3000000 in
theorem eventually_integrable_and_tendsto_integral_of_product_square_error
    {G : Type*} [MeasurableSpace G] (H : Measure G) [IsFiniteMeasure H]
    {X Y Z : ℕ→Type*} [∀ n,MeasurableSpace (X n)] [∀ n,MeasurableSpace (Y n)] [∀ n,MeasurableSpace (Z n)]
    (μ : ∀ n,Measure (X n)) (ν : ∀ n,Measure (Y n)) (κ : ∀ n,Measure (Z n))
    [∀ n,SFinite (μ n)] [∀ n,SFinite (ν n)] [∀ n,SFinite (κ n)]
    (F S : ∀ n,G×(X n×(Y n×Z n))→ℂ)
    (hF : ∀ n,Measurable (F n)) (hS : ∀ n,Measurable (S n))
    (U : ∀ n,G×Y n→ℝ) (P : ∀ n,Z n→ℝ)
    (hU : ∀ n,Measurable (U n)) (hP : ∀ n,Measurable (P n))
    (hU₀ : ∀ n y,0≤U n y) (hP₀ : ∀ n z,0≤P n z) {C : ℝ} (hC : 0≤C)
    (hPoint : ∀ᶠ n in atTop,∀ u x,‖F n (u,x)‖≤C*(U n (u,x.2.1)*P n x.2.2*‖S n (u,x)‖))
    {R K U₀ P₀ : ℝ} (hR : 0≤R) (hK : 0≤K) (hU₁ : 0≤U₀) (hP₁ : 0≤P₀) :
    let N n := (μ n).prod ((ν n).prod (κ n))
    let w n (u : G) := ∫ y,(U n (u,y))^2 ∂ν n
    let p n := ∫ z,(P n z)^2 ∂κ n
    (∀ᶠ n in atTop,IsFiniteMeasure (μ n) ∧ IsFiniteMeasure (ν n) ∧ IsFiniteMeasure (κ n) ∧
      (μ n).real univ≤R) →
    (∀ᶠ n in atTop,∀ u : G,Integrable (fun x ↦ ‖S n (u,x)‖^2) (N n) ∧
      (∫ x,‖S n (u,x)‖^2 ∂N n)≤K) →
    (∀ᶠ n in atTop,(∀ u : G,Integrable (fun y ↦ (U n (u,y))^2) (ν n) ∧ w n u≤U₀) ∧
      Integrable (fun z ↦ (P n z)^2) (κ n) ∧ p n≤P₀) →
    (∀ u : G,Tendsto (fun n ↦ w n u*p n) atTop (𝓝 0)) →
    (∀ᶠ n in atTop,Integrable (F n) (H.prod (N n))) ∧
      Tendsto (fun n ↦ ∫ x,F n x ∂H.prod (N n)) atTop (𝓝 0) := by
  intro N w p hMass hScalar hSources hLimit
  let : ∀ n,SFinite (N n) := fun _ ↦ inferInstanceAs (SFinite (Measure.prod _ _))
  have hSect : ∀ᶠ n in atTop,∀ u : G,Integrable (fun x ↦ F n (u,x)) (N n) ∧
      (∫ x,‖F n (u,x)‖ ∂N n)≤C*Real.sqrt (R*(w n u*p n))*Real.sqrt K := by
    filter_upwards [hMass,hScalar,hSources,hPoint] with n hM hSₙ hPₙ hPt u
    let : IsFiniteMeasure (μ n) := hM.1
    let : IsFiniteMeasure (ν n) := hM.2.1
    let : IsFiniteMeasure (κ n) := hM.2.2.1
    obtain ⟨hI,hBound⟩ := integrable_and_integral_norm_le_of_product_square_bound (μ n) (ν n) (κ n)
      (fun x ↦ F n (u,x)) (fun x ↦ S n (u,x))
      ((hF n).comp (measurable_const.prodMk measurable_id)) ((hS n).comp (measurable_const.prodMk measurable_id))
      (fun y ↦ U n (u,y)) (P n) ((hU n).comp (measurable_const.prodMk measurable_id)) (hP n)
      (fun y ↦ hU₀ n (u,y)) (hP₀ n) (hSₙ u).1 (hPₙ.1 u).1 hPₙ.2.1 hC (hPt u)
    refine ⟨hI,hBound.trans ?_⟩
    have hWP : 0≤w n u*p n := mul_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
      (integral_nonneg fun _ ↦ sq_nonneg _)
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hM.2.2.2 hWP)) hC)
      (Real.sqrt_le_sqrt (hSₙ u).2) (Real.sqrt_nonneg _) (by positivity)
  have hDom : ∀ᶠ n in atTop,∀ u : G,Integrable (fun x ↦ F n (u,x)) (N n) ∧
      (∫ x,‖F n (u,x)‖ ∂N n)≤C*Real.sqrt (R*(U₀*P₀))*Real.sqrt K := by
    filter_upwards [hSect,hSources] with n hn hs u
    refine ⟨(hn u).1,(hn u).2.trans ?_⟩
    have h := mul_le_mul (hs.1 u).2 hs.2.2 (integral_nonneg fun _ ↦ sq_nonneg _) hU₁
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h hR)) hC) (Real.sqrt_nonneg _)
  have hSectLim (u : G) : Tendsto (fun n ↦ ∫ x,F n (u,x) ∂N n) atTop (𝓝 0) := by
    have h := ((Real.continuous_sqrt.continuousAt.tendsto.comp ((hLimit u).const_mul R)).const_mul C).mul_const
      (Real.sqrt K)
    simp only [mul_zero,Real.sqrt_zero,zero_mul] at h
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) (hSect.mono fun n hn ↦
      (norm_integral_le_integral_norm _).trans (hn u).2) h
  simpa only [integral_zero] using eventually_integrable_and_tendsto_crossoverIntegratedSectionLimit
    H N F hF (fun _ ↦ 0) hDom (.of_forall hSectLim)

theorem integrable_prod_and_integral_norm_le_of_uniform_sections
    {U X : Type*} [MeasurableSpace U] [MeasurableSpace X]
    (η : Measure U) [IsProbabilityMeasure η] (μ : Measure X) [SFinite μ]
    (f : U×X→ℂ) (hf : Measurable f) {C : ℝ}
    (h : ∀ u,Integrable (fun x ↦ f (u,x)) μ ∧ (∫ x,‖f (u,x)‖ ∂μ)≤C) :
    Integrable f (η.prod μ) ∧ (∫ p,‖f p‖ ∂η.prod μ)≤C := by
  let v (u : U) := ∫ x,‖f (u,x)‖ ∂μ
  have hv : StronglyMeasurable v := hf.norm.stronglyMeasurable.integral_prod_right'
  have hvI : Integrable v η := (integrable_const C).mono' hv.aestronglyMeasurable
    (.of_forall fun u ↦ by
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      exact (h u).2)
  have hI : Integrable f (η.prod μ) := (integrable_prod_iff hf.aestronglyMeasurable).mpr
    ⟨.of_forall fun u ↦ (h u).1,hvI⟩
  refine ⟨hI,?_⟩
  rw [integral_prod _ hI.norm]
  exact (integral_mono hvI (integrable_const C) fun u ↦ (h u).2).trans_eq (by simp)

end NHBandPoisson
