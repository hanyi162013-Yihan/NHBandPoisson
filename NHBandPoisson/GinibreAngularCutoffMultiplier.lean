module

public import NHBandPoisson.GinibreComplexAngularMultiplier

/-! A real cutoff between zero and one adds only its missing mass
to the complex and real-part multiplier errors. -/

@[expose] public noncomputable section

open MeasureTheory

namespace NHBandPoisson

private theorem norm_real_cutoff_mul_sub_one_le (c : ℝ) (hc : c∈Set.Icc (0:ℝ) 1) (z : ℂ) :
    ‖(c:ℂ)*z-1‖≤‖z-1‖+(1-c) := by
  rw [show (c:ℂ)*z-1=(c:ℂ)*(z-1)+((c-1:ℝ):ℂ) by push_cast; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hc.1,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr hc.2)]
  exact (add_le_add_left (mul_le_of_le_one_left (norm_nonneg _) hc.2) _).trans_eq (by ring)

private theorem abs_re_real_cutoff_mul_sub_one_le (c : ℝ) (hc : c∈Set.Icc (0:ℝ) 1) (z : ℂ) :
    |((c:ℂ)*z).re-1|≤|z.re-1|+(1-c) := by
  rw [Complex.re_ofReal_mul,show c*z.re-1=c*(z.re-1)+(c-1) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg hc.1,abs_of_nonpos (sub_nonpos.mpr hc.2)]
  exact (add_le_add_left (mul_le_of_le_one_left (abs_nonneg _) hc.2) _).trans_eq (by ring)

set_option maxHeartbeats 2500000 in
theorem ginibreAngularCutoffMultiplier_integral_bounds
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (u θ c : Ω → ℝ) (hu : AEStronglyMeasurable u μ) (hθ : MemLp θ 2 μ)
    (hc : AEStronglyMeasurable c μ) (hcI : ∀ x, c x∈Set.Icc (0:ℝ) 1)
    (hReal : Integrable (fun x ↦ |Real.exp (u x)-1|) μ)
    (hC : Integrable (fun x ↦ 1-c x) μ) :
    let F (x : Ω) := (c x:ℂ)*ginibreComplexAngularMultiplier (u x) (θ x)
    Integrable F μ ∧
    (∫ x, ‖F x-1‖ ∂μ)≤(∫ x, |Real.exp (u x)-1| ∂μ)+
      Real.sqrt (∫ x, (θ x)^2 ∂μ)+(∫ x, 1-c x ∂μ) ∧
    (∫ x, |(F x).re-1| ∂μ)≤(∫ x, |Real.exp (u x)-1| ∂μ)+
      (∫ x, (θ x)^2 ∂μ)/2+(∫ x, 1-c x ∂μ) := by
  intro F
  let Z (x : Ω) := ginibreComplexAngularMultiplier (u x) (θ x)
  obtain ⟨hZ,hZL,hZR⟩ := ginibreComplexAngularMultiplier_integral_bounds u θ hu hθ hReal
  have hF : Integrable F μ := by
    have hm : AEStronglyMeasurable F μ :=
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hc).mul hZ.aestronglyMeasurable
    refine hZ.norm.mono' hm (ae_of_all _ fun x ↦ ?_)
    change ‖(c x:ℂ)*Z x‖≤‖Z x‖
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hcI x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hcI x).2
  have hF₁ := hF.sub (integrable_const (1:ℂ))
  have hZ₁ : Integrable (fun x ↦ Z x-1) μ := hZ.sub (integrable_const (1:ℂ))
  have hFR := (Complex.reCLM.integrable_comp hF).sub (integrable_const (1:ℝ))
  have hZR₁ := (Complex.reCLM.integrable_comp hZ).sub (integrable_const (1:ℝ))
  refine ⟨hF,?_,?_⟩
  · calc
      _ ≤ ∫ x, ‖Z x-1‖+(1-c x) ∂μ :=
        integral_mono hF₁.norm (hZ₁.norm.add hC)
          (fun x ↦ norm_real_cutoff_mul_sub_one_le (c x) (hcI x) (Z x))
      _ ≤ _ := by
        rw [integral_add hZ₁.norm hC]
        exact add_le_add_left hZL _
  · have hf : Integrable (fun x ↦ |(F x).re-1|) μ :=
      hFR.norm.congr (ae_of_all _ (fun x ↦ Real.norm_eq_abs _))
    have hz : Integrable (fun x ↦ |(Z x).re-1|) μ :=
      hZR₁.norm.congr (ae_of_all _ (fun x ↦ Real.norm_eq_abs _))
    calc
      _ ≤ ∫ x, |(Z x).re-1|+(1-c x) ∂μ :=
        integral_mono hf (hz.add hC)
          (fun x ↦ abs_re_real_cutoff_mul_sub_one_le (c x) (hcI x) (Z x))
      _ ≤ _ := by
        rw [integral_add hz hC]
        exact add_le_add_left hZR _

end NHBandPoisson
