module

public import NHBandPoisson.RingMassPathClipping
public import NHBandPoisson.BoundedJointResampling
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! A scalar resampling error controls independence in the joint
profile limit. Clipping errors are controlled by the profile norm. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory
open scoped NNReal Topology

namespace NHBandPoisson

local notation "Path" => C(unitInterval, ℝ)

def profileScalarResamplingTest (Z : Path → ℝ) (γ : Measure ℝ)
    (H : Path × ℝ → ℝ) (f : Path) : ℝ :=
  H (f,Z f)-∫ x, H (f,x) ∂γ

theorem measurable_profileScalarResamplingTest {Z : Path → ℝ} (hZ : Measurable Z)
    (γ : Measure ℝ) [SFinite γ] {H : Path × ℝ → ℝ} (hH : Measurable H) :
    Measurable (profileScalarResamplingTest Z γ H) :=
  (hH.comp (measurable_id.prodMk hZ)).sub hH.stronglyMeasurable.integral_prod_right'.measurable

theorem abs_profileScalarResamplingTest_le (Z : Path → ℝ) (γ : Measure ℝ) [IsProbabilityMeasure γ]
    {H : Path × ℝ → ℝ} {B : ℝ} (hB : ∀ p, |H p| ≤ B) (f : Path) :
    |profileScalarResamplingTest Z γ H f| ≤ 2*B :=
  (abs_sub _ _).trans ((add_le_add (hB _)
    (abs_integral_le_bound_of_forall_abs_le γ (fun _ ↦ hB _))).trans_eq (by ring))

theorem abs_integral_profileScalarResamplingTest_sub_clipped_le
    {Z : Path → ℝ} (hZ : Measurable Z) (γ : Measure ℝ) [IsProbabilityMeasure γ]
    (P : Measure Path) [IsProbabilityMeasure P]
    {M B : ℝ} (hM : 0 < M) (hB : 0 ≤ B)
    {H : Path × ℝ → ℝ} (hH : Measurable H) (hHB : ∀ p, |H p| ≤ B)
    (hMom : Integrable (fun f ↦ ‖f‖^2) P) :
    let H' (p : Path × ℝ) := H (clipRingMassPath M p.1,p.2)
    |(∫ f, profileScalarResamplingTest Z γ H f ∂P)-
      (∫ f, profileScalarResamplingTest Z γ H' f ∂P)| ≤
      (4*B/M^2)*(∫ f, ‖f‖^2 ∂P) := by
  intro H'
  let G := profileScalarResamplingTest Z γ H
  let G' := profileScalarResamplingTest Z γ H'
  have hH' : Measurable H' := hH.comp
    (((lipschitzWith_clipRingMassPath M).continuous.measurable.comp measurable_fst).prodMk measurable_snd)
  have hG : Measurable G := measurable_profileScalarResamplingTest hZ γ hH
  have hG' : Measurable G' := measurable_profileScalarResamplingTest hZ γ hH'
  have hGB (f : Path) : |G f| ≤ 2*B := abs_profileScalarResamplingTest_le Z γ hHB f
  have hG'B (f : Path) : |G' f| ≤ 2*B := abs_profileScalarResamplingTest_le Z γ
    (fun p ↦ hHB (clipRingMassPath M p.1,p.2)) f
  change |(∫ f, G f ∂P)-(∫ f, G' f ∂P)| ≤ _
  rw [← integral_sub (integrable_of_measurable_abs_le hG hGB) (integrable_of_measurable_abs_le hG' hG'B),
    ← Real.norm_eq_abs,← integral_const_mul]
  refine norm_integral_le_of_norm_le (hMom.const_mul _) (ae_of_all _ fun f ↦ ?_)
  rw [Real.norm_eq_abs]
  by_cases hf : ‖f‖ ≤ M
  · simp only [G,G',profileScalarResamplingTest,H',clipRingMassPath_eq_self hf,sub_self,abs_zero]
    positivity
  · have hSq : M^2 ≤ ‖f‖^2 := pow_le_pow_left₀ hM.le (le_of_not_ge hf) 2
    calc
      _ ≤ 2*B+2*B := (abs_sub _ _).trans (add_le_add (hGB f) (hG'B f))
      _ = (4*B/M^2)*M^2 := by rw [div_mul_cancel₀ _ (pow_ne_zero _ hM.ne')]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hSq (by positivity)

theorem integral_profileScalarResamplingTest (P : ProbabilityMeasure Path) (γ : ProbabilityMeasure ℝ)
    {Z : Path → ℝ} (hZ : Measurable Z)
    {H : Path × ℝ → ℝ} (hH : Measurable H) {B : ℝ} (hHB : ∀ p, |H p| ≤ B) :
    (∫ f, profileScalarResamplingTest Z (γ : Measure ℝ) H f ∂(P : Measure Path)) =
      (∫ p, H p ∂(P.map (fun f ↦ (f,Z f)) : Measure (Path × ℝ)))-
      (∫ p, H p ∂(P.prod γ : Measure (Path × ℝ))) := by
  let μ := (P : Measure Path)
  let η := (γ : Measure ℝ)
  let F (f : Path) := (f,Z f)
  let A (f : Path) := ∫ x, H (f,x) ∂η
  have hF : Measurable F := measurable_id.prodMk hZ
  have hA : Measurable A := hH.stronglyMeasurable.integral_prod_right'.measurable
  have hAI : Integrable A μ := integrable_of_measurable_abs_le hA
    (fun f ↦ abs_integral_le_bound_of_forall_abs_le η (fun x ↦ hHB (f,x)))
  have hQI : Integrable H (μ.prod η) := integrable_of_measurable_abs_le hH hHB
  have hHI : Integrable (H ∘ F) μ := integrable_of_measurable_abs_le (hH.comp hF) (fun f ↦ hHB (F f))
  change (∫ f, (H ∘ F) f-A f ∂μ) = (∫ p, H p ∂μ.map F)-(∫ p, H p ∂μ.prod η)
  rw [integral_map hF.aemeasurable hH.aestronglyMeasurable,integral_prod _ hQI,integral_sub hHI hAI]
  rfl

set_option maxHeartbeats 7200000 in
theorem tendsto_profileScalarJointLaw_of_resampling
    (P : ℕ → ProbabilityMeasure Path) {Q : ProbabilityMeasure Path}
    (hQ : Tendsto P atTop (𝓝 Q)) (γ : ProbabilityMeasure ℝ)
    (Z : ℕ → Path → ℝ) (hZ : ∀ n, Measurable (Z n))
    (hErr : ∀ {H : Path × ℝ → ℝ} {K : ℝ≥0} {B : ℝ}, LipschitzWith K H → (∀ p, |H p| ≤ B) →
      Tendsto (fun n ↦ ∫ f, profileScalarResamplingTest (Z n) (γ : Measure ℝ) H f ∂(P n : Measure Path))
        atTop (𝓝 0)) :
    Tendsto (fun n ↦ (P n).map (fun f ↦ (f,Z n f))) atTop (𝓝 (Q.prod γ)) := by
  have hProd : Tendsto (fun n ↦ (P n).prod γ) atTop (𝓝 (Q.prod γ)) :=
    (ProbabilityMeasure.continuous_prod.tendsto _).comp (hQ.prodMk_nhds tendsto_const_nhds)
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  intro H hHB hHL
  obtain ⟨K,hK⟩ := hHL
  let H₀ : BoundedContinuousFunction (Path × ℝ) ℝ := ⟨⟨H,hK.continuous⟩,hHB⟩
  have hB (p : Path × ℝ) : |H p| ≤ ‖H₀‖ := by
    change |H₀ p| ≤ ‖H₀‖
    rw [← Real.norm_eq_abs]
    exact H₀.norm_coe_le_norm p
  have hI := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hProd H₀
  have hE := (hErr hK hB).congr fun n ↦ integral_profileScalarResamplingTest (P n) γ (hZ n) hK.continuous.measurable hB
  have h := hE.add hI
  rw [zero_add] at h
  exact h.congr fun n ↦ sub_add_cancel _ _

end NHBandPoisson
