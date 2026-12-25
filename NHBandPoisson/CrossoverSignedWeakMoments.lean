module

public import NHBandPoisson.WeakMeasureUniformMoment
public import NHBandPoisson.ObservationTotalVariationLimit

/-! A continuous signed score on a weakly converging law has
convergent means under a uniform second-moment bound. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology ENNReal

namespace NHBandPoisson

theorem tendsto_integral_signed_of_weakProbability_of_square_bound
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {P : ℕ→ProbabilityMeasure X} {Q : ProbabilityMeasure X}
    (hWeak : Tendsto P atTop (𝓝 Q)) {G : X→ℝ} (hG : Continuous G)
    (hQI : Integrable G (Q:Measure X)) {B : ℝ}
    (hMom : ∀ᶠ n in atTop,MemLp G 2 (P n:Measure X) ∧ (∫ x,(G x)^2 ∂(P n:Measure X))≤B) :
    Tendsto (fun n ↦ ∫ x,G x ∂(P n:Measure X)) atTop (𝓝 (∫ x,G x ∂(Q:Measure X))) := by
  let U (x : X) := max (G x) 0
  let V (x : X) := max (-G x) 0
  have hC (F : X→ℝ) (hF : Continuous F) (h₀ : ∀ x,0≤F x) (hFle : ∀ x,F x≤|G x|) :
      Tendsto (fun n ↦ ∫ x,F x ∂(P n:Measure X)) atTop (𝓝 (∫ x,F x ∂(Q:Measure X))) := by
    have hA (x : X) : ‖F x‖≤‖G x‖ := by rw [Real.norm_of_nonneg (h₀ x),Real.norm_eq_abs]; exact hFle x
    have hQI' := hQI.mono hF.measurable.aestronglyMeasurable (ae_of_all _ hA)
    have hLp : ∀ᶠ n in atTop,MemLp F 2 (P n:Measure X) ∧ (∫ x,(F x)^2 ∂(P n:Measure X))≤B := by
      filter_upwards [hMom] with n hn
      have hLp' := hn.1.mono hF.measurable.aestronglyMeasurable (ae_of_all _ hA)
      refine ⟨hLp',?_⟩
      refine (integral_mono hLp'.integrable_sq hn.1.integrable_sq (fun x ↦ ?_)).trans hn.2
      rw [← sq_abs (G x)]
      exact pow_le_pow_left₀ (h₀ x) (hFle x) 2
    exact tendsto_integral_of_weakProbability_of_eventually_integrable_and_square_bound hWeak hF h₀ hQI'
      (hLp.mono fun _ h ↦ h.1.integrable (by norm_num)) (hLp.mono fun _ h ↦ ⟨h.1.integrable_sq,h.2⟩)
  have hU := hC U (hG.max continuous_const) (fun _ ↦ le_max_right _ _)
    (fun x ↦ max_le (le_abs_self _) (abs_nonneg _))
  have hV := hC V (hG.neg.max continuous_const) (fun _ ↦ le_max_right _ _)
    (fun x ↦ max_le (neg_le_abs _) (abs_nonneg _))
  have hE (x : X) : U x-V x=G x := by dsimp only [U,V]; exact max_zero_sub_eq_self _
  have hInt {μ : Measure X} (h : Integrable G μ) : Integrable U μ ∧ Integrable V μ := by
    refine ⟨h.mono (hG.max continuous_const).measurable.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_),
      h.mono (hG.neg.max continuous_const).measurable.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)⟩
    · simpa only [U,Real.norm_of_nonneg (le_max_right (G x) (0:ℝ)),Real.norm_eq_abs] using
        (max_le (le_abs_self (G x)) (abs_nonneg (G x)))
    · simpa only [V,Real.norm_of_nonneg (le_max_right (-G x) (0:ℝ)),Real.norm_eq_abs] using
        (max_le (neg_le_abs (G x)) (abs_nonneg (G x)))
  have hEq {μ : Measure X} (h : Integrable G μ) :
      (∫ x,U x ∂μ)-(∫ x,V x ∂μ)=∫ x,G x ∂μ := by
    rw [← integral_sub (hInt h).1 (hInt h).2]
    simp only [hE]
  have h := hU.sub hV
  rw [hEq hQI] at h
  refine h.congr' ?_
  filter_upwards [hMom] with n hn
  exact hEq (hn.1.integrable (by norm_num))

end NHBandPoisson
