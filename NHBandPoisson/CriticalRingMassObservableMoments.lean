module

public import NHBandPoisson.CriticalRingFiniteMassMomentBounds
public import NHBandPoisson.CriticalRingMassMoments
public import NHBandPoisson.WeakMeasureUniformMoment

/-! Weak critical mass-profile limits also govern expectations of
continuous nonnegative observables of polynomial norm growth. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

private theorem tendsto_integral_of_weak_massProfile_and_normBound
    {P : ℕ → ProbabilityMeasure C(unitInterval, ℝ)} {R : ProbabilityMeasure C(unitInterval, ℝ)}
    (hWeak : Tendsto P atTop (𝓝 R))
    (hPI : ∀ n p, Integrable (fun f ↦ ‖f‖^p) (P n : Measure C(unitInterval, ℝ)))
    (hRI : ∀ p, Integrable (fun f ↦ ‖f‖^p) (R : Measure C(unitInterval, ℝ)))
    {G : C(unitInterval, ℝ) → ℝ} (hG : Continuous G) (hG₀ : ∀ f, 0 ≤ G f)
    {C : ℝ} (p : ℕ) (hGdom : ∀ f, G f ≤ C*(1+‖f‖^p))
    {B : ℝ} (hB : ∀ᶠ n in atTop, (∫ f, ‖f‖^(p*2) ∂(P n : Measure C(unitInterval, ℝ))) ≤ B) :
    Tendsto (fun n ↦ ∫ f, G f ∂(P n : Measure C(unitInterval, ℝ))) atTop
      (𝓝 (∫ f, G f ∂(R : Measure C(unitInterval, ℝ)))) := by
  let X := C(unitInterval, ℝ)
  have hI (μ : ProbabilityMeasure X) (hμ : Integrable (fun f ↦ ‖f‖^p) (μ : Measure X)) :
      Integrable G (μ : Measure X) :=
    (((integrable_const (1:ℝ)).add hμ).const_mul C).mono' hG.measurable.aestronglyMeasurable
      (ae_of_all _ fun f ↦ by rw [Real.norm_of_nonneg (hG₀ f)]; exact hGdom f)
  apply tendsto_integral_of_weakProbability_of_eventually_square_bound hWeak hG hG₀
    (hI R (hRI p)) (fun n ↦ hI (P n) (hPI n p)) (B := 2*C^2*(1+B))
  filter_upwards [hB] with n hn
  let μ := (P n : Measure X)
  let g (f : X) := 2*C^2*(1+‖f‖^(p*2))
  have hDom (f : X) : (G f)^2 ≤ g f := by
    have h := pow_le_pow_left₀ (hG₀ f) (hGdom f) 2
    refine h.trans ?_
    unfold g
    rw [mul_pow,pow_mul,show 2*C^2*(1+(‖f‖^p)^2) = C^2*(2*(1+(‖f‖^p)^2)) by ring]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    nlinarith only [sq_nonneg (1-‖f‖^p)]
  have hg : Integrable g μ := ((integrable_const (1:ℝ)).add (hPI n (p*2))).const_mul _
  have hSq : Integrable (fun f ↦ (G f)^2) μ :=
    hg.mono' (hG.measurable.pow_const 2).aestronglyMeasurable (ae_of_all _ fun f ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hDom f)
  refine ⟨hSq,(integral_mono hSq hg hDom).trans ?_⟩
  unfold g
  rw [integral_const_mul,integral_add (integrable_const _) (hPI n (p*2)),integral_const,probReal_univ,one_smul]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hn) (by positivity)

theorem tendsto_integral_criticalRingScaledBlockMassPath_of_weakLimit
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (hz : ∀ n, ‖z n‖ ≤ 1) (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {ratio B : ℝ} (hRatioPos : 0 < ratio) (hB : 0 ≤ B)
    (hRatio : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ)) atTop (𝓝 ratio))
    (hEnergy : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)*‖z n‖^2 ≤ B)
    (left : Bool) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) {R : ProbabilityMeasure C(unitInterval, ℝ)}
    (hLimit :
      let P (n : ℕ) := (if left then leftEigenlineIncrementLaw (m n) (k n) (hk n) (z n)
        else rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n)).map
        (ringScaledBlockMassReadout (k n+1) ((m n+2:ℕ):ℝ))
      Tendsto (P ∘ ψ) atTop (𝓝 R))
    {G : C(unitInterval, ℝ) → ℝ} (hG : Continuous G) (hG₀ : ∀ f, 0 ≤ G f)
    {C : ℝ} (p : ℕ) (hGdom : ∀ f, G f ≤ C*(1+‖f‖^p)) :
    let P (n : ℕ) := (if left then leftEigenlineIncrementLaw (m n) (k n) (hk n) (z n)
      else rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n)).map
      (ringScaledBlockMassReadout (k n+1) ((m n+2:ℕ):ℝ))
    Tendsto (fun n ↦ ∫ f, G f ∂(P (ψ n) : Measure C(unitInterval, ℝ))) atTop
      (𝓝 (∫ f, G f ∂(R : Measure C(unitInterval, ℝ)))) := by
  intro P
  have hA : 0 < ratio+1 := by positivity
  have hBound : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ ratio+1 :=
    (hRatio.eventually (Iio_mem_nhds (lt_add_of_pos_right _ zero_lt_one))).mono fun _ hn ↦ hn.le
  have hRP := exists_eventually_integral_norm_pow_rightEigenlineScaledBlockMass_le
    m k z hk hK hz hWidth hA hB hBound hEnergy (p*2)
  have hLP := exists_eventually_integral_norm_pow_leftEigenlineScaledBlockMass_le
    m k z hk hK hz hWidth hA hB hBound hEnergy (p*2)
  have hMom : ∃ K > (0:ℝ), ∀ᶠ n in atTop, (∫ f, ‖f‖^(p*2) ∂(P n : Measure C(unitInterval, ℝ))) ≤ K := by
    cases left
    · simpa [P] using hRP
    · simpa [P] using hLP
  obtain ⟨K,_,hKbound⟩ := hMom
  have hLimit' := exists_event_comparison_and_moments_of_criticalMassProfile_weakLimit
    m k z hk hK hz hWidth hRatioPos hB hRatio hEnergy hψ (R := R) (by
      cases left
      · exact Or.inl (by simpa [P] using hLimit)
      · exact Or.inr (by simpa [P] using hLimit))
  obtain ⟨_,_,_,hRI⟩ := hLimit'
  have hPI (n d : ℕ) : Integrable (fun f ↦ ‖f‖^d) (P (ψ n) : Measure C(unitInterval, ℝ)) :=
    integrable_norm_pow_map_ringScaledBlockMassReadout (k (ψ n)) (by positivity) _ d
  exact tendsto_integral_of_weak_massProfile_and_normBound
    (show Tendsto (P ∘ ψ) atTop (𝓝 R) from hLimit) hPI (fun d ↦ (hRI d).1)
    hG hG₀ p hGdom (hψ.tendsto_atTop.eventually hKbound)

end NHBandPoisson
