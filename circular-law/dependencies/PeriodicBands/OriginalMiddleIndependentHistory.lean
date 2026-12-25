module

public import PeriodicBands.MiddleComparisonMeasurability

/-! # The middle comparison after arbitrary independent measurable history -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory Filter
open scoped BigOperators Topology ComplexOrder MatrixOrder Matrix.Norms.Elementwise
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

theorem originalRectangularNoise_history_measurable {Ω : Type*} [MeasurableSpace Ω] {w : ℕ}
    (θ : Ω → Fin w → Fin w → ℝ) (hθ : Measurable θ) :
    Measurable (fun p : Ω × (Fin w → Fin w → ℝ) => originalRectangularNoise (θ p.1) p.2) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  have hCoeff : Measurable (fun p : Ω × (Fin w → Fin w → ℝ) => θ p.1 i j) :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (hθ.comp measurable_fst))
  have hLabel : Measurable (fun p : Ω × (Fin w → Fin w → ℝ) => p.2 i j) :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_snd)
  exact Complex.continuous_ofReal.measurable.comp ((hCoeff.mul hLabel).div_const (Real.sqrt w))

theorem finite_family_original_middle_ratio_with_independent_history
    {F Ω : Type*} [Fintype F] [Nonempty F] [MeasurableSpace Ω]
    (laws : F → RealEntryLaw) {ell L : ℝ} (hell : 0 < ell) (hL : 0 < L)
    (A : ℕ) (hA : 0 < A) (radius : ℝ) :
    ∃ K C c : ℝ, 0 < K ∧ 0 < C ∧ 0 < c ∧ ∃ ρ : ℕ → ℝ,
      (∀ r, 0 ≤ ρ r) ∧ Tendsto ρ atTop (nhds 0) ∧
      ∀ᶠ r : ℕ in atTop, ∀ w : ℕ, w ≤ A * r →
        ∀ μ : Measure Ω, ∀ _hμ : IsProbabilityMeasure μ,
        ∀ B Cpanel : Ω → Matrix (Fin w) (Fin w) ℂ, Measurable B → Measurable Cpanel →
        ∀ z : Ω → ℂ, Measurable z → ∀ P Q R S : Ω → Matrix (Fin w) (Fin r) ℂ,
        Measurable P → Measurable Q → Measurable R → Measurable S →
        ∀ tags : Fin w → Fin w → F, ∀ θ : Ω → Fin w → Fin w → ℝ, Measurable θ →
        (∀ᵐ ω ∂μ, IsUnit (B ω) ∧ IsUnit (Cpanel ω) ∧ ‖z ω‖ ≤ radius ∧
          (P ω).conjTranspose * P ω + (Q ω).conjTranspose * Q ω = 1 ∧
          (R ω).conjTranspose * R ω + (S ω).conjTranspose * S ω = 1 ∧
          ((Q ω).conjTranspose * Q ω).PosDef ∧ ((S ω).conjTranspose * S ω).PosDef ∧
          ∀ i j, θ ω i j ∈ Set.Icc ell L) → ∀ q : ℕ, 0 < q →
        (μ.prod (Measure.pi (fun i => Measure.pi (fun j => (laws (tags i j)).law)))).real
          {p | ((Matrix.fromRows (R p.1) (S p.1)).conjTranspose *
              freshMiddleTransfer (B p.1) (Cpanel p.1) (originalRectangularNoise (θ p.1) p.2) (z p.1) *
                Matrix.fromRows (P p.1) (Q p.1)).det = 0 ∨
            K * q * middlePositiveEnergy (B p.1) (Cpanel p.1) (originalRectangularNoise (θ p.1) p.2) (Q p.1) (S p.1) <
              freshMiddleLogRatio (B p.1) (Cpanel p.1) (originalRectangularNoise (θ p.1) p.2) (z p.1)
                (P p.1) (Q p.1) (R p.1) (S p.1)} ≤
          min 1 (C * Real.exp (-c * q) + C * q * Real.sqrt ((1 + Real.log (r : ℝ)) / r) + ρ r) := by
  obtain ⟨K, C, c, hK, hC, hc, ρ, hρ, hρLimit, hTail⟩ :=
    finite_family_original_middle_log_ratio_tail laws hell hL A hA radius
  refine ⟨K, C, c, hK, hC, hc, ρ, hρ, hρLimit, ?_⟩
  filter_upwards [hTail] with r hTail
  intro w hAspect μ hμ B Cpanel hB hCpanel z hz P Q R S hP hQ hR hS tags θ hθ hGood q hq
  letI : IsProbabilityMeasure μ := hμ
  let ν := Measure.pi (fun i => Measure.pi (fun j => (laws (tags i j)).law))
  let E : Set (Ω × (Fin w → Fin w → ℝ)) :=
    {p | ((Matrix.fromRows (R p.1) (S p.1)).conjTranspose *
        freshMiddleTransfer (B p.1) (Cpanel p.1) (originalRectangularNoise (θ p.1) p.2) (z p.1) *
          Matrix.fromRows (P p.1) (Q p.1)).det = 0 ∨
      K * q * middlePositiveEnergy (B p.1) (Cpanel p.1) (originalRectangularNoise (θ p.1) p.2) (Q p.1) (S p.1) <
        freshMiddleLogRatio (B p.1) (Cpanel p.1) (originalRectangularNoise (θ p.1) p.2) (z p.1)
          (P p.1) (Q p.1) (R p.1) (S p.1)}
  have hNoise := originalRectangularNoise_history_measurable θ hθ
  have hOverlap := freshMiddleOverlap_measurable _ _ _ _ _ _ _ _ (hB.comp measurable_fst)
    (hCpanel.comp measurable_fst) hNoise (hz.comp measurable_fst) (hP.comp measurable_fst)
    (hQ.comp measurable_fst) (hR.comp measurable_fst) (hS.comp measurable_fst)
  have hEnergy := middlePositiveEnergy_measurable _ _ _ _ _ (hB.comp measurable_fst)
    (hCpanel.comp measurable_fst) hNoise (hQ.comp measurable_fst) (hS.comp measurable_fst)
  have hRatio := freshMiddleLogRatio_measurable _ _ _ _ _ _ _ _ (hB.comp measurable_fst)
    (hCpanel.comp measurable_fst) hNoise (hz.comp measurable_fst) (hP.comp measurable_fst)
    (hQ.comp measurable_fst) (hR.comp measurable_fst) (hS.comp measurable_fst)
  have hE : MeasurableSet E := (measurableSet_eq_fun hOverlap measurable_const).union
    (measurableSet_lt (hEnergy.const_mul (K * q)) hRatio)
  rw [product_event_real_eq_integral_sections μ ν hE]
  have hPoint : ∀ᵐ ω ∂μ, ν.real {x | (ω, x) ∈ E} ≤
      min 1 (C * Real.exp (-c * q) + C * q * Real.sqrt ((1 + Real.log (r : ℝ)) / r) + ρ r) := by
    filter_upwards [hGood] with ω hω
    rcases hω with ⟨hBω, hCω, hzω, hVω, hWω, hQω, hSω, hθω⟩
    exact hTail w hAspect (B ω) (Cpanel ω) hBω hCω (z ω) hzω (P ω) (Q ω) (R ω) (S ω)
      hVω hWω hQω hSω tags (θ ω) hθω q hq
  have h := integral_mono_ae (section_probability_integrable μ ν hE) (integrable_const _) hPoint
  simpa only [integral_const, probReal_univ, one_smul] using! h

end PeriodicBands
