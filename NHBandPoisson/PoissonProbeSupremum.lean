module

public import NHBandPoisson.PoissonProbeActionMean
public import NHBandPoisson.ColumnPathDisk

/-! The remaining upper derivative test in Section 7.2, Steps 3–4.
The larger disk for pole exclusion leaves room for the submean inequality. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal Matrix Classical

namespace NHBandPoisson

variable {W n : ℕ}

/-- Exceptional free rows when the quotient is analytic on the double disk. -/
def poissonProbeSupEvent (i : Site W n) (ρ A : ℝ) (q : ℂ × BandMatrix W n) :
    Set (OpenRowColumns i → ℂ) :=
  {b | (∀ u ∈ ball q.1 (2 * ρ), (q.2.updateRow i (poissonProbeRow i b)).charpoly.eval u ≠ 0) ∧
       ∃ u ∈ ball q.1 ρ, A * W < ‖deriv (poissonRowRatio q.2 i (poissonProbeRow i b)) u‖}

private theorem probe_measure_one_le_lintegral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F : X → ℝ≥0∞} (hF : Measurable F) :
    μ {x | 1 ≤ F x} ≤ ∫⁻ x, F x ∂μ := by
  simpa using meas_ge_le_lintegral_div (μ := μ) hF.aemeasurable one_ne_zero ENNReal.one_ne_top

theorem poissonMissingProbe_le (hW : 0 < W) {α A : ℝ} (hα : 0 < α) (hA : 0 < A)
    (p : OpenSpectralSample W n) (i : Site W n)
    (hm : (principalMinor (shiftedBandMatrix p.1 (orderedEigenvalues p.1 p.2)) i).det ≠ 0)
    (hmiss : ¬PoissonRowProbe p i α A) :
    let q := (orderedEigenvalues p.1 p.2,p.1)
    let ρ := poissonProbeRadius W n α
    1 ≤ poissonPoleCount i (2 * ρ) q + poissonActionMean i A q +
      poissonProbeRowLaw i (poissonProbeSupEvent i ρ A q) := by
  intro q ρ
  let μ := poissonProbeRowLaw i
  let f (b : OpenRowColumns i → ℂ) :=
    ENNReal.ofReal (eigenvalueCountIn (p.1.updateRow i (poissonProbeRow i b)) (ball q.1 (2 * ρ)) : ℝ)
  let g := poissonActionCharge i A q
  have hf : Measurable f := ENNReal.measurable_ofReal.comp
    ((measurable_eigenvalueCountIn_real measurableSet_ball).comp
      (Continuous.matrix_updateRow i continuous_const (continuous_poissonProbeRow i)).measurable)
  have hg : Measurable g := measurable_poissonActionCharge _ _ _
  have hsub : univ ⊆ ({b | 1 ≤ f b} ∪ {b | 1 ≤ g b}) ∪ poissonProbeSupEvent i ρ A q := by
    intro b _
    by_cases hcount : eigenvalueCountIn (p.1.updateRow i (poissonProbeRow i b)) (ball q.1 (2 * ρ)) = 0
    · have hp := (poissonPoleCount_zero_iff _ _ _).mp hcount
      by_cases h : A * Real.sqrt (poissonSampleMark p i) <
          ‖poissonReplacementAction p.1 i (poissonProbeRow i b) q.1‖
      · exact Or.inl (Or.inr (poissonActionCharge_ge_one hW hA p i b hm h))
      · refine Or.inr ⟨hp,?_⟩
        by_contra! hsmall
        apply hmiss
        have hρ : 0 ≤ ρ := by unfold ρ poissonProbeRadius; positivity
        exact ⟨poissonProbeRow i b,poissonProbeRow_supported i b,
          fun u hu ↦ hp u (ball_subset_ball (by linarith : ρ ≤ 2 * ρ) hu),
          le_of_not_gt h,hsmall⟩
    · refine Or.inl (Or.inl ?_)
      change 1 ≤ f b
      unfold f
      rw [ENNReal.ofReal_natCast]
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hcount)
  have h₁ : μ {b | 1 ≤ f b} ≤ poissonPoleCount i (2 * ρ) q :=
    probe_measure_one_le_lintegral hf
  have h₂ : μ {b | 1 ≤ g b} ≤ poissonActionMean i A q :=
    (probe_measure_one_le_lintegral hg).trans_eq (lintegral_poissonActionCharge i A q)
  exact (measure_univ (μ:=μ)).ge.trans ((measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add ((measure_union_le _ _).trans (add_le_add h₁ h₂)) le_rfl)))

/-- Upper derivative tightness under the row-weighted law. The bound
is averaged over rows. The lower derivative estimate is (7.3). -/
def PoissonProbeSupTail : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ η > 0, ∀ α > 0, ∀ A₀ > 0,
    ∃ A ≥ A₀, ∃ W₀ : ℕ, ∀ W n : ℕ, W₀ ≤ W → 1 ≤ W → W ≤ n → n ≤ W ^ 2 →
    ∃ H : Site W n → ℂ × BandMatrix W n → ℝ≥0∞, (∀ i, Measurable (H i)) ∧
      (∀ i q, q.1 ∈ bulk δ → poissonProbeRowLaw i
        (poissonProbeSupEvent i (poissonProbeRadius W n α) A q) ≤ H i q) ∧
      ∀ z ∈ bulk δ, (∑ i, boxRowMarkedDensity (fun p ↦ OpenAdjacent p.1.1 p.2.1) i (H i) z) ≤
        ENNReal.ofReal (η * ((W*n:ℕ):ℝ))

end NHBandPoisson
