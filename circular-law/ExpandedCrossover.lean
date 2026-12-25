module

public import ExpandedCriticalDensity
public import PoissonInterpolation
public import NHBandPoisson.ExpandedCrossoverWindows

/-! The critical family in Theorem 1.8. We use a single choice of
probability law at all times. At positive time it is characterized by
the total variation limits of finite spectra. The Ginibre and Poisson
limits are stated as limits in the real time variable. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson

open PlanarVagueMeasure

/-- The four defining properties of the process at each positive time. -/
def ExpandedCriticalProcess (ν : ProbabilityMeasure PlanarVagueMeasure) : Prop :=
  (∀ z : ℂ, ν.map (PlanarVagueMeasure.translate z) = ν) ∧
  (∀ a : Circle, ν.map (mapProper (rotation a).toHomeomorph.isProperMap) = ν) ∧
  (∀ᵐ p ∂(ν : Measure PlanarVagueMeasure), expandedSimplePointMeasure p) ∧
  ∀ B : Set ℂ, MeasurableSet B → Bornology.IsBounded B →
    Integrable (fun p : PlanarVagueMeasure ↦ p.measure.real B) (ν : Measure PlanarVagueMeasure) ∧
    (∫ p : PlanarVagueMeasure, p.measure.real B ∂ν) = volume.real B * Real.pi⁻¹

theorem expanded_critical_process {s : ℝ} (hs : 0 < s) :
    ExpandedCriticalProcess (crossoverFiniteTimeLaw s) := by
  rw [crossoverFiniteTimeLaw,dite_eq_left hs]
  have h := isCrossoverCenterPointProcessLaw hs
  refine ⟨h.translate_eq hs,h.rotate_eq hs,h.ae_simple hs,?_⟩
  intro B hB hb
  refine ⟨?_,h.integral_boundedWindowMass hs hB hb⟩
  simpa only [pow_one] using h.integrable_windowMass_pow hs hB hb 1

private theorem expanded_critical_pred {x : ℕ→ℕ} (hx : Tendsto x atTop atTop) :
    Tendsto (fun n ↦ x n - 1) atTop atTop := by
  apply Filter.tendsto_atTop.mpr
  intro r
  filter_upwards [hx.eventually_ge_atTop (r+1)] with n hn
  omega

theorem expanded_theorem1_8a {τ : ℝ} (hτ : 0 < τ) (W L : ℕ → ℕ)
    (hW : Tendsto W atTop atTop) (hL : Tendsto L atTop atTop)
    (hA : Tendsto (fun n ↦ (L n:ℝ)/(W n:ℝ)) atTop (𝓝 τ))
    (a : ℕ→ℂ) (a₀ : ℂ) (ha₀ : ‖a₀‖<1) (ha : Tendsto a atTop (𝓝 a₀)) :
    ∃ hσ : 0 < τ/(1-‖a₀‖^2),
      (∀ j : ℕ, ExpandedCriticalDensity W L a j hσ) ∧
      ∀ B : Set ℂ, MeasurableSet B → Bornology.IsBounded B →
        Tendsto (fun n ↦ crossoverWindowDistance B
          (scaledBandSpectralPointProcessLaw (matrixLaw (W n) (L n))
            (Real.sqrt ((W n*L n:ℕ):ℝ)) (a n))
          (crossoverFiniteTimeLaw (τ/(1-‖a₀‖^2)))) atTop (𝓝 0) := by
  have hσ : 0 < τ/(1-‖a₀‖^2) := div_pos hτ
    (sub_pos.mpr (by nlinarith [norm_nonneg a₀,mul_pos (sub_pos.mpr ha₀) (show 0<1+‖a₀‖ by positivity)]))
  refine ⟨hσ,expanded_critical_densities hτ W L hW hL hA a a₀ ha₀ ha hσ,?_⟩
  intro B hB hb
  have hw := (critical_crossover_throughout_bulk hτ _ _
    (expanded_critical_pred hL) (expanded_critical_pred hW)
    (expanded_critical_aspect W L hW hL hA) a a₀ ha₀ ha).2.2 hB hb
  apply hw.congr'
  filter_upwards [hW.eventually_ge_atTop 1,hL.eventually_ge_atTop 1] with n hn hl
  rw [expandedSpectralLaw_eq hn hl,crossoverFiniteTimeLaw,dite_eq_left hσ]
  rfl

private theorem expanded_positive_version {τ : ℕ → ℝ} (ht : ∀ᶠ n in atTop, 0 < τ n) :
    ∃ t : ℕ → ℝ, (∀ n, 0 < t n) ∧ t =ᶠ[atTop] τ := by
  refine ⟨fun n ↦ if 0 < τ n then τ n else 1,fun n ↦ ?_,?_⟩
  · dsimp only
    split <;> first | assumption | norm_num
  · exact ht.mono fun _ h ↦ ite_eq_left h

theorem expanded_theorem1_8b {B : Set ℂ} (hB : MeasurableSet B) (hb : Bornology.IsBounded B) :
    Tendsto (fun s ↦ crossoverWindowDistance B (crossoverFiniteTimeLaw s)
      ginibreReferenceLaw) (𝓝[>] 0) (𝓝 0) := by
  apply Filter.tendsto_iff_seq_tendsto.mpr
  intro τ hτ
  obtain ⟨ht,hpos⟩ := tendsto_nhdsWithin_iff.mp hτ
  obtain ⟨s,hs,he⟩ := expanded_positive_version (τ:=τ) hpos
  apply (tendsto_tvDist_crossoverCenterPointProcessLaw_ginibre s hs
    (ht.congr' he.symm) hB hb).congr'
  filter_upwards [he] with n hn
  simp only [Function.comp_apply,← hn,crossoverFiniteTimeLaw,dite_eq_left (hs n)]
  rfl

theorem expanded_critical_poisson :
    Tendsto crossoverFiniteTimeLaw atTop (𝓝 piInversePlanarPoissonLaw) := by
  apply Filter.tendsto_iff_seq_tendsto.mpr
  intro τ hτ
  obtain ⟨s,hs,he⟩ := expanded_positive_version (hτ.eventually_gt_atTop 0)
  apply (expanded_theorem1_8c s hs (hτ.congr' he.symm)).1.congr'
  filter_upwards [he] with n hn
  simp only [Function.comp_apply,← hn,crossoverFiniteTimeLaw,dite_eq_left (hs n)]

theorem expanded_critical_poisson_counts {I : Type} [Fintype I] (B : I → Set ℂ)
    (hB : ∀ i, MeasurableSet (B i)) (hb : ∀ i, Bornology.IsBounded (B i))
    (hNull : ∀ i, volume (frontier (B i))=0)
    (hDis : ∀ i j, i≠j → volume (B i ∩ B j)=0) :
    Tendsto (fun s ↦ countWassersteinOne
      (crossoverCountReadoutLaw (crossoverFiniteTimeLaw s) B hB : Measure (I → ℕ))
      (Measure.pi (fun i ↦ poissonMeasure ((Real.pi⁻¹).toNNReal*(volume (B i)).toNNReal))))
        atTop (𝓝 0) := by
  apply Filter.tendsto_iff_seq_tendsto.mpr
  intro τ hτ
  obtain ⟨s,hs,he⟩ := expanded_positive_version (hτ.eventually_gt_atTop 0)
  apply ((expanded_theorem1_8c s hs (hτ.congr' he.symm)).2 B hB hb hNull hDis).congr'
  filter_upwards [he] with n hn
  simp only [Function.comp_apply,← hn,crossoverFiniteTimeLaw,dite_eq_left (hs n)]

/-- One family, including both endpoints. Positive times are identified
uniquely by the center spectral laws. The count statement includes all
bounded continuity windows with pairwise null intersections. -/
structure ExpandedTheorem1_8 (X : ℝ → ProbabilityMeasure PlanarVagueMeasure) : Prop where
  law : ∀ s, 0 < s → IsCrossoverCenterPointProcess s (X s) ∧ ExpandedCriticalProcess (X s)
  critical : ∀ τ : ℝ, 0 < τ → ∀ W L : ℕ → ℕ,
    Tendsto W atTop atTop → Tendsto L atTop atTop →
    Tendsto (fun n ↦ (L n:ℝ)/(W n:ℝ)) atTop (𝓝 τ) →
    ∀ a : ℕ → ℂ, ∀ a₀ : ℂ, ‖a₀‖ < 1 → Tendsto a atTop (𝓝 a₀) →
    ∃ hσ : 0 < τ/(1-‖a₀‖^2),
      (∀ j : ℕ, ExpandedCriticalDensity W L a j hσ) ∧
      ∀ B : Set ℂ, MeasurableSet B → Bornology.IsBounded B →
        Tendsto (fun n ↦ crossoverWindowDistance B
          (scaledBandSpectralPointProcessLaw (matrixLaw (W n) (L n))
            (Real.sqrt ((W n*L n:ℕ):ℝ)) (a n))
          (X (τ/(1-‖a₀‖^2)))) atTop (𝓝 0)
  zero : X 0 = ginibreReferenceLaw
  ginibre : ∀ B : Set ℂ, MeasurableSet B → Bornology.IsBounded B →
    Tendsto (fun s ↦ crossoverWindowDistance B (X s) ginibreReferenceLaw) (𝓝[>] 0) (𝓝 0)
  poisson : Tendsto X atTop (𝓝 piInversePlanarPoissonLaw)
  counts : ∀ {I : Type} [Fintype I] (B : I → Set ℂ) (hB : ∀ i, MeasurableSet (B i)),
    (∀ i, Bornology.IsBounded (B i)) → (∀ i, volume (frontier (B i))=0) →
    (∀ i j, i≠j → volume (B i ∩ B j)=0) →
    Tendsto (fun s ↦ countWassersteinOne
      (crossoverCountReadoutLaw (X s) B hB : Measure (I → ℕ))
      (Measure.pi (fun i ↦ poissonMeasure ((Real.pi⁻¹).toNNReal*(volume (B i)).toNNReal))))
        atTop (𝓝 0)

theorem expanded_theorem1_8 : ExpandedTheorem1_8 crossoverFiniteTimeLaw where
  law _ hs := ⟨by
    rw [crossoverFiniteTimeLaw,dite_eq_left hs]
    exact isCrossoverCenterPointProcessLaw hs,expanded_critical_process hs⟩
  critical _ hτ := expanded_theorem1_8a hτ
  zero := by simp [crossoverFiniteTimeLaw]
  ginibre _ := expanded_theorem1_8b
  poisson := expanded_critical_poisson
  counts := expanded_critical_poisson_counts

theorem ExpandedTheorem1_8.unique_nonneg {X Y : ℝ → ProbabilityMeasure PlanarVagueMeasure}
    (hx : ExpandedTheorem1_8 X) (hy : ExpandedTheorem1_8 Y) :
    EqOn X Y (Ici 0) := by
  intro s hs
  rcases (show 0 ≤ s from hs).eq_or_lt with he|hs
  · subst s
    exact hx.zero.trans hy.zero.symm
  · exact (existsUnique_crossoverCenterPointProcess hs).unique (hx.law s hs).1 (hy.law s hs).1

end NHBandPoisson

