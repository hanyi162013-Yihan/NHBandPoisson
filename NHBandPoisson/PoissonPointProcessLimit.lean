module

public import NHBandPoisson.PlanarLaplaceConvergence
public import NHBandPoisson.PlanarPoissonLaw

/-! The point-process corollary of Theorem 1.4, expressed as weak
convergence of the laws of the unfolded eigenvalue counting measures. -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology CompactlySupported

namespace NHBandPoisson

noncomputable section

/-- The law of a scaled spectrum as a planar counting measure. -/
def scaledBandSpectralPointProcessLaw {W L : ℕ} (μ : Measure (BandMatrix W L))
    [IsProbabilityMeasure μ] (s : ℝ) (z : ℂ) : ProbabilityMeasure PlanarVagueMeasure :=
  let X (A : BandMatrix W L) := fun j ↦ (s:ℂ)*(orderedEigenvalues A j-z)
  ⟨μ.map (PlanarVagueMeasure.ofFinite ∘ X),inferInstance⟩

theorem integral_scaledBandSpectralPointProcessLaw_laplace {W L : ℕ}
    (μ : Measure (BandMatrix W L)) [IsProbabilityMeasure μ] (s : ℝ) (z : ℂ)
    (f : PlanarLaplaceTest) :
    (∫ p,(PlanarVagueMeasure.laplace p f : ℝ) ∂scaledBandSpectralPointProcessLaw μ s z)=
      ∫ A,Real.exp (-(∑ j,f.val ((s:ℂ)*(orderedEigenvalues A j-z)))) ∂μ := by
  let X (A : BandMatrix W L) := fun j ↦ (s:ℂ)*(orderedEigenvalues A j-z)
  have hX : Measurable X := measurable_pi_iff.mpr fun j ↦
    (measurable_orderedEigenvalues.eval (a:=j)).sub_const z |>.const_mul (s:ℂ)
  have hp : Continuous (fun p : PlanarVagueMeasure ↦ (PlanarVagueMeasure.laplace p f : ℝ)) :=
    continuous_subtype_val.comp ((continuous_apply f).comp PlanarVagueMeasure.continuous_laplace)
  change (∫ p,(PlanarVagueMeasure.laplace p f : ℝ) ∂μ.map (PlanarVagueMeasure.ofFinite ∘ X))=_
  rw [integral_map (PlanarVagueMeasure.continuous_ofFinite.measurable.comp hX).aemeasurable
    hp.aestronglyMeasurable]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun A ↦ by
    change Real.exp (-(PlanarVagueMeasure.testIntegral f.val (PlanarVagueMeasure.ofFinite _)))=_
    rw [PlanarVagueMeasure.testIntegral_ofFinite]

/-- The law of the unfolded periodic spectrum as a planar counting measure. -/
def ringSpectralPointProcessLaw (ν : ℕ → ℂ → ℝ) (W L : ℕ) (z : ℂ) :
    ProbabilityMeasure PlanarVagueMeasure :=
  scaledBandSpectralPointProcessLaw (matrixLaw W L) (Real.sqrt (((W*L:ℕ):ℝ)*ν W z)) z

theorem integral_ringSpectralPointProcessLaw_laplace (ν : ℕ → ℂ → ℝ) (W L : ℕ) (z : ℂ)
    (f : PlanarLaplaceTest) :
    (∫ p,(PlanarVagueMeasure.laplace p f : ℝ) ∂ringSpectralPointProcessLaw ν W L z)=
      ringSpectralLaplace ν W L z f.val :=
  integral_scaledBandSpectralPointProcessLaw_laplace _ _ _ f

/-- Convergence in law to the unit-intensity planar Poisson process for
every sequence of centers in a fixed closed bulk disk. -/
def BulkPoissonPointProcessLimit (ν : ℕ → ℂ → ℝ) : Prop :=
  ∀ δ : ℝ, 0<δ → δ<1 → ∀ (W L : ℕ → ℕ) (z : ℕ → ℂ),
    (∀ n, 1≤W n) → (∀ n, 4≤L n) → (∀ n, z n∈bulk δ) →
    Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ (W n : ℝ)*Real.log (((W n*L n:ℕ):ℝ))^(3/2:ℝ)/
      Real.sqrt ((W n*L n:ℕ):ℝ)) atTop (𝓝 0) →
    Tendsto (fun n ↦ ringSpectralPointProcessLaw ν (W n) (L n) (z n))
      atTop (𝓝 unitPlanarPoissonLaw)

theorem bulkPoissonPointProcessLimit_of_uniformLaplace {ν : ℕ → ℂ → ℝ}
    (h : ∀ δ : ℝ, 0<δ → δ<1 → ∀ (W L : ℕ → ℕ),
      (∀ n, 1≤W n) → (∀ n, 4≤L n) →
      Tendsto (fun n ↦ W n*L n) atTop atTop →
      Tendsto (fun n ↦ (W n : ℝ)*Real.log (((W n*L n:ℕ):ℝ))^(3/2:ℝ)/
        Real.sqrt ((W n*L n:ℕ):ℝ)) atTop (𝓝 0) →
      ∀ f : ℂ → ℝ, Continuous f → HasCompactSupport f → (∀ w, 0≤f w) →
        TendstoUniformlyOn (fun n w ↦ ringSpectralLaplace ν (W n) (L n) w f)
          (fun _ ↦ unitPlanarPoissonLaplace f) atTop (bulk δ)) :
    BulkPoissonPointProcessLimit ν := by
  intro δ hδ hδ' W L z hW hL hz hN hScale
  apply PlanarVagueMeasure.tendsto_of_laplace unitPlanarPoissonLaw_innerRegular
  intro f
  simp_rw [integral_ringSpectralPointProcessLaw_laplace,integral_unitPlanarPoissonLaw_laplace]
  have hU := h δ hδ hδ' W L hW hL hN hScale f.val f.val.continuous f.val.hasCompactSupport f.property
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hU) ε hε] with n hn
  simpa only [dist_comm] using hn (z n) (hz n)

theorem theorem1_4_pointProcess_of_laplace (h : Theorem1_4) :
    ∃ ν : ℕ → ℂ → ℝ, IsBulkMeanDensity ν ∧ BulkPoissonPointProcessLimit ν := by
  obtain ⟨ν,hν,h⟩ := h
  exact ⟨ν,hν,bulkPoissonPointProcessLimit_of_uniformLaplace (fun δ hδ hδ' ↦ (h δ hδ hδ').2)⟩

end

end NHBandPoisson
