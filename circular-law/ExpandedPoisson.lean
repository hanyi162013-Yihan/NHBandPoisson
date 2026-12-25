module

public import PoissonSiteLimit
public import NHBandPoisson.ExpandedMeanLimit

/-! Definition 1.1 and Theorems 1.2 and 1.3 with a single density.
The finite density is characterized by the mean count of every Borel
set. Its infinite-volume limit determines the unfolding regardless of
the continuous versions chosen in the finite boxes. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Asymptotics
open scoped ENNReal Topology NNReal

namespace NHBandPoisson

universe u

/-- The two density formulas, the quantitative rate, and both Poisson
limits in site units. The supremum in the count assertion includes
the Wasserstein distance and the supremum of count-event errors. -/
structure ExpandedPoissonTheorem (ν : ℕ → ℂ → ℝ) : Prop where
  finite : ∀ W : ℕ, 0 < W → ∃ ρ : ℕ → ℂ → ℝ, IsContinuousRingDensityFamily W ρ
  limit : ∀ W : ℕ, 0 < W → ∀ ρ : ℕ → ℂ → ℝ, IsContinuousRingDensityFamily W ρ →
    ∀ δ : ℝ, 0 < δ → δ < 1 →
      TendstoUniformlyOn ρ (ν W) (atTop ⊓ 𝓟 {m : ℕ | W ∣ m}) (bulk δ) ∧
      ContinuousOn (ν W) (bulk δ)
  positive : ∀ δ : ℝ, 0 < δ → δ < 1 →
    ∃ c > 0, ∀ W : ℕ, 1 ≤ W → ∀ z ∈ bulk δ, c ≤ ν W z
  rate : ExpandedBulkDensityRate ν
  uniform : ∀ δ : ℝ, 0 < δ → δ < 1 →
    TendstoUniformlyOn ν (fun _ ↦ Real.pi⁻¹) atTop (bulk δ)
  laplace : ∀ {ι : Type u} {l : Filter ι} {N W : ι → ℕ} {δ : ℝ},
    0 < δ → δ < 1 → Tendsto N l atTop → (∀ᶠ i in l, 1 ≤ W i ∧ W i ∣ N i) →
    (fun i ↦ (W i : ℝ)) =o[l] (fun i ↦ Real.sqrt (N i : ℝ)) →
    ∀ f : ℂ → ℝ, Continuous f → HasCompactSupport f → (∀ w, 0 ≤ f w) →
    Tendsto (fun i ↦ ⨆ z : bulk δ,
      |(∫ A, Real.exp (-(∑ j, f ((Real.sqrt ((N i:ℝ)*ν (W i) z) : ℂ) *
        (orderedEigenvalues A j - (z:ℂ))))) ∂matrixLaw (W i) (N i / W i)) -
        Real.exp (-(∫ w : ℂ, (1 - Real.exp (-f w))))|) l (𝓝 0)
  processes : ∀ {ι : Type u} {l : Filter ι} {N W : ι → ℕ} {δ : ℝ},
    0 < δ → δ < 1 → Tendsto N l atTop → (∀ᶠ i in l, 1 ≤ W i ∧ W i ∣ N i) →
    (fun i ↦ (W i : ℝ)) =o[l] (fun i ↦ Real.sqrt (N i : ℝ)) →
    ∀ z : ι → ℂ, (∀ᶠ i in l, z i ∈ bulk δ) →
    Tendsto (fun i ↦ scaledBandSpectralPointProcessLaw (matrixLaw (W i) (N i / W i))
      (Real.sqrt ((N i:ℝ)*ν (W i) (z i))) (z i)) l (𝓝 unitPlanarPoissonLaw) ∧
    (Tendsto W l atTop → Tendsto (fun i ↦ scaledBandSpectralPointProcessLaw
      (matrixLaw (W i) (N i / W i)) (Real.sqrt (N i:ℝ)) (z i)) l (𝓝 piInversePlanarPoissonLaw))
  counts : ∀ {ι : Type u} {l : Filter ι} {N W : ι → ℕ} {δ : ℝ},
    0 < δ → δ < 1 → Tendsto N l atTop → (∀ᶠ i in l, 1 ≤ W i ∧ W i ∣ N i) →
    (fun i ↦ (W i : ℝ)) =o[l] (fun i ↦ Real.sqrt (N i : ℝ)) →
    ∀ {I : Type} [Fintype I] (B : I → Set ℂ), (∀ i,MeasurableSet (B i)) →
    (∀ i,Bornology.IsBounded (B i)) → (∀ i,volume (frontier (B i)) = 0) →
    (∀ i j,i ≠ j → volume (B i ∩ B j) = 0) →
    Tendsto (fun i ↦ poissonSiteCountError δ (N i) (W i) B
      (fun z ↦ Real.sqrt ((N i:ℝ)*ν (W i) z)) 1) l (𝓝 0) ∧
    (Tendsto W l atTop → Tendsto (fun i ↦ poissonSiteCountError δ (N i) (W i) B
      (fun _ ↦ Real.sqrt (N i:ℝ)) Real.pi⁻¹) l (𝓝 0))

theorem expanded_poisson_theorem : ExpandedPoissonTheorem.{u} bulkMeanDensityLimit where
  finite _ hw := ⟨_,isContinuousRingDensityFamily_finiteRingDensity hw⟩
  limit _ hw _ hf _ hd hd' := ⟨hf.tendstoUniformlyOn hw hd hd',
    continuousOn_bulkMeanDensityLimit hw hd hd'⟩
  positive _ := expandedBulkDensity_lower
  rate := expandedBulkDensityRate
  uniform _ := expandedBulkDensity_tendstoUniformlyOn
  laplace := by
    intro ι l N W δ hd hd' hn hw h f hf hc hp
    apply (poisson_laplace_site_sup hd hd' hn hw h hf hc hp).congr'
    filter_upwards [hw] with i hi
    simp only [ringSpectralLaplace,unitPlanarPoissonLaplace,Nat.mul_div_cancel' hi.2]
  processes hd hd' hn hw h _ := poisson_process_site_limit hd hd' hn hw h
  counts := by
    intro ι l N W δ hd hd' hn hw h I _ B
    exact poisson_counts_site_sup hd hd' hn hw h (B:=B)

/-- The unfolding of Theorem 1.3 is uniquely determined on every bulk
disk already by the two density formulas in Definition 1.1. -/
theorem ExpandedPoissonTheorem.eqOn {ν : ℕ → ℂ → ℝ} (hν : ExpandedPoissonTheorem.{u} ν)
    {W : ℕ} (hw : 0 < W) {δ : ℝ} (hd : 0 < δ) (hd' : δ < 1) :
    EqOn (ν W) (bulkMeanDensityLimit W) (bulk δ) := by
  intro z hz
  obtain ⟨ρ,hρ⟩ := hν.finite W hw
  exact (hρ.limit_iff hw hd hd' hz _).mp ((hν.limit W hw ρ hρ δ hd hd').1.tendsto_at hz)

end NHBandPoisson

