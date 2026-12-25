module

public import NHBandPoisson.CriticalRingMassPathLaw
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Relative block participation and entropy deficit are continuous
limits of their exact grid averages on normalized mass profiles. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped BigOperators Topology

namespace NHBandPoisson

def massEntropyDensityPath (f : C(unitInterval, ℝ)) : C(unitInterval, ℝ) :=
  (⟨fun x : ℝ ↦ x * Real.log x, Real.continuous_mul_log⟩ : C(ℝ, ℝ)).comp f

private theorem continuous_massEntropyDensityPath : Continuous massEntropyDensityPath :=
  (⟨fun x : ℝ ↦ x * Real.log x, Real.continuous_mul_log⟩ : C(ℝ, ℝ)).continuous_postcomp

def ringBlockMassStatistics (ℓ : ℕ) (f : C(unitInterval, ℝ)) : ℝ × ℝ :=
  (ringPathSiteMean ℓ (f ^ 2), ringPathSiteMean ℓ (massEntropyDensityPath f))

def unitIntervalMassStatistics (f : C(unitInterval, ℝ)) : ℝ × ℝ :=
  (unitIntervalPathMean (f ^ 2), unitIntervalPathMean (massEntropyDensityPath f))

theorem continuous_ringBlockMassStatistics (ℓ : ℕ) : Continuous (ringBlockMassStatistics ℓ) :=
  ((ringPathSiteMean ℓ).continuous.comp (continuous_id.pow 2)).prodMk
    ((ringPathSiteMean ℓ).continuous.comp continuous_massEntropyDensityPath)

theorem continuous_unitIntervalMassStatistics : Continuous unitIntervalMassStatistics :=
  (unitIntervalPathMean.continuous.comp (continuous_id.pow 2)).prodMk
    (unitIntervalPathMean.continuous.comp continuous_massEntropyDensityPath)

theorem tendsto_ringBlockMassStatistics_of_tendsto
    (ℓ : ℕ → ℕ) (hℓ : ∀ n, 0 < ℓ n) (hLen : Tendsto ℓ atTop atTop)
    {f : ℕ → C(unitInterval, ℝ)} {g : C(unitInterval, ℝ)} (h : Tendsto f atTop (𝓝 g)) :
    Tendsto (fun n ↦ ringBlockMassStatistics (ℓ n) (f n)) atTop (𝓝 (unitIntervalMassStatistics g)) :=
  (tendsto_ringPathSiteMean_of_tendsto ℓ hℓ hLen (h.pow 2)).prodMk_nhds
    (tendsto_ringPathSiteMean_of_tendsto ℓ hℓ hLen ((continuous_massEntropyDensityPath.tendsto g).comp h))

theorem ringBlockMassStatistics_ringScaledBlockMassReadout (k : ℕ) {W : ℝ} (hW : 0 < W)
    (y : RingIncrements (k + 1)) :
    let p := normalizedProfileBlockMass ((pinnedIncrementEquiv k).symm y)
    let M : ℝ := (k + 1 : ℕ)
    ringBlockMassStatistics (k + 1) (ringScaledBlockMassReadout (k + 1) W y) =
      (M * ∑ i, p i ^ 2, ∑ i, p i * Real.log (M * p i)) := by
  intro p M
  let f := ringScaledBlockMassReadout (k + 1) W y
  have hF (j : Fin (k + 1)) : f (quadraticRingSiteTime j) = M * p j :=
    ringScaledBlockMassReadout_at_site k hW y j
  have hM : M ≠ 0 := by unfold M; positivity
  apply Prod.ext
  · change ringPathSiteMean (k + 1) (f ^ 2) = M * ∑ i, p i ^ 2
    rw [ringPathSiteMean_apply]
    simp only [ContinuousMap.pow_apply, hF, mul_pow, ← Finset.mul_sum]
    change (M ^ 2 * ∑ i, p i ^ 2) / M = M * ∑ i, p i ^ 2
    field_simp [hM]
  · change ringPathSiteMean (k + 1) (massEntropyDensityPath f) = ∑ i, p i * Real.log (M * p i)
    rw [ringPathSiteMean_apply]
    simp only [massEntropyDensityPath, ContinuousMap.comp_apply, ContinuousMap.coe_mk, hF, mul_assoc, ← Finset.mul_sum]
    change (M * ∑ i, p i * Real.log (M * p i)) / M = ∑ i, p i * Real.log (M * p i)
    field_simp [hM]

theorem tendsto_ringBlockMassStatisticsLaw_of_massPathLaw
    (ℓ : ℕ → ℕ) (hℓ : ∀ n, 0 < ℓ n) (hLen : Tendsto ℓ atTop atTop)
    {P : ℕ → ProbabilityMeasure C(unitInterval, ℝ)} {Q : ProbabilityMeasure C(unitInterval, ℝ)}
    (hP : Tendsto P atTop (𝓝 Q)) :
    Tendsto (fun n ↦ (P n).map (ringBlockMassStatistics (ℓ n))) atTop (𝓝 (Q.map unitIntervalMassStatistics)) :=
  tendsto_probabilityMeasure_map_of_varying_readout hP
    (fun n ↦ ringBlockMassStatistics (ℓ n)) (fun n ↦ (continuous_ringBlockMassStatistics (ℓ n)).measurable)
    unitIntervalMassStatistics continuous_unitIntervalMassStatistics
    (fun ψ hψ _ _ hx ↦ tendsto_ringBlockMassStatistics_of_tendsto (ℓ ∘ ψ) (fun n ↦ hℓ (ψ n)) (hLen.comp hψ) hx)

end NHBandPoisson
