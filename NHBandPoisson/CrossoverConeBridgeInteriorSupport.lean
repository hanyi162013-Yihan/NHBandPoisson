module

public import NHBandPoisson.CrossoverConeBridgeTimeSlice

/-! At each prescribed interior time, the pinned cone bridge has a
strictly ordered logarithmic spectrum. This holds jointly for any
countable family of prescribed interior times. -/

public noncomputable section

open Filter Function Matrix MeasureTheory Set
open scoped ENNReal ComplexOrder Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "P[" k "]" => CrossoverPositiveCone k
local notation "Q[" k "]" => C(unitInterval,M[k])

theorem ae_crossoverPinnedWeylConeBridgeLaw_at_time_strictLogSpectrum
    {T : ℝ} (hT : 0<T) (k : ℕ) (u : unitInterval) (hu₀ : 0<u) (hu₁ : u<1) :
    ∀ᵐ p ∂(crossoverPinnedWeylConeBridgeLaw hT k : Measure Q[k+1]),
      (p u).PosDef ∧ StrictMono (crossoverConeSortedLogSpectrum (p u)) := by
  let S := T*((u:ℝ)-0)
  let R := T*(1-(u:ℝ))
  let I := crossoverConeDiagonalState (0:Fin (k+1) → ℝ)
  let μ := crossoverFreeWeylConeKernel S k I
  let W (P : P[k+1]) :=
    crossoverConeHeatTransitionDensity k R P 1 / crossoverConeIdentityHeatDensity k T 1
  let A := {P : M[k+1] | P.PosDef ∧ StrictMono (crossoverConeSortedLogSpectrum P)}
  let e (p : Q[k+1]) := p u
  have he : Measurable e := (continuous_eval_const u).measurable
  have hA : MeasurableSet A := (measurableSet_crossoverPositiveCone (k+1)).inter
    ((measurable_crossoverConeSortedLogSpectrum (k+1)) (measurableSet_crossoverWeylChamber (k+1)))
  have hMap : (crossoverPinnedWeylConeBridgeLaw hT k : Measure Q[k+1]).map e =
      (μ.withDensity W).map Subtype.val :=
    map_crossoverPinnedWeylConeBridgeLaw_at_time_heat hT k u hu₀ hu₁
  apply (ae_map_iff he.aemeasurable hA).mp
  rw [hMap]
  apply (ae_map_iff measurable_subtype_coe.aemeasurable hA).mpr
  exact (withDensity_absolutelyContinuous μ W).ae_le
    ((ae_crossoverFreeWeylConeKernel_strictLogSpectrum (mul_pos hT (sub_pos.mpr hu₀)) k I).mono
      fun Q hQ ↦ ⟨Q.property,hQ⟩)

theorem ae_crossoverPinnedWeylConeBridgeLaw_countableInterior_strictLogSpectrum
    {ι : Type*} [Countable ι] {T : ℝ} (hT : 0<T) (k : ℕ) (u : ι → unitInterval)
    (hu₀ : ∀ i, 0<u i) (hu₁ : ∀ i, u i<1) :
    ∀ᵐ p ∂(crossoverPinnedWeylConeBridgeLaw hT k : Measure Q[k+1]),
      ∀ i, (p (u i)).PosDef ∧ StrictMono (crossoverConeSortedLogSpectrum (p (u i))) := by
  apply ae_all_iff.mpr
  exact fun i ↦ ae_crossoverPinnedWeylConeBridgeLaw_at_time_strictLogSpectrum hT k (u i) (hu₀ i) (hu₁ i)

end NHBandPoisson
