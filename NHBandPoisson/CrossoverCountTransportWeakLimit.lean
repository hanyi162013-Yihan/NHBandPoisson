module

public import NHBandPoisson.CrossoverCountVectorMomentTransport
public import NHBandPoisson.CrossoverCountTransportTriangle
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Return a count coupling from finite matrix laws to their weak
limit using a uniform second moment. -/

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators

namespace NHBandPoisson

variable {I : Type*} [Fintype I]
local notation "V" => I→ℕ

theorem crossoverCountTransportCost_swap (p : V×V) :
    crossoverCountTransportCost p.swap=crossoverCountTransportCost p := by
  unfold crossoverCountTransportCost crossoverCountVectorCost
  simp only [Prod.fst_swap,Prod.snd_swap]
  congr 1
  exact Finset.sum_congr rfl (fun _ _ ↦ abs_sub_comm _ _)

theorem exists_crossoverCountTransport_from_weak_limit
    (μ : ℕ→ProbabilityMeasure V) (ν : ProbabilityMeasure V) (ρ : Measure V)
    (hWeak : Tendsto μ atTop (𝓝 ν)) {B : ℝ} (hB : 0≤B)
    (hμ : ∀ n,(∫⁻ v,ENNReal.ofReal ((crossoverCountVectorSize v)^2) ∂(μ n : Measure V))≤ENNReal.ofReal B)
    (hν : (∫⁻ v,ENNReal.ofReal ((crossoverCountVectorSize v)^2) ∂(ν : Measure V))≤ENNReal.ofReal B)
    {E : ℝ≥0∞}
    (hCouple : ∀ᶠ n in atTop,∃ Γ : Measure (V×V), Γ.map Prod.fst=(μ n : Measure V) ∧
      Γ.map Prod.snd=ρ ∧ (∫⁻ p,crossoverCountTransportCost p ∂Γ)≤E)
    {α : ℝ} (hα : 0<α) :
    ∃ Γ : Measure (V×V),Γ.map Prod.fst=(ν : Measure V) ∧ Γ.map Prod.snd=ρ ∧
      (∫⁻ p,crossoverCountTransportCost p ∂Γ)≤E+ENNReal.ofReal α := by
  have hAtom (v : V) : Tendsto (fun n ↦ (μ n : Measure V) {v}) atTop (𝓝 ((ν : Measure V) {v})) :=
    ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hWeak (by simp)
  have hClose := eventually_exists_crossoverCountMomentTransport_of_atom_limits
    (fun n ↦ (μ n : Measure V)) (ν : Measure V) hAtom hB hμ hν hα
  obtain ⟨n,⟨A,hA₁,hA₂,hACost⟩,⟨B',hB₁,hB₂,hBCost⟩⟩ := (hClose.and hCouple).exists
  let A' := A.map Prod.swap
  have hA₁' : A'.map Prod.fst=(ν : Measure V) := by
    rw [show A'=A.map Prod.swap from rfl,Measure.map_map measurable_fst measurable_swap]
    exact hA₂
  have hA₂' : A'.map Prod.snd=(μ n : Measure V) := by
    rw [show A'=A.map Prod.swap from rfl,Measure.map_map measurable_snd measurable_swap]
    exact hA₁
  have hACost' : (∫⁻ p,crossoverCountTransportCost p ∂A')≤ENNReal.ofReal α := by
    rw [show A'=A.map Prod.swap from rfl,lintegral_map measurable_crossoverCountTransportCost measurable_swap]
    simpa only [crossoverCountTransportCost_swap] using hACost
  obtain ⟨Γ,hΓ₁,hΓ₂,hΓ⟩ := exists_crossoverCountTransport_glue hA₁' hA₂' hB₁ hB₂
  exact ⟨Γ,hΓ₁,hΓ₂,hΓ.trans ((add_le_add hACost' hBCost).trans_eq (add_comm _ _))⟩

end NHBandPoisson
