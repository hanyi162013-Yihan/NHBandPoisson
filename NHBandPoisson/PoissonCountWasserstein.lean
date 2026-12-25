module

public import NHBandPoisson.CrossoverCountVectorTransport

/-! Wasserstein distance of order one on vectors of counts. The cost is
the sum of the absolute coordinate differences. Working in the extended
nonnegative reals makes the infimum independent of any moment assumption. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

open scoped Topology

variable {I : Type*} [Fintype I]
local notation "V" => I → ℕ


/-- The infimum of the expected ℓ¹ cost over all couplings. -/
def countWassersteinOne (μ ν : Measure V) : ℝ≥0∞ :=
  sInf {r | ∃ Γ : Measure (V×V), Γ.map Prod.fst = μ ∧ Γ.map Prod.snd = ν ∧
    (∫⁻ p, crossoverCountTransportCost p ∂Γ) = r}

theorem countWassersteinOne_le {μ ν : Measure V} (Γ : Measure (V×V))
    (h₁ : Γ.map Prod.fst = μ) (h₂ : Γ.map Prod.snd = ν) :
    countWassersteinOne μ ν ≤ ∫⁻ p, crossoverCountTransportCost p ∂Γ :=
  sInf_le ⟨Γ,h₁,h₂,rfl⟩

/-- Convergence of the infimum follows from a family of explicitly
constructed couplings. No optimal transport plan need be selected. -/
theorem countWassersteinOne_tendsto {α : Type*} {l : Filter α} {μ ν : α → Measure V}
    (h : ∀ ε : ℝ, 0<ε → ∀ᶠ n in l, ∃ Γ : Measure (V×V),
      Γ.map Prod.fst=μ n ∧ Γ.map Prod.snd=ν n ∧
      (∫⁻ p,crossoverCountTransportCost p ∂Γ) < ENNReal.ofReal ε) :
    Tendsto (fun n ↦ countWassersteinOne (μ n) (ν n)) l (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha ↦ False.elim ((not_lt_of_ge bot_le) ha),fun b hb ↦ ?_⟩
  obtain ⟨a,ha,hab⟩ := exists_between hb
  have ha' : a ≠ ⊤ := (hab.trans_le le_top).ne
  filter_upwards [h a.toReal (ENNReal.toReal_pos ha.ne' ha')] with n hn
  obtain ⟨Γ,h₁,h₂,hΓ⟩ := hn
  rw [ENNReal.ofReal_toReal ha'] at hΓ
  exact (countWassersteinOne_le Γ h₁ h₂).trans_lt (hΓ.trans hab)

end NHBandPoisson

