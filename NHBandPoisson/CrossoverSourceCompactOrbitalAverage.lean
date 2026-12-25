module

public import NHBandPoisson.CrossoverSourceUniformOrbitalAverage
public import NHBandPoisson.CrossoverSourceCompactPathTightness

/-! The compact-tight decoded paths admit the actual quadratic orbital
readout by uniform Riemann averaging at the site grid. -/

@[expose] public noncomputable section

open Matrix Filter MeasureTheory Set
open scoped Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ

def crossoverSourceCompactOrbitalReadout {k : ℕ} (D : M[k])
    (f : C(unitInterval, M[k])) : C(unitInterval, ℂ) :=
  (⟨fun A : M[k] ↦ (Aᴴ * D * A * Dᴴ).trace, by fun_prop⟩ : C(M[k], ℂ)).comp f

theorem continuous_crossoverSourceCompactOrbitalReadout {k : ℕ} (D : M[k]) :
    Continuous (crossoverSourceCompactOrbitalReadout D) :=
  (⟨fun A : M[k] ↦ (Aᴴ * D * A * Dᴴ).trace, by fun_prop⟩ : C(M[k], ℂ)).continuous_postcomp

theorem tendsto_measureReal_norm_crossoverSourceCompact_orbitalReadout_gt
    {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)] (ν : ∀ j, Measure (Ω j))
    [∀ j, IsFiniteMeasure (ν j)]
    {k : ℕ} (D : M[k]) (l : ℕ → ℕ) (hl : Tendsto l atTop atTop)
    (u : ∀ j, Ω j → C(unitInterval, M[k]))
    (hTight : ∀ d > 0, ∃ K : Set C(unitInterval, M[k]), IsCompact K ∧
      ∀ᶠ j in atTop, (ν j).real {x | u j x ∉ K} ≤ d) :
    ∀ ε > 0, Tendsto (fun j ↦ (ν j).real {x | ε <
      ‖crossoverSourceGridAverage (l j) (crossoverSourceCompactOrbitalReadout D (u j x)) -
        crossoverSourcePathIntegral (crossoverSourceCompactOrbitalReadout D (u j x))‖}) atTop (𝓝 0) := by
  intro ε hε
  apply tendsto_order.mpr
  refine ⟨fun q hq ↦ .of_forall fun j ↦ hq.trans_le measureReal_nonneg, ?_⟩
  intro q hq
  obtain ⟨K, hK, hProb⟩ := hTight (q/2) (half_pos hq)
  let S := crossoverSourceCompactOrbitalReadout D '' K
  have hS : IsCompact S := hK.image (continuous_crossoverSourceCompactOrbitalReadout D)
  have hApprox := hl.eventually (eventually_norm_crossoverSourceGridAverage_sub_le_on_compact S hS hε)
  filter_upwards [hProb, hApprox] with j hj hJ
  have hSub : {x | ε <
      ‖crossoverSourceGridAverage (l j) (crossoverSourceCompactOrbitalReadout D (u j x)) -
        crossoverSourcePathIntegral (crossoverSourceCompactOrbitalReadout D (u j x))‖} ⊆ {x | u j x ∉ K} := by
    intro x hx hGood
    exact (not_lt_of_ge (hJ _ ⟨u j x, hGood, rfl⟩)) hx
  exact (measureReal_mono hSub).trans_lt (hj.trans_lt (half_lt_self hq))

end NHBandPoisson
