module

public import NHBandPoisson.KernelPrefactorDrift
public import NHBandPoisson.PathBoundarySums

/-! Equation (D.3) on the geometric seed profiles of Section 6.3. -/

@[expose] public section

namespace NHBandPoisson

/-- The kernel prefactor satisfies (D.3) throughout a shifted seed
profile with a small bulk floor and a geometric boundary layer. -/
theorem kernelReferencePrefactor_seedDrift (δ K τ : ℝ) (hδ : 0 < δ) (hδ' : δ≤1)
    (hK : 0≤K) (hτ : 0≤τ) (hτ' : τ<1) :
    ∃ g₀ > 0, ∃ C ≥ 0, ∃ W₀ : ℕ, ∀ k ≥ W₀, ∀ (hk : 0 < k)
      (z : ℂ) (_hz : ‖z‖^2≤1-δ) (m : ℕ) (y : Fin (m+1) → ℝ),
      (∀ i, |y i|≤g₀+K*τ^pathBondDepth i) →
      ∀ θ : ℝ, 0 ≤ θ → θ≤1 →
      ∃ a, HasDerivAt (fun t : ℝ ↦ Real.log (kernelReferencePrefactor k hk z (fun e ↦ y e+t) θ)) a 0 ∧
        |a-((m+1 : ℕ) : ℝ)/2| ≤ ((m+1 : ℕ) : ℝ)/32+C := by
  obtain ⟨η,hη,C₀,hC₀,B,hB,W₀,h⟩ := kernelReferencePrefactor_bulkDrift δ (1+K) hδ hδ' (by positivity)
  let g₀ := min 1 (η/2)
  let L := (2*K/η)*(2/(1-τ))
  have hL : 0≤L := by unfold L; positivity
  refine ⟨g₀,by unfold g₀; positivity,C₀+B*L,by positivity,W₀,?_⟩
  intro k hk₀ hk z hz m y hy θ hθ hθ'
  have hCube (i : Fin (m+1)) : |y i|≤1+K :=
    (abs_le_of_pathBoundaryEnvelope y hK hτ hτ'.le hy i).trans
      (add_le_add_left (min_le_left ..) K)
  obtain ⟨a,ha,ha'⟩ := h k hk₀ hk z hz m y hCube θ hθ hθ'
  have hCount : kernelLargeIncrementCount η y≤L :=
    kernelLargeIncrementCount_le_pathBoundary hK hτ hτ' hη (min_le_right ..) y hy
  exact ⟨a,ha,ha'.trans ((add_le_add_right (mul_le_mul_of_nonneg_left hCount hB) _).trans_eq (by ring))⟩

end NHBandPoisson
