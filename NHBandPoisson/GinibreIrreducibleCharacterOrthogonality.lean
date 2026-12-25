module

public import NHBandPoisson.GinibreIrreducibleCharacterDecomposition
public import NHBandPoisson.GinibreHaarCharacterConvolution

/-! The irreducible unitary characters are orthonormal for compact
probability Haar measure, and convolve diagonally on the group. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped Classical

namespace NHBandPoisson

variable {G I J : Type*} [Group G]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem ginibreUnitaryCharacter_inv (ρ : G →* ComplexUnitary I) (g : G) :
    ginibreUnitaryCharacter ρ g⁻¹ = star (ginibreUnitaryCharacter ρ g) := by
  unfold ginibreUnitaryCharacter
  rw [map_inv]
  exact Matrix.trace_conjTranspose (ρ g).val

theorem ginibreUnitaryCharacter_one (ρ : G →* ComplexUnitary I) :
    ginibreUnitaryCharacter ρ 1 = (Fintype.card I : ℂ) := by
  unfold ginibreUnitaryCharacter
  rw [map_one]
  exact Matrix.trace_one

theorem ginibreUnitaryCharacter_eq_of_irreducible_intertwiner
    {ρ : G →* ComplexUnitary I} {σ : G →* ComplexUnitary J}
    (hρ : GinibreUnitaryIrreducible ρ) (hσ : GinibreUnitaryIrreducible σ)
    {T : Matrix I J ℂ} (hT : T ∈ ginibreIntertwinerSpace ρ σ) (hT0 : T≠0) :
    ginibreUnitaryCharacter ρ = ginibreUnitaryCharacter σ := by
  let e := LinearEquiv.ofBijective T.mulVecLin
    (ginibreIntertwiner_bijective_of_irreducible hρ hσ hT hT0)
  funext g
  have he : e.conj (σ g).val.toLin' = (ρ g).val.toLin' := by
    apply LinearMap.ext
    intro v
    let w := e.symm v
    have hv : e w = v := e.apply_symm_apply _
    rw [← hv]
    change e ((σ g).val *ᵥ e.symm (e w)) = (ρ g).val *ᵥ e w
    rw [e.symm_apply_apply]
    exact ginibreIntertwiner_mulVec_comm hT g w
  have h := LinearMap.trace_conj' (σ g).val.toLin' e
  rw [he, Matrix.trace_toLin'_eq, Matrix.trace_toLin'_eq] at h
  exact h

section Haar

variable [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
  (μ : Measure G) [IsProbabilityMeasure μ] [MeasurableMul G] [Measure.IsMulLeftInvariant μ]

theorem integral_ginibreIrreducibleCharacter_convolution
    (f h : GinibreIrreducibleCharacter G) (g : G) :
    (∫ x, f.val x * h.val (x⁻¹*g) ∂μ) = if f=h then f.val g / f.val 1 else 0 := by
  classical
  by_cases he : f=h
  · subst h
    rw [ite_eq_left rfl]
    rcases f with ⟨f, n, ρ, hn, hρ, hirr, rfl⟩
    let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    change (∫ x, ginibreUnitaryCharacter ρ x * ginibreUnitaryCharacter ρ (x⁻¹*g) ∂μ) =
      ginibreUnitaryCharacter ρ g / ginibreUnitaryCharacter ρ 1
    rw [ginibreUnitaryCharacter_one]
    exact integral_ginibreUnitaryCharacter_convolution_self μ hρ
      (fun _ hT ↦ ginibreIntertwinerSpace_self_of_irreducible hirr hT) g
  · rw [ite_eq_right he]
    rcases f with ⟨f, n, ρ, _, hρ, hρi, rfl⟩
    rcases h with ⟨h, m, σ, _, hσ, hσi, rfl⟩
    apply integral_ginibreUnitaryCharacter_convolution_eq_zero μ hρ hσ
    rw [Submodule.eq_bot_iff]
    intro T hT
    by_contra hT0
    exact he (Subtype.ext (ginibreUnitaryCharacter_eq_of_irreducible_intertwiner hρi hσi hT hT0))

omit [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [MeasurableMul G] in
theorem continuous_ginibreIrreducibleCharacter (f : GinibreIrreducibleCharacter G) :
    Continuous f.val := by
  obtain ⟨_, _, _, hρ, _, he⟩ := f.property
  rw [← he]
  exact continuous_ginibreUnitaryCharacter hρ

omit [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [MeasurableMul G] in
theorem ginibreIrreducibleCharacter_inv (f : GinibreIrreducibleCharacter G) (g : G) :
    f.val g⁻¹ = star (f.val g) := by
  obtain ⟨_, ρ, _, _, _, he⟩ := f.property
  rw [← he]
  exact ginibreUnitaryCharacter_inv ρ g

omit [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [MeasurableMul G] in
theorem ginibreIrreducibleCharacter_one_ne_zero (f : GinibreIrreducibleCharacter G) :
    f.val 1 ≠ 0 := by
  obtain ⟨n, ρ, hn, _, _, he⟩ := f.property
  rw [← he, ginibreUnitaryCharacter_one, Fintype.card_fin]
  exact_mod_cast Nat.ne_of_gt hn

theorem integral_ginibreIrreducibleCharacter_pair (f h : GinibreIrreducibleCharacter G) :
    (∫ x, f.val x * star (h.val x) ∂μ) = if f=h then 1 else 0 := by
  classical
  have he := integral_ginibreIrreducibleCharacter_convolution μ f h 1
  simp only [mul_one, ginibreIrreducibleCharacter_inv,
    div_self (ginibreIrreducibleCharacter_one_ne_zero f)] at he
  exact he

end Haar

end NHBandPoisson
