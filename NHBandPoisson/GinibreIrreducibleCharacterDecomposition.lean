module

public import NHBandPoisson.GinibreUnitaryRestriction
public import NHBandPoisson.GinibreUnitarySchurLemma
public import NHBandPoisson.GinibreVirtualUnitaryCharacter
public import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-! Orthogonal splitting expresses every continuous finite-dimensional
unitary character as a finite sum of irreducible characters. -/

@[expose] public noncomputable section

open Matrix Module

namespace NHBandPoisson

variable (G : Type*) [Group G] [TopologicalSpace G]

def GinibreIrreducibleCharacter : Type _ :=
  {f : G → ℂ // ∃ (n : ℕ) (ρ : G →* ComplexUnitary (Fin n)),
    0<n ∧ Continuous ρ ∧ GinibreUnitaryIrreducible ρ ∧ ginibreUnitaryCharacter ρ=f}

def ginibreSumIrreducibleCharacters : (GinibreIrreducibleCharacter G →₀ ℤ) →+ (G → ℂ) :=
  Finsupp.liftAddHom fun f ↦ (smulAddHom ℤ (G → ℂ)).flip f.val

variable {G}

theorem ginibreSumIrreducibleCharacters_apply (c : GinibreIrreducibleCharacter G →₀ ℤ) (g : G) :
    ginibreSumIrreducibleCharacters G c g = ∑ f ∈ c.support, (c f : ℂ) * f.val g := by
  classical
  simp [ginibreSumIrreducibleCharacters, Finsupp.sum, Finset.sum_apply, zsmul_eq_mul]

theorem ginibreSumIrreducibleCharacters_single (f : GinibreIrreducibleCharacter G) (m : ℤ) :
    ginibreSumIrreducibleCharacters G (Finsupp.single f m) = m • f.val := by
  simp [ginibreSumIrreducibleCharacters, Finsupp.sum_single_index]

omit [TopologicalSpace G] in
private theorem exists_ginibreEuclideanInvariant_of_reducible
    {n : ℕ} {ρ : G →* ComplexUnitary (Fin n)} (hρ : ¬ GinibreUnitaryIrreducible ρ) :
    ∃ V : Submodule ℂ (EuclideanSpace ℂ (Fin n)),
      GinibreEuclideanInvariant ρ V ∧ V ≠ ⊥ ∧ V ≠ ⊤ := by
  classical
  simp only [GinibreUnitaryIrreducible, not_forall, not_or] at hρ
  obtain ⟨W, hW, hbot, htop⟩ := hρ
  let L : EuclideanSpace ℂ (Fin n) ≃ₗ[ℂ] (Fin n → ℂ) := WithLp.linearEquiv 2 ℂ _
  let V := W.comap L.toLinearMap
  refine ⟨V, ?_, ?_, ?_⟩
  · intro g v hv
    change L v ∈ W at hv
    change L (ginibreEuclideanAction ρ g v) ∈ W
    rw [ginibreEuclideanAction_eq, Matrix.toLpLin_apply]
    exact hW g (L v) hv
  · intro h
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have hv : L.symm w ∈ V := by
      change L (L.symm w) ∈ W
      simpa using hw
    rw [h, Submodule.mem_bot] at hv
    exact hw0 (L.symm.injective (hv.trans (map_zero L.symm).symm))
  · intro h
    apply htop
    apply top_unique
    intro w _
    have hv : L.symm w ∈ V := h.symm ▸ Submodule.mem_top
    change L (L.symm w) ∈ W at hv
    simpa using hv

theorem exists_ginibreSumIrreducibleCharacters_of_representation {n : ℕ}
    (ρ : G →* ComplexUnitary (Fin n)) (hρ : Continuous ρ) :
    ∃ c : GinibreIrreducibleCharacter G →₀ ℤ,
      ginibreSumIrreducibleCharacters G c = ginibreUnitaryCharacter ρ := by
  classical
  induction n using Nat.strong_induction_on with
  | h n IH =>
    by_cases hn : n=0
    · subst n
      refine ⟨0, ?_⟩
      rw [map_zero]
      ext g
      simp [ginibreUnitaryCharacter, Matrix.trace]
    by_cases hirr : GinibreUnitaryIrreducible ρ
    · let f : GinibreIrreducibleCharacter G :=
        ⟨ginibreUnitaryCharacter ρ, n, ρ, Nat.pos_of_ne_zero hn, hρ, hirr, rfl⟩
      exact ⟨Finsupp.single f 1, by rw [ginibreSumIrreducibleCharacters_single, one_zsmul]⟩
    obtain ⟨V, hV, hVb, hVt⟩ := exists_ginibreEuclideanInvariant_of_reducible hirr
    have hdimV := Submodule.finrank_lt hVt
    have hWt : Vᗮ ≠ ⊤ := by
      intro h
      apply hVb
      simpa [h] using V.orthogonal_disjoint
    have hdimW := Submodule.finrank_lt hWt
    rw [finrank_euclideanSpace, Fintype.card_fin] at hdimV hdimW
    obtain ⟨c, hc⟩ := IH _ hdimV (ginibreUnitaryRestriction ρ V hV)
      (continuous_ginibreUnitaryRestriction hρ V hV)
    obtain ⟨d, hd⟩ := IH _ hdimW (ginibreUnitaryRestriction ρ Vᗮ hV.orthogonal)
      (continuous_ginibreUnitaryRestriction hρ Vᗮ hV.orthogonal)
    refine ⟨c+d, ?_⟩
    rw [map_add, hc, hd, ← ginibreUnitaryCharacter_eq_restriction_add_orthogonal ρ V hV]

theorem exists_ginibreSumIrreducibleCharacters_of_virtual {f : G → ℂ}
    (hf : f ∈ ginibreVirtualUnitaryCharacterRing G) :
    ∃ c : GinibreIrreducibleCharacter G →₀ ℤ,
      ginibreSumIrreducibleCharacters G c=f := by
  obtain ⟨_, _, ρ, σ, hρ, hσ, hEq⟩ := exists_ginibreVirtualUnitaryCharacter_difference hf
  obtain ⟨c, hc⟩ := exists_ginibreSumIrreducibleCharacters_of_representation ρ hρ
  obtain ⟨d, hd⟩ := exists_ginibreSumIrreducibleCharacters_of_representation σ hσ
  exact ⟨c-d, by rw [map_sub, hc, hd, hEq]⟩

end NHBandPoisson
