module

public import NHBandPoisson.GinibreSchurAveraging
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! Schur's lemma for finite-dimensional complex unitary representations. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

variable {G I J : Type*} [Group G]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def GinibreUnitaryInvariant (ρ : G →* ComplexUnitary I) (V : Submodule ℂ (I → ℂ)) : Prop :=
  ∀ (g : G) (v : I → ℂ), v ∈ V → (ρ g).val *ᵥ v ∈ V

def GinibreUnitaryIrreducible (ρ : G →* ComplexUnitary I) : Prop :=
  ∀ V, GinibreUnitaryInvariant ρ V → V = ⊥ ∨ V = ⊤

theorem ginibreIntertwiner_mulVec_comm
    {ρ : G →* ComplexUnitary I} {σ : G →* ComplexUnitary J}
    {T : Matrix I J ℂ} (hT : T ∈ ginibreIntertwinerSpace ρ σ) (g : G) (v : J → ℂ) :
    T *ᵥ ((σ g).val *ᵥ v) = (ρ g).val *ᵥ (T *ᵥ v) := by
  change ∀ g, (ρ g).val*T=T*(σ g).val at hT
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hT]

theorem ginibreUnitaryInvariant_intertwiner_ker
    {ρ : G →* ComplexUnitary I} {σ : G →* ComplexUnitary J}
    {T : Matrix I J ℂ} (hT : T ∈ ginibreIntertwinerSpace ρ σ) :
    GinibreUnitaryInvariant σ T.mulVecLin.ker := by
  intro g v hv
  change T *ᵥ v = 0 at hv
  change T *ᵥ ((σ g).val *ᵥ v) = 0
  rw [ginibreIntertwiner_mulVec_comm hT, hv, Matrix.mulVec_zero]

theorem ginibreUnitaryInvariant_intertwiner_range
    {ρ : G →* ComplexUnitary I} {σ : G →* ComplexUnitary J}
    {T : Matrix I J ℂ} (hT : T ∈ ginibreIntertwinerSpace ρ σ) :
    GinibreUnitaryInvariant ρ T.mulVecLin.range := by
  intro g v hv
  rcases hv with ⟨w, rfl⟩
  exact ⟨(σ g).val *ᵥ w, ginibreIntertwiner_mulVec_comm hT g w⟩

theorem ginibreIntertwiner_bijective_of_irreducible
    {ρ : G →* ComplexUnitary I} {σ : G →* ComplexUnitary J}
    (hρ : GinibreUnitaryIrreducible ρ) (hσ : GinibreUnitaryIrreducible σ)
    {T : Matrix I J ℂ} (hT : T ∈ ginibreIntertwinerSpace ρ σ) (hT0 : T ≠ 0) :
    Function.Bijective T.mulVecLin := by
  have hne : T.mulVecLin ≠ 0 := by
    intro he
    apply hT0
    apply Matrix.toLin'.injective
    change T.toLin' = (0 : Matrix I J ℂ).toLin'
    rw [map_zero]
    exact he
  have hK := hσ _ (ginibreUnitaryInvariant_intertwiner_ker hT)
  have hR := hρ _ (ginibreUnitaryInvariant_intertwiner_range hT)
  exact ⟨LinearMap.ker_eq_bot.mp (hK.resolve_right (hne ∘ LinearMap.ker_eq_top.mp)),
    LinearMap.range_eq_top.mp (hR.resolve_left (hne ∘ LinearMap.range_eq_bot.mp))⟩

theorem ginibreIntertwinerSpace_self_of_irreducible [Nonempty I]
    {ρ : G →* ComplexUnitary I} (hρ : GinibreUnitaryIrreducible ρ)
    {T : Matrix I I ℂ} (hT : T ∈ ginibreIntertwinerSpace ρ ρ) :
    ∃ z : ℂ, T = z • 1 := by
  obtain ⟨z, hz⟩ := Module.End.exists_eigenvalue T.mulVecLin
  have hInv : GinibreUnitaryInvariant ρ (Module.End.eigenspace T.mulVecLin z) := by
    intro g v hv
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    change T *ᵥ v = z • v at hv
    change T *ᵥ ((ρ g).val *ᵥ v) = z • ((ρ g).val *ᵥ v)
    rw [ginibreIntertwiner_mulVec_comm hT, hv, Matrix.mulVec_smul]
  have hTop := (hρ _ hInv).resolve_left hz
  refine ⟨z, Matrix.toLin'.injective ?_⟩
  apply LinearMap.ext
  intro v
  have hv : v ∈ Module.End.eigenspace T.mulVecLin z := hTop.symm ▸ Submodule.mem_top
  have h := Module.End.mem_eigenspace_iff.mp hv
  change T *ᵥ v = ((z • (1 : Matrix I I ℂ)) *ᵥ v)
  rwa [Matrix.smul_mulVec, Matrix.one_mulVec]

end NHBandPoisson
