module

public import NHBandPoisson.GinibreUnitaryRepresentationAlgebra
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! Restricting a unitary representation to an invariant subspace or to
its orthogonal complement gives continuous unitary representations. -/

@[expose] public noncomputable section

open Matrix LinearMap Module
open scoped InnerProductSpace

namespace NHBandPoisson

variable {G I : Type*} [Group G] [Fintype I] [DecidableEq I]
local notation "E" => EuclideanSpace ℂ I

def ginibreEuclideanAction (ρ : G →* ComplexUnitary I) : G →* Module.End ℂ E :=
  (Matrix.toLinAlgEquiv (EuclideanSpace.basisFun I ℂ).toBasis).toMonoidHom.comp
    ((ComplexUnitary I).subtype.comp ρ)

theorem ginibreEuclideanAction_eq (ρ : G →* ComplexUnitary I) (g : G) :
    ginibreEuclideanAction ρ g = (ρ g).val.toEuclideanLin := rfl

theorem ginibreEuclideanAction_inv (ρ : G →* ComplexUnitary I) (g : G) :
    ginibreEuclideanAction ρ g⁻¹ = (ginibreEuclideanAction ρ g).adjoint := by
  simp only [ginibreEuclideanAction_eq, map_inv]
  exact (ρ g).val.toEuclideanLin_conjTranspose_eq_adjoint

def GinibreEuclideanInvariant (ρ : G →* ComplexUnitary I) (V : Submodule ℂ E) : Prop :=
  ∀ g : G, ∀ v ∈ V, ginibreEuclideanAction ρ g v ∈ V

theorem GinibreEuclideanInvariant.orthogonal
    {ρ : G →* ComplexUnitary I} {V : Submodule ℂ E}
    (hV : GinibreEuclideanInvariant ρ V) :
    GinibreEuclideanInvariant ρ Vᗮ := by
  intro g v hv
  rw [V.mem_orthogonal] at hv ⊢
  intro u hu
  rw [← LinearMap.adjoint_inner_left, ← ginibreEuclideanAction_inv]
  exact hv _ (hV g⁻¹ u hu)

def ginibreEuclideanRestrictedAction (ρ : G →* ComplexUnitary I) (V : Submodule ℂ E)
    (hV : GinibreEuclideanInvariant ρ V) : G →* Module.End ℂ V where
  toFun g := (ginibreEuclideanAction ρ g).restrict (hV g)
  map_one' := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change ginibreEuclideanAction ρ 1 (v:E) = v
    rw [map_one]
    rfl
  map_mul' g h := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change ginibreEuclideanAction ρ (g*h) (v:E) =
      ginibreEuclideanAction ρ g (ginibreEuclideanAction ρ h (v:E))
    rw [map_mul]
    rfl

def ginibreUnitaryRestriction (ρ : G →* ComplexUnitary I) (V : Submodule ℂ E)
    (hV : GinibreEuclideanInvariant ρ V) : G →* ComplexUnitary (Fin (finrank ℂ V)) where
  toFun g :=
    let B := LinearMap.toMatrixOrthonormal (stdOrthonormalBasis ℂ V)
    let A := ginibreEuclideanRestrictedAction ρ V hV
    ⟨B (A g), Matrix.mem_unitaryGroup_iff'.mpr (by
      change (B (A g))ᴴ * B (A g) = _
      have hStar : (B (A g))ᴴ = B (A g⁻¹) := by
        ext i j
        change star (B (A g) j i) = B (A g⁻¹) i j
        dsimp only [B]
        rw [LinearMap.toMatrixOrthonormal_apply_apply, LinearMap.toMatrixOrthonormal_apply_apply]
        let b (i : Fin (finrank ℂ V)) : E := (stdOrthonormalBasis ℂ V i : V)
        change star (inner ℂ (b j) (ginibreEuclideanAction ρ g (b i))) =
          inner ℂ (b i) (ginibreEuclideanAction ρ g⁻¹ (b j))
        rw [ginibreEuclideanAction_inv, LinearMap.adjoint_inner_right]
        exact inner_conj_symm _ _
      rw [hStar, ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one])⟩
  map_one' := by
    apply Subtype.ext
    simp
  map_mul' g h := by
    apply Subtype.ext
    let B := LinearMap.toMatrixOrthonormal (stdOrthonormalBasis ℂ V)
    let A := ginibreEuclideanRestrictedAction ρ V hV
    change B (A (g*h)) = B (A g) * B (A h)
    rw [map_mul, map_mul]

theorem ginibreUnitaryRestriction_entry (ρ : G →* ComplexUnitary I) (V : Submodule ℂ E)
    (hV : GinibreEuclideanInvariant ρ V) (g : G) (i j : Fin (finrank ℂ V)) :
    (ginibreUnitaryRestriction ρ V hV g).val i j =
      inner ℂ ((stdOrthonormalBasis ℂ V i : V) : E)
        (ginibreEuclideanAction ρ g ((stdOrthonormalBasis ℂ V j : V) : E)) := by
  change LinearMap.toMatrixOrthonormal _ _ i j = _
  rw [LinearMap.toMatrixOrthonormal_apply_apply]
  rfl

theorem continuous_ginibreEuclideanAction_apply [TopologicalSpace G]
    {ρ : G →* ComplexUnitary I} (hρ : Continuous ρ) (v : E) :
    Continuous fun g ↦ ginibreEuclideanAction ρ g v := by
  simp only [ginibreEuclideanAction_eq, Matrix.toLpLin_apply]
  have hM : Continuous (fun g : G ↦ (ρ g).val) := continuous_subtype_val.comp hρ
  exact (PiLp.continuous_toLp 2 _).comp (hM.matrix_mulVec continuous_const)

theorem continuous_ginibreUnitaryRestriction [TopologicalSpace G]
    {ρ : G →* ComplexUnitary I} (hρ : Continuous ρ) (V : Submodule ℂ E)
    (hV : GinibreEuclideanInvariant ρ V) :
    Continuous (ginibreUnitaryRestriction ρ V hV) := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  change Continuous (fun g ↦ (ginibreUnitaryRestriction ρ V hV g).val i j)
  simp_rw [ginibreUnitaryRestriction_entry]
  exact continuous_const.inner (continuous_ginibreEuclideanAction_apply hρ _)

theorem ginibreUnitaryCharacter_restriction (ρ : G →* ComplexUnitary I) (V : Submodule ℂ E)
    (hV : GinibreEuclideanInvariant ρ V) (g : G) :
    ginibreUnitaryCharacter (ginibreUnitaryRestriction ρ V hV) g =
      LinearMap.trace ℂ V (ginibreEuclideanRestrictedAction ρ V hV g) := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (stdOrthonormalBasis ℂ V).toBasis]
  rfl

theorem ginibreUnitaryCharacter_eq_restriction_add_orthogonal
    (ρ : G →* ComplexUnitary I) (V : Submodule ℂ E) (hV : GinibreEuclideanInvariant ρ V) :
    ginibreUnitaryCharacter ρ = ginibreUnitaryCharacter (ginibreUnitaryRestriction ρ V hV) +
      ginibreUnitaryCharacter (ginibreUnitaryRestriction ρ Vᗮ hV.orthogonal) := by
  funext g
  change (ρ g).val.trace =
    ginibreUnitaryCharacter (ginibreUnitaryRestriction ρ V hV) g +
      ginibreUnitaryCharacter (ginibreUnitaryRestriction ρ Vᗮ hV.orthogonal) g
  simp only [ginibreUnitaryCharacter_restriction]
  have htr : LinearMap.trace ℂ E (ginibreEuclideanAction ρ g) = (ρ g).val.trace := by
    rw [LinearMap.trace_eq_matrix_trace ℂ (EuclideanSpace.basisFun I ℂ).toBasis,
      ginibreEuclideanAction_eq, Matrix.toEuclideanLin_eq_toLin_orthonormal]
    simp
  let e := V.prodEquivOfIsCompl Vᗮ V.isCompl_orthogonal
  let A := ginibreEuclideanAction ρ g
  let B := ginibreEuclideanRestrictedAction ρ V hV g
  let C := ginibreEuclideanRestrictedAction ρ Vᗮ hV.orthogonal g
  have he : e.conj (LinearMap.prodMap B C) = A := by
    apply LinearMap.ext
    intro x
    let v := e.symm x
    have hv : e v = x := e.apply_symm_apply x
    rw [← hv]
    change e ((LinearMap.prodMap B C) (e.symm (e v))) = A (e v)
    rw [e.symm_apply_apply]
    have heApply (w : V × Vᗮ) : e w = (w.1:E) + (w.2:E) :=
      Submodule.coe_prodEquivOfIsCompl' V Vᗮ V.isCompl_orthogonal w
    rw [heApply, heApply, map_add]
    rfl
  rw [← htr]
  change LinearMap.trace ℂ E A = LinearMap.trace ℂ V B + LinearMap.trace ℂ Vᗮ C
  rw [← he, LinearMap.trace_conj', LinearMap.trace_prodMap']

end NHBandPoisson
