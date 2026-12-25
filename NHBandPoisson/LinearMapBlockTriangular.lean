module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.Block

/-! Determinants of block upper-triangular endomorphisms on products. -/

@[expose] public section

open scoped Matrix

namespace NHBandPoisson

variable {𝕜 E F : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module.Finite 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] [Module.Finite 𝕜 F]

def blockUpperLinearMap (A : E →ₗ[𝕜] E) (B : F →ₗ[𝕜] E) (D : F →ₗ[𝕜] F) :
    E × F →ₗ[𝕜] E × F :=
  (A.comp (LinearMap.fst 𝕜 E F)+B.comp (LinearMap.snd 𝕜 E F)).prod (D.comp (LinearMap.snd 𝕜 E F))

@[simp] theorem blockUpperLinearMap_apply (A : E →ₗ[𝕜] E) (B : F →ₗ[𝕜] E) (D : F →ₗ[𝕜] F)
    (x : E × F) : blockUpperLinearMap A B D x=(A x.1+B x.2,D x.2) := rfl

theorem det_blockUpperLinearMap (A : E →ₗ[𝕜] E) (B : F →ₗ[𝕜] E) (D : F →ₗ[𝕜] F) :
    LinearMap.det (blockUpperLinearMap A B D)=LinearMap.det A*LinearMap.det D := by
  classical
  let b := Module.finBasis 𝕜 E
  let c := Module.finBasis 𝕜 F
  have hMatrix : LinearMap.toMatrix (b.prod c) (b.prod c) (blockUpperLinearMap A B D)=
      Matrix.fromBlocks (LinearMap.toMatrix b b A) (LinearMap.toMatrix c b B) 0 (LinearMap.toMatrix c c D) := by
    ext j k
    rcases j with j|j <;> rcases k with k|k <;>
      simp [LinearMap.toMatrix_apply',Module.Basis.prod_apply,Module.Basis.prod_repr_inl,Module.Basis.prod_repr_inr]
  rw [← LinearMap.det_toMatrix (b.prod c),hMatrix,Matrix.det_fromBlocks_zero₂₁,
    LinearMap.det_toMatrix,LinearMap.det_toMatrix]

theorem det_of_snd_eq (L : E × F →ₗ[𝕜] E × F) (h : ∀ p, (L p).2=p.2) :
    LinearMap.det L=
      LinearMap.det ((LinearMap.fst 𝕜 E F).comp (L.comp (LinearMap.inl 𝕜 E F))) := by
  let A := (LinearMap.fst 𝕜 E F).comp (L.comp (LinearMap.inl 𝕜 E F))
  let B := (LinearMap.fst 𝕜 E F).comp (L.comp (LinearMap.inr 𝕜 E F))
  have he : L=blockUpperLinearMap A B LinearMap.id := by
    apply LinearMap.ext
    intro p
    apply Prod.ext
    · simp only [blockUpperLinearMap_apply,LinearMap.comp_apply,LinearMap.fst_apply,
        LinearMap.inl_apply,LinearMap.inr_apply,A,B]
      have hSum : ((p.1,0):E×F)+(0,p.2)=p := by simp
      have he := congrArg Prod.fst (L.map_add (p.1,0) (0,p.2))
      rw [hSum] at he
      exact he
    · exact h p
  change LinearMap.det L = LinearMap.det A
  calc
    _ = LinearMap.det (blockUpperLinearMap A B LinearMap.id) := congrArg LinearMap.det he
    _ = _ := by rw [det_blockUpperLinearMap,LinearMap.det_id,mul_one]

end NHBandPoisson
