module

public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.StdBasis

/-! Alternating exterior products of the rows of a matrix recover its determinant. -/

@[expose] public noncomputable section

open Module Matrix ExteriorAlgebra
open scoped BigOperators

namespace NHBandPoisson

private theorem alternatingMap_apply_eq_det_smul_basis {R U Y I : Type*}
    [CommRing R] [AddCommGroup U] [Module R U] [AddCommGroup Y] [Module R Y]
    [Fintype I] [DecidableEq I] (b : Basis I R U) (F : U [⋀^I]→ₗ[R] Y) (u : I → U) :
    F u = b.det u • F b := by
  have he : F = b.det.smulRight (F b) := by
    refine b.ext_alternating (fun v hv ↦ ?_)
    let σ : Equiv.Perm I := Equiv.ofBijective v (Finite.injective_iff_bijective.mp hv)
    change F (b ∘ σ) = b.det (b ∘ σ) • F b
    rw [AlternatingMap.map_perm,AlternatingMap.map_perm,Basis.det_self]
    change ((σ.sign:ℤ) • F b) = (((σ.sign:ℤ) • (1:R)) : R) • F b
    rw [zsmul_eq_mul,mul_one,Int.cast_smul_eq_zsmul]
  exact congrArg (fun L : U [⋀^I]→ₗ[R] Y ↦ L u) he

theorem exterior_iMulti_matrix_rows {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (v : Fin n → V) :
    ExteriorAlgebra.ιMulti R n (fun i ↦ ∑ j, A i j • v j) =
      A.det • ExteriorAlgebra.ιMulti R n v := by
  let b := Pi.basisFun R (Fin n)
  let f := b.constr R v
  let G := (ExteriorAlgebra.ιMulti R n).compLinearMap f
  have hv (i : Fin n) : f (b i) = v i := b.constr_basis R v i
  have hA (i : Fin n) : f (A i) = ∑ j, A i j • v j := by
    unfold f b
    rw [Basis.constr_apply_fintype,Pi.basisFun_equivFun,LinearEquiv.refl_apply]
  have hd : b.det (fun i ↦ A i) = A.det := by
    rw [Basis.det_apply,← Matrix.det_transpose A]
    congr 1
  have hG := alternatingMap_apply_eq_det_smul_basis b G (fun i ↦ A i)
  change ExteriorAlgebra.ιMulti R n (fun i ↦ f (A i)) =
    b.det (fun i ↦ A i) • ExteriorAlgebra.ιMulti R n (fun i ↦ f (b i)) at hG
  simpa only [hA,hv,hd] using hG

end NHBandPoisson
