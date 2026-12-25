module

public import NHBandPoisson.ExteriorBilinearTopCoefficient
public import NHBandPoisson.CircularGaussianNilpotentExponential
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.Order.Preorder.Finite

/-! A scalar readout of an exterior exponential gives its ordinary determinant. -/

@[expose] public noncomputable section

open Module Matrix ExteriorAlgebra
open scoped BigOperators

namespace NHBandPoisson

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

def exteriorTopReadout {N : ℕ} (b : Basis (Fin N) ℂ V) : ExteriorAlgebra ℂ V →ₗ[ℂ] ℂ :=
  b.ExteriorAlgebra.coord Finset.univ

theorem exteriorTopReadout_ιMulti_basis {N : ℕ} (b : Basis (Fin N) ℂ V) :
    exteriorTopReadout b (ιMulti ℂ N b) = 1 := by
  have hN : (Finset.univ : Finset (Fin N)).card = N := by rw [Finset.card_univ,Fintype.card_fin]
  let s : Set.powersetCard (Fin N) N := Set.powersetCard.ofCard hN
  let e := Set.powersetCard.ofFinEmbEquiv.symm s
  have he : (e : Fin N → Fin N) = id := e.strictMono.eq_id
  have hB : b.ExteriorAlgebra Finset.univ = ιMulti ℂ N b := by
    rw [ExteriorAlgebra.basis_apply_ofCard b hN]
    change ιMulti ℂ N (b ∘ e) = _
    rw [he,Function.comp_id]
  rw [← hB,exteriorTopReadout,Basis.coord_apply,Basis.repr_self,Finsupp.single_eq_same]

theorem exteriorTopReadout_eq_zero_of_mem_grade {N d : ℕ} (b : Basis (Fin N) ℂ V)
    (hd : d ≠ N) {x : ExteriorAlgebra ℂ V}
    (hx : x ∈ (LinearMap.range (ι ℂ : V →ₗ[ℂ] ExteriorAlgebra ℂ V))^d) :
    exteriorTopReadout b x = 0 := by
  let W := (LinearMap.range (ι ℂ : V →ₗ[ℂ] ExteriorAlgebra ℂ V))^d
  let y : W := ⟨x,hx⟩
  let c := b.exteriorPower d
  let f := (exteriorTopReadout b).comp W.subtype
  have h0 (s : Set.powersetCard (Fin N) d) : f (c s) = 0 := by
    have hs : (s : Finset (Fin N)) ≠ Finset.univ := by
      intro h
      apply hd
      rw [← s.property,h,Finset.card_univ,Fintype.card_fin]
    change exteriorTopReadout b (↑(b.exteriorPower d s) : ExteriorAlgebra ℂ V) = 0
    rw [← ExteriorAlgebra.basis_eq_coe_basis,exteriorTopReadout,Basis.coord_apply,Basis.repr_self,
      Finsupp.single_eq_of_ne hs.symm]
  change f y = 0
  rw [← c.sum_repr y,map_sum]
  apply Finset.sum_eq_zero
  intro s _
  rw [map_smul,h0,smul_zero]

theorem exteriorBilinearAction_pow_mem_grade {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (x y : Fin n → V) (d : ℕ) :
    (exteriorBilinearAction A x y)^d ∈ (LinearMap.range (ι ℂ : V →ₗ[ℂ] ExteriorAlgebra ℂ V))^(2*d) := by
  let W := LinearMap.range (ι ℂ : V →ₗ[ℂ] ExteriorAlgebra ℂ V)
  have h : exteriorBilinearAction A x y ∈ W^2 := by
    unfold exteriorBilinearAction
    rw [pow_two]
    apply Submodule.sum_mem
    intro i _
    exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ _) (LinearMap.mem_range_self _ _)
  change (exteriorBilinearAction A x y)^d ∈ W^(2*d)
  rw [pow_mul]
  exact Submodule.pow_mem_pow _ h _

def exteriorDeterminantReadout {n : ℕ} (b : Basis (Fin (n+n)) ℂ V) :
    ExteriorAlgebra ℂ V →ₗ[ℂ] ℂ :=
  ((-1:ℂ)^(∑ i ∈ Finset.range n, i))⁻¹ • exteriorTopReadout b

theorem exteriorDeterminantReadout_finiteAlgebraExponential {n : ℕ}
    (b : Basis (Fin (n+n)) ℂ V) (A : Matrix (Fin n) (Fin n) ℂ) :
    exteriorDeterminantReadout b (finiteAlgebraExponential n
      (exteriorBilinearAction A (fun i ↦ b (Fin.castAdd n i)) (fun j ↦ b (Fin.natAdd n j)))) =
      A.det := by
  let x (i : Fin n) := b (Fin.castAdd n i)
  let y (i : Fin n) := b (Fin.natAdd n i)
  let S := exteriorBilinearAction A x y
  let ℓ := exteriorTopReadout b
  let t := (-1:ℂ)^(∑ i ∈ Finset.range n, i)
  have ht : t ≠ 0 := pow_ne_zero _ (by norm_num)
  have hP : ιMulti ℂ n x * ιMulti ℂ n y = ιMulti ℂ (n+n) b := by
    simp only [ιMulti_apply,List.ofFn_add,List.prod_append]
    rfl
  have hTop : ℓ (((n.factorial:ℂ)⁻¹) • S^n) = t*A.det := by
    rw [exteriorBilinearAction_top_coefficient A x y,map_smul,hP]
    change (t*A.det) • exteriorTopReadout b (ιMulti ℂ (n+n) b) = _
    rw [exteriorTopReadout_ιMulti_basis,smul_eq_mul,mul_one]
  have hBase : ℓ (finiteAlgebraExponential n S) = t*A.det := by
    unfold finiteAlgebraExponential
    rw [map_sum,Finset.sum_eq_single n]
    · exact hTop
    · intro d hm hd
      have hdn : 2*d ≠ n+n := by
        have h := Finset.mem_range.mp hm
        omega
      rw [map_smul,show ℓ (S^d) = 0 from exteriorTopReadout_eq_zero_of_mem_grade b hdn
        (exteriorBilinearAction_pow_mem_grade A x y d),smul_zero]
    · simp
  change t⁻¹ * ℓ (finiteAlgebraExponential n S) = A.det
  rw [hBase,← mul_assoc,inv_mul_cancel₀ ht,one_mul]

end NHBandPoisson
