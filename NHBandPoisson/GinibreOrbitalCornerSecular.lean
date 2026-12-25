module

public import NHBandPoisson.GinibreComplementaryMinor
public import Mathlib.Topology.Algebra.Module.Cardinality

/-! A principal compression of a diagonal matrix has the characteristic polynomial given by its normal weights. -/

@[expose] public noncomputable section

open Matrix Set

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "J" => I ⊕ Fin 1
local notation "M" => Matrix J J ℂ
local notation "B" => Matrix I I ℂ

private theorem det_ginibreOrbitalCorner_of_notMem
    (z : J → ℂ) (u : ComplexUnitary J) (t : ℂ) (ht : ∀ i, t≠z i) :
    (t • (1:B)-(u.valᴴ*Matrix.diagonal z*u.val).toBlocks₁₁).det =
      ∑ i : J, (‖u.val i (.inr 0)‖^2:ℂ)*∏ j ∈ Finset.univ.erase i, (t-z j) := by
  let v (i : J) := t-z i
  let A := Matrix.diagonal v
  let b : J := .inr 0
  have hA : IsUnit A.det := by
    unfold A
    rw [Matrix.det_diagonal]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ sub_ne_zero.mpr (ht i))
  have hI : A⁻¹=Matrix.diagonal (fun i ↦ (v i)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    unfold A
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one using 2
    funext i
    exact mul_inv_cancel₀ (sub_ne_zero.mpr (ht i))
  have hU : u.valᴴ*u.val=1 := Unitary.star_mul_self_of_mem u.property
  have hD : A=t • (1:M)-Matrix.diagonal z := by
    ext i j
    by_cases hij : i=j <;> simp [A,v,Matrix.smul_apply,hij]
  have hT : u.valᴴ*A*u.val=t • (1:M)-u.valᴴ*Matrix.diagonal z*u.val := by
    rw [hD,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hU]
  have h₁ : (u.valᴴ*A*u.val).toBlocks₁₁=t • (1:B)-(u.valᴴ*Matrix.diagonal z*u.val).toBlocks₁₁ := by
    rw [hT]
    ext i j
    simp [Matrix.toBlocks₁₁,Matrix.sub_apply,Matrix.one_apply]
  have h₂ : (u.valᴴ*A⁻¹*u.val).toBlocks₂₂.det =
      ∑ i : J, (‖u.val i b‖^2:ℂ)*(v i)⁻¹ := by
    rw [Matrix.det_fin_one,hI]
    change (u.valᴴ*Matrix.diagonal (fun i ↦ (v i)⁻¹)*u.val) b b=_
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mul_diagonal,Matrix.conjTranspose_apply]
    have hh : star (u.val i b)*u.val i b=(‖u.val i b‖^2:ℂ) := by
      rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]
    rw [← hh]
    ring
  rw [← h₁,det_toBlocks₁₁_unitaryCompression A u hA,h₂,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hDet : A.det=(∏ j ∈ Finset.univ.erase i, v j)*v i := by
    unfold A
    rw [Matrix.det_diagonal,Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  rw [hDet]
  change ((∏ j ∈ Finset.univ.erase i, v j)*v i)*((‖u.val i b‖^2:ℂ)*(v i)⁻¹)=_
  have hi : v i≠0 := sub_ne_zero.mpr (ht i)
  calc
    _ = (v i*(v i)⁻¹)*((‖u.val i b‖^2:ℂ)*(∏ j ∈ Finset.univ.erase i, v j)) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hi,one_mul]

theorem det_ginibreOrbitalCorner_secular (z : J → ℂ) (u : ComplexUnitary J) (t : ℂ) :
    (t • (1:B)-(u.valᴴ*Matrix.diagonal z*u.val).toBlocks₁₁).det =
      ∑ i : J, (‖u.val i (.inr 0)‖^2:ℂ)*∏ j ∈ Finset.univ.erase i, (t-z j) := by
  let f (v : ℂ) := (v • (1:B)-(u.valᴴ*Matrix.diagonal z*u.val).toBlocks₁₁).det
  let g (v : ℂ) := ∑ i : J, (‖u.val i (.inr 0)‖^2:ℂ)*∏ j ∈ Finset.univ.erase i, (v-z j)
  have hf : Continuous f := ((continuous_id.smul continuous_const).sub continuous_const).matrix_det
  have hg : Continuous g :=
    continuous_finsetSum _ fun i _ ↦
      (continuous_finsetProd _ fun j _ ↦ continuous_id.sub continuous_const).const_mul _
  have hc : IsClosed {t | f t=g t} := isClosed_eq hf hg
  have hs : Dense (Set.range z)ᶜ := Set.Countable.dense_compl ℂ (Set.finite_range z).countable
  have hSub : (Set.range z)ᶜ ⊆ {t | f t=g t} := by
    intro a ha
    exact det_ginibreOrbitalCorner_of_notMem z u a (fun i hi ↦ ha ⟨i,hi.symm⟩)
  have h := closure_minimal hSub hc
  rw [hs.closure_eq] at h
  exact h (Set.mem_univ t)

end NHBandPoisson
