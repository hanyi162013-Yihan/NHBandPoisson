module

public import NHBandPoisson.GinibreGeometricMemory
public import Mathlib.GroupTheory.Perm.Basic

/-! Geometric memory preserves the quadratic and quartic sum scales. -/

@[expose] public noncomputable section

open Filter Function
open scoped BigOperators Topology

namespace NHBandPoisson

variable {J : Type*} [Fintype J]

theorem sum_ginibreGeometricMemory_eq (prev : J ≃ J) {b : ℝ}
    (hb : 0≤b) (hb' : b<1) (v : J → ℝ) (hv : ∀ i, 0≤v i) :
    (∑ i, ginibreGeometricMemory prev b v i)=(1-b)⁻¹*∑ i, v i := by
  let V := ∑ i, v i
  let f (N : ℕ) := ∑ i : J, ∑ m ∈ Finset.range N, b^m*v (prev^[m] i)
  have h₁ : Tendsto f atTop (𝓝 (∑ i, ginibreGeometricMemory prev b v i)) :=
    tendsto_finsetSum _ fun i _ ↦
      (summable_ginibreGeometricMemory prev hb hb' v hv i).hasSum.tendsto_sum_nat
  have h₂ : Tendsto (fun N ↦ (∑ m ∈ Finset.range N, b^m)*V) atTop
      (𝓝 ((1-b)⁻¹*V)) := by
    rw [← tsum_geometric_of_lt_one hb hb']
    exact (summable_geometric_of_lt_one hb hb').hasSum.tendsto_sum_nat.mul_const V
  have hIdentity (N : ℕ) : f N=(∑ m ∈ Finset.range N, b^m)*V := by
    unfold f V
    rw [Finset.sum_comm,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m _
    rw [← Finset.mul_sum,← Equiv.Perm.coe_pow,Equiv.sum_comp]
  exact tendsto_nhds_unique h₁ (h₂.congr (fun N ↦ (hIdentity N).symm))

theorem sq_ginibreGeometricMemory_le (prev : J → J) {b : ℝ}
    (hb : 0≤b) (hb' : b<1) (v : J → ℝ) (hv : ∀ i, 0≤v i) (i : J) :
    (ginibreGeometricMemory prev b v i)^2≤
      (1-b)⁻¹*ginibreGeometricMemory prev b (fun j ↦ (v j)^2) i := by
  have h := (summable_ginibreGeometricMemory prev hb hb' v hv i).hasSum.tendsto_sum_nat
  exact le_of_tendsto' (h.pow 2) (fun N ↦ sq_sum_ginibreGeometricMemory_le prev hb hb' v N i)

theorem pow_four_ginibreGeometricMemory_le (prev : J → J) {b : ℝ}
    (hb : 0≤b) (hb' : b<1) (v : J → ℝ) (hv : ∀ i, 0≤v i) (i : J) :
    (ginibreGeometricMemory prev b v i)^4≤
      ((1-b)⁻¹)^3*ginibreGeometricMemory prev b (fun j ↦ (v j)^4) i := by
  let B := (1-b)⁻¹
  let v₂ (i : J) := (v i)^2
  have hB : 0<B := inv_pos.mpr (sub_pos.mpr hb')
  have hV₂ (i : J) : 0≤v₂ i := sq_nonneg _
  have h₁ := sq_ginibreGeometricMemory_le prev hb hb' v hv i
  have h₂ := sq_ginibreGeometricMemory_le prev hb hb' v₂ hV₂ i
  have hEq : (fun j ↦ (v₂ j)^2) = fun j ↦ (v j)^4 := by
    funext j
    dsimp [v₂]
    ring
  rw [hEq] at h₂
  calc
    _ = ((ginibreGeometricMemory prev b v i)^2)^2 := by ring
    _ ≤ (B*ginibreGeometricMemory prev b v₂ i)^2 :=
      pow_le_pow_left₀ (sq_nonneg _) h₁ 2
    _ = B^2*(ginibreGeometricMemory prev b v₂ i)^2 := mul_pow _ _ _
    _ ≤ B^2*(B*ginibreGeometricMemory prev b (fun j ↦ (v j)^4) i) :=
      mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)
    _ = _ := by change _=B^3*_ ; ring

theorem sum_pow_ginibreGeometricMemory_bounds (prev : J ≃ J) {b K : ℝ}
    (hb : 0≤b) (hb' : b<1) (hK : 0≤K) (u v : J → ℝ) (hu : ∀ i, 0≤u i) (hv : ∀ i, 0≤v i)
    (h : ∀ i, u i≤K*ginibreGeometricMemory prev b v i) :
    (∑ i, (u i)^2)≤(K/(1-b))^2*∑ i, (v i)^2 ∧
      (∑ i, (u i)^4)≤(K/(1-b))^4*∑ i, (v i)^4 := by
  let B := (1-b)⁻¹
  constructor
  · calc
      _ ≤ ∑ i, (K^2*B)*ginibreGeometricMemory prev b (fun j ↦ (v j)^2) i := by
        apply Finset.sum_le_sum
        intro i _
        have hi := pow_le_pow_left₀ (hu i) (h i) 2
        rw [mul_pow] at hi
        exact hi.trans ((mul_le_mul_of_nonneg_left
          (sq_ginibreGeometricMemory_le prev hb hb' v hv i) (sq_nonneg K)).trans_eq (by
            change K^2*(B*_)=(K^2*B)*_
            ring))
      _ = _ := by
        rw [← Finset.mul_sum,sum_ginibreGeometricMemory_eq prev hb hb' _ (fun _ ↦ sq_nonneg _)]
        simp only [div_eq_mul_inv,B]
        ring
  · calc
      _ ≤ ∑ i, (K^4*B^3)*ginibreGeometricMemory prev b (fun j ↦ (v j)^4) i := by
        apply Finset.sum_le_sum
        intro i _
        have hi := pow_le_pow_left₀ (hu i) (h i) 4
        rw [mul_pow] at hi
        exact hi.trans ((mul_le_mul_of_nonneg_left
          (pow_four_ginibreGeometricMemory_le prev hb hb' v hv i) (pow_nonneg hK 4)).trans_eq (by
            change K^4*(B^3*_)=(K^4*B^3)*_
            ring))
      _ = _ := by
        rw [← Finset.mul_sum,sum_ginibreGeometricMemory_eq prev hb hb' _ (fun i ↦ pow_nonneg (hv i) 4)]
        simp only [div_eq_mul_inv,B]
        ring

end NHBandPoisson
