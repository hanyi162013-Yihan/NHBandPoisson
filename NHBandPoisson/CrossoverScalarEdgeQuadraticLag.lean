module

public import NHBandPoisson.CrossoverCriticalLagArithmetic

/-! The two-sided geometric sums in the scalar edge trace-square
contractions, including offsets up to two sites. -/

@[expose] public noncomputable section

open Filter Set
open scoped BigOperators

namespace NHBandPoisson

def crossoverScalarEdgeLagDegree (u v j : ℤ) : ℕ :=
  j.natAbs+(u-j).natAbs+(v-j).natAbs

def crossoverScalarEdgeLagFactor (r : ℝ) (u v : ℤ) : ℝ :=
  r^crossoverScalarEdgeLagDegree u v (-1) +
    r^crossoverScalarEdgeLagDegree u v 0 +
    r^crossoverScalarEdgeLagDegree u v 1 +
    (r^crossoverScalarEdgeLagDegree u v (-2) +
      r^crossoverScalarEdgeLagDegree u v 2)/(1-r^3)

private theorem int_natAbs_of_nonpos {n : ℤ} (h : n ≤ 0) : (n.natAbs:ℤ) = -n := by
  rw [← Int.natAbs_neg n]
  exact Int.natAbs_of_nonneg (by omega)

private theorem crossoverScalarEdgeLagDegree_pos_tail {u v : ℤ} (hu : u ≤ 2) (hv : v ≤ 2) (n : ℕ) :
    crossoverScalarEdgeLagDegree u v ((n:ℤ)+2) = crossoverScalarEdgeLagDegree u v 2 + 3*n := by
  have h₀ : (((n:ℤ)+2).natAbs:ℤ) = (n:ℤ)+2 := Int.natAbs_of_nonneg (by omega)
  have h₁ : ((u-((n:ℤ)+2)).natAbs:ℤ) = -(u-((n:ℤ)+2)) := int_natAbs_of_nonpos (by omega)
  have h₂ : ((v-((n:ℤ)+2)).natAbs:ℤ) = -(v-((n:ℤ)+2)) := int_natAbs_of_nonpos (by omega)
  have h₃ : ((u-2).natAbs:ℤ) = -(u-2) := int_natAbs_of_nonpos (by omega)
  have h₄ : ((v-2).natAbs:ℤ) = -(v-2) := int_natAbs_of_nonpos (by omega)
  unfold crossoverScalarEdgeLagDegree
  omega

private theorem crossoverScalarEdgeLagDegree_neg_tail {u v : ℤ} (hu : -2 ≤ u) (hv : -2 ≤ v) (n : ℕ) :
    crossoverScalarEdgeLagDegree u v (-((n:ℤ)+2)) = crossoverScalarEdgeLagDegree u v (-2) + 3*n := by
  have h₀ : ((-((n:ℤ)+2)).natAbs:ℤ) = (n:ℤ)+2 := by
    rw [Int.natAbs_neg]
    exact Int.natAbs_of_nonneg (by omega)
  have h₁ : ((u-(-((n:ℤ)+2))).natAbs:ℤ) = u-(-((n:ℤ)+2)) := Int.natAbs_of_nonneg (by omega)
  have h₂ : ((v-(-((n:ℤ)+2))).natAbs:ℤ) = v-(-((n:ℤ)+2)) := Int.natAbs_of_nonneg (by omega)
  have h₃ : ((u-(-2)).natAbs:ℤ) = u-(-2) := Int.natAbs_of_nonneg (by omega)
  have h₄ : ((v-(-2)).natAbs:ℤ) = v-(-2) := Int.natAbs_of_nonneg (by omega)
  unfold crossoverScalarEdgeLagDegree
  omega

set_option maxHeartbeats 4200000 in
theorem tsum_crossoverScalarEdgeLagKernel {r : ℝ} (hr : |r| < 1)
    {u v : ℤ} (hu : u ∈ Icc (-2:ℤ) 2) (hv : v ∈ Icc (-2:ℤ) 2) :
    (∑' j : ℤ, r^crossoverScalarEdgeLagDegree u v j) = crossoverScalarEdgeLagFactor r u v := by
  let f (j : ℤ) := r^crossoverScalarEdgeLagDegree u v j
  have h₃ : |r^3| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg _) hr (by decide)
  have hGeom : Summable (fun n : ℕ ↦ (r^3)^n) := summable_geometric_of_abs_lt_one h₃
  have hP (n : ℕ) : f ((n:ℤ)+2) = f 2*(r^3)^n := by
    unfold f
    rw [crossoverScalarEdgeLagDegree_pos_tail hu.2 hv.2 n,pow_add,pow_mul]
  have hN (n : ℕ) : f (-((n:ℤ)+2)) = f (-2)*(r^3)^n := by
    unfold f
    rw [crossoverScalarEdgeLagDegree_neg_tail hu.1 hv.1 n,pow_add,pow_mul]
  have hsP : Summable (fun n : ℕ ↦ f (n:ℤ)) := by
    apply (summable_nat_add_iff 2).mp
    simpa only [Nat.cast_add,Nat.cast_ofNat,hP] using hGeom.mul_left (f 2)
  have hsN : Summable (fun n : ℕ ↦ f (-(n:ℤ))) := by
    apply (summable_nat_add_iff 2).mp
    simpa only [Nat.cast_add,Nat.cast_ofNat,hN] using hGeom.mul_left (f (-2))
  have hf : Summable f := summable_int_iff_summable_nat_and_neg.mpr ⟨hsP,hsN⟩
  have hp : (∑' n : ℕ+, f (((n:ℕ):ℤ))) = f 1 + f 2/(1-r^3) := by
    rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ f (n:ℤ))]
    have hs := (summable_nat_add_iff 1).mpr hsP
    rw [← hs.sum_add_tsum_nat_add 1,Finset.sum_range_one]
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,zero_add]
    simp_rw [show ∀ n : ℕ, ((n:ℤ)+1+1)=(n:ℤ)+2 from fun n ↦ by omega,hP]
    rw [tsum_mul_left,tsum_geometric_of_abs_lt_one h₃,div_eq_mul_inv]
  have hn : (∑' n : ℕ+, f (-((n:ℕ):ℤ))) = f (-1) + f (-2)/(1-r^3) := by
    rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ f (-(n:ℤ)))]
    have hs := (summable_nat_add_iff 1).mpr hsN
    rw [← hs.sum_add_tsum_nat_add 1,Finset.sum_range_one]
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,zero_add]
    simp_rw [show ∀ n : ℕ, ((n:ℤ)+1+1)=(n:ℤ)+2 from fun n ↦ by omega,hN]
    rw [tsum_mul_left,tsum_geometric_of_abs_lt_one h₃,div_eq_mul_inv]
  change (∑' j : ℤ, f j) = _
  rw [tsum_int_eq_zero_add_tsum_pnat hf,hp,hn]
  change f 0+(f 1+f 2/(1-r^3))+(f (-1)+f (-2)/(1-r^3)) =
    f (-1)+f 0+f 1+(f (-2)+f 2)/(1-r^3)
  ring

end NHBandPoisson
