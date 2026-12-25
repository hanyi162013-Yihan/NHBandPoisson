module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Bounds for the geometric sums in the nonlinear inverse of the angular transfer. -/

@[expose] public noncomputable section

open Function
open scoped BigOperators

namespace NHBandPoisson

variable {J : Type*} [Fintype J]

def ginibreGeometricMemory (prev : J → J) (a : ℝ) (v : J → ℝ) (j : J) : ℝ :=
  ∑' n : ℕ, a^n*v (prev^[n] j)

theorem summable_ginibreGeometricMemory (prev : J → J) {a : ℝ}
    (ha₀ : 0≤a) (ha₁ : a<1) (v : J → ℝ) (hv : ∀ j, 0≤v j) (j : J) :
    Summable (fun n : ℕ ↦ a^n*v (prev^[n] j)) := by
  let V := ∑ i, v i
  have hs := (summable_geometric_of_lt_one ha₀ ha₁).mul_right V
  refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (pow_nonneg ha₀ _) (hv _)) (fun n ↦ ?_) hs
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun i _ ↦ hv i) (Finset.mem_univ _))
    (pow_nonneg ha₀ _)

omit [Fintype J] in
theorem ginibreGeometricMemory_nonneg (prev : J → J) {a : ℝ}
    (ha : 0≤a) (v : J → ℝ) (hv : ∀ j, 0≤v j) (j : J) :
    0≤ginibreGeometricMemory prev a v j :=
  tsum_nonneg fun n ↦ mul_nonneg (pow_nonneg ha n) (hv _)

theorem sum_ginibreGeometricMemory_le (prev : J → J) {a : ℝ}
    (ha₀ : 0≤a) (ha₁ : a<1) (v : J → ℝ) (hv : ∀ j, 0≤v j) (N : ℕ) (j : J) :
    (∑ n ∈ Finset.range N, a^n*v (prev^[n] j)) ≤ ginibreGeometricMemory prev a v j :=
  (summable_ginibreGeometricMemory prev ha₀ ha₁ v hv j).sum_le_tsum _ fun n _ ↦
    mul_nonneg (pow_nonneg ha₀ n) (hv _)

theorem pow_mul_ginibreGeometricMemory_shift_le (prev : J → J) {a b : ℝ}
    (ha : 0≤a) (hab : a≤b) (hb : b<1) (v : J → ℝ) (hv : ∀ j, 0≤v j) (m : ℕ) (j : J) :
    b^m*ginibreGeometricMemory prev a v (prev^[m] j) ≤ ginibreGeometricMemory prev b v j := by
  have hb₀ : 0≤b := ha.trans hab
  have hs := summable_ginibreGeometricMemory prev hb₀ hb v hv j
  have hsA := (summable_ginibreGeometricMemory prev ha (hab.trans_lt hb) v hv (prev^[m] j)).mul_left (b^m)
  have hsB : Summable (fun n : ℕ ↦ b^(n+m)*v (prev^[n+m] j)) :=
    (summable_nat_add_iff m).mpr hs
  unfold ginibreGeometricMemory
  rw [← tsum_mul_left]
  calc
    _ ≤ ∑' n : ℕ, b^(n+m)*v (prev^[n+m] j) := by
      apply hsA.tsum_le_tsum _ hsB
      intro n
      rw [pow_add,Function.iterate_add_apply,← mul_assoc,mul_comm (b^n) (b^m)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab _) (pow_nonneg hb₀ _)) (hv _)
    _ ≤ _ := by
      rw [← hs.sum_add_tsum_nat_add m]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun n _ ↦ mul_nonneg (pow_nonneg hb₀ _) (hv _))

theorem sum_ginibreGeometricMemory_convolution_le (prev : J → J) {a b : ℝ}
    (ha : 0≤a) (hab : a<b) (hb : b<1) (v : J → ℝ) (hv : ∀ j, 0≤v j) (N : ℕ) (j : J) :
    (∑ m ∈ Finset.range N, a^m*ginibreGeometricMemory prev a v (prev^[m] j)) ≤
      (1-a/b)⁻¹*ginibreGeometricMemory prev b v j := by
  have hb₀ : 0<b := ha.trans_lt hab
  have hq₀ : 0≤a/b := div_nonneg ha hb₀.le
  have hq : a/b<1 := (div_lt_one hb₀).mpr hab
  let B := ginibreGeometricMemory prev b v j
  have hB : 0≤B := ginibreGeometricMemory_nonneg prev hb₀.le v hv j
  calc
    _ ≤ ∑ m ∈ Finset.range N, (a/b)^m*B := by
      apply Finset.sum_le_sum
      intro m _
      have h := pow_mul_ginibreGeometricMemory_shift_le prev ha hab.le hb v hv m j
      calc
        _ = (a/b)^m*(b^m*ginibreGeometricMemory prev a v (prev^[m] j)) := by
          rw [← mul_assoc,← mul_pow,div_mul_cancel₀ a hb₀.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left h (pow_nonneg hq₀ m)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      apply mul_le_mul_of_nonneg_right _ hB
      rw [← tsum_geometric_of_lt_one hq₀ hq]
      exact (summable_geometric_of_lt_one hq₀ hq).sum_le_tsum _ (fun m _ ↦ pow_nonneg hq₀ _)

theorem sq_sum_ginibreGeometricMemory_le (prev : J → J) {a : ℝ}
    (ha₀ : 0≤a) (ha₁ : a<1) (v : J → ℝ) (N : ℕ) (j : J) :
    (∑ n ∈ Finset.range N, a^n*v (prev^[n] j))^2 ≤
      (1-a)⁻¹*ginibreGeometricMemory prev a (fun i ↦ (v i)^2) j := by
  let f (n : ℕ) := Real.sqrt (a^n)
  let g (n : ℕ) := Real.sqrt (a^n)*v (prev^[n] j)
  have hF (n : ℕ) : (f n)^2=a^n := Real.sq_sqrt (pow_nonneg ha₀ _)
  have hG (n : ℕ) : (g n)^2=a^n*(v (prev^[n] j))^2 := by
    dsimp only [g]
    rw [mul_pow,Real.sq_sqrt (pow_nonneg ha₀ _)]
  have hFG (n : ℕ) : f n*g n=a^n*v (prev^[n] j) := by
    rw [← mul_assoc,← pow_two,hF]
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) f g
  simp only [hF,hG,hFG] at h
  refine h.trans (mul_le_mul ?_ ?_ (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity))
  · rw [← tsum_geometric_of_lt_one ha₀ ha₁]
    exact (summable_geometric_of_lt_one ha₀ ha₁).sum_le_tsum _ (fun n _ ↦ pow_nonneg ha₀ _)
  · exact sum_ginibreGeometricMemory_le prev ha₀ ha₁ _ (fun _ ↦ sq_nonneg _) N j

end NHBandPoisson
