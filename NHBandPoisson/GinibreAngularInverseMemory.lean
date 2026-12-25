module

public import NHBandPoisson.GinibreGeometricMemory

/-! A quadratic error in old increments has geometrically decaying memory in the new ones. -/

@[expose] public noncomputable section

open Function
open scoped BigOperators

namespace NHBandPoisson

theorem ginibreAngularInverseMemory_le {J : Type*} [Fintype J] (prev : J → J)
    {a b K D : ℝ} (ha : 0≤a) (hab : a<b) (hb : b<1) (hK : 0≤K) (hD : 0≤D)
    (N : ℕ) (u v e : J → ℝ) (hu₀ : ∀ j, 0≤u j) (hv : ∀ j, 0≤v j)
    (hu : ∀ j, u j ≤ K*∑ m ∈ Finset.range N, a^m*v (prev^[m] j))
    (he : ∀ j, e j ≤ D*∑ m ∈ Finset.range N, a^m*((u (prev (prev^[m] j)))^2+(u (prev^[m] j))^2))
    (j : J) :
    u j ≤ K*ginibreGeometricMemory prev b v j ∧
    e j ≤ D*(K^2*(1-a)⁻¹)*(1-a/b)⁻¹*(1+b⁻¹)*
      ginibreGeometricMemory prev b (fun i ↦ (v i)^2) j := by
  have hb₀ : 0<b := ha.trans_lt hab
  have ha₁ : a<1 := hab.trans hb
  have hQ : 0≤K^2*(1-a)⁻¹ := by positivity
  constructor
  · refine (hu j).trans (mul_le_mul_of_nonneg_left ?_ hK)
    calc
      _ ≤ ∑ m ∈ Finset.range N, b^m*v (prev^[m] j) :=
        Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hab.le _) (hv _)
      _ ≤ _ := sum_ginibreGeometricMemory_le prev hb₀.le hb v hv N j
  · let v₂ (i : J) := (v i)^2
    let A := ginibreGeometricMemory prev a v₂
    let B := ginibreGeometricMemory prev b v₂
    let Q := K^2*(1-a)⁻¹
    let c := (1-a/b)⁻¹
    have hc : 0≤c := inv_nonneg.mpr (sub_nonneg.mpr ((div_lt_one hb₀).mpr hab).le)
    have hSquare (i : J) : (u i)^2 ≤ Q*A i := by
      calc
        _ ≤ (K*∑ m ∈ Finset.range N, a^m*v (prev^[m] i))^2 :=
          pow_le_pow_left₀ (hu₀ i) (hu i) _
        _ = K^2*(∑ m ∈ Finset.range N, a^m*v (prev^[m] i))^2 := mul_pow _ _ _
        _ ≤ K^2*((1-a)⁻¹*A i) := mul_le_mul_of_nonneg_left
          (sq_sum_ginibreGeometricMemory_le prev ha ha₁ v N i) (sq_nonneg _)
        _ = _ := by unfold Q; ring
    have hNext (m : ℕ) : prev (prev^[m] j)=prev^[m] (prev j) := by
      rw [← Function.iterate_succ_apply,Function.iterate_succ_apply']
    have hShift : B (prev j)≤b⁻¹*B j := by
      have h := pow_mul_ginibreGeometricMemory_shift_le prev hb₀.le le_rfl hb v₂
        (fun i ↦ sq_nonneg (v i)) 1 j
      change b^1*B (prev^[1] j)≤B j at h
      rw [pow_one,Function.iterate_one] at h
      calc
        _ = b⁻¹*(b*B (prev j)) := by rw [← mul_assoc,inv_mul_cancel₀ hb₀.ne',one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hb₀.le)
    have hConv (i : J) : (∑ m ∈ Finset.range N, a^m*A (prev^[m] i))≤c*B i :=
      sum_ginibreGeometricMemory_convolution_le prev ha hab hb v₂ (fun i ↦ sq_nonneg (v i)) N i
    calc
      e j ≤ D*∑ m ∈ Finset.range N, a^m*((u (prev (prev^[m] j)))^2+(u (prev^[m] j))^2) := he j
      _ ≤ D*∑ m ∈ Finset.range N, a^m*(Q*A (prev^[m] (prev j))+Q*A (prev^[m] j)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ ?_) hD
        rw [← hNext m]
        exact mul_le_mul_of_nonneg_left (add_le_add (hSquare _) (hSquare _)) (pow_nonneg ha _)
      _ = D*Q*((∑ m ∈ Finset.range N, a^m*A (prev^[m] (prev j)))+
          (∑ m ∈ Finset.range N, a^m*A (prev^[m] j))) := by
        rw [mul_assoc]
        apply congrArg (fun x : ℝ ↦ D*x)
        rw [← Finset.sum_add_distrib,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m _
        ring
      _ ≤ D*Q*(c*(b⁻¹*B j)+c*B j) :=
        mul_le_mul_of_nonneg_left
          (add_le_add ((hConv (prev j)).trans (mul_le_mul_of_nonneg_left hShift hc)) (hConv j))
          (mul_nonneg hD hQ)
      _ = _ := by
        change _ = D*Q*c*(1+b⁻¹)*B j
        ring

end NHBandPoisson
