module

public import NHBandPoisson.Model
public import NHBandPoisson.GinibreComplexFrobenius

/-! The rank-one spatial mean has a rowwise norm bound. A bounded
microscopic base potential therefore contributes an O(W⁻¹/²) residual. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexConjugate

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "M" => Matrix J J ℂ

def crossoverArcAmplitudeNeighborMass (q : J→ℂ) (i : J) : ℝ :=
  ∑ j : J,if Adjacent i j then ‖q j‖^2 else 0

def crossoverArcAmplitudeMeanKernel (q : J→ℂ) : M :=
  Matrix.of fun i j ↦ if Adjacent i j then
    q i*conj (q j)/(crossoverArcAmplitudeNeighborMass q i:ℂ) else 0

theorem sq_norm_le_crossoverArcAmplitudeNeighborMass (q : J→ℂ) (i : J) :
    ‖q i‖^2≤crossoverArcAmplitudeNeighborMass q i := by
  have h := Finset.single_le_sum (f:=fun j : J ↦ if Adjacent i j then ‖q j‖^2 else 0)
    (fun j _ ↦ by split_ifs <;> positivity) (Finset.mem_univ i)
  simpa [crossoverArcAmplitudeNeighborMass,Adjacent] using h

theorem sum_sq_norm_crossoverArcAmplitudeMeanKernel_row_le
    (q : J→ℂ) (hq : ∀ i,q i≠0) (i : J) :
    (∑ j : J,‖crossoverArcAmplitudeMeanKernel q i j‖^2)≤1 := by
  let m := crossoverArcAmplitudeNeighborMass q i
  have hM : ‖q i‖^2≤m := sq_norm_le_crossoverArcAmplitudeNeighborMass q i
  have hm : 0<m := (sq_pos_of_pos (norm_pos_iff.mpr (hq i))).trans_le hM
  have h (j : J) : ‖crossoverArcAmplitudeMeanKernel q i j‖^2=
      (‖q i‖^2/m^2)*(if Adjacent i j then ‖q j‖^2 else 0) := by
    by_cases hj : Adjacent i j
    · simp only [crossoverArcAmplitudeMeanKernel,Matrix.of_apply,ite_eq_left hj,norm_div,norm_mul,
        Complex.norm_conj,Complex.norm_real,show ‖crossoverArcAmplitudeNeighborMass q i‖=m from Real.norm_of_nonneg hm.le,
        div_pow,mul_pow]
      ring
    · simp [crossoverArcAmplitudeMeanKernel,hj]
  simp only [h,← Finset.mul_sum]
  change (‖q i‖^2/m^2)*m≤1
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (sq_pos_of_pos hm)).mpr
  rw [one_mul,pow_two m]
  exact mul_le_mul_of_nonneg_right hM hm.le

theorem ginibreComplexFrobeniusSq_crossoverArcAmplitudeMeanKernel_le
    (q : J→ℂ) (hq : ∀ i,q i≠0) :
    ginibreComplexFrobeniusSq (crossoverArcAmplitudeMeanKernel q)≤(l+1:ℝ) := by
  unfold ginibreComplexFrobeniusSq
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _i : J,(1:ℝ) := Finset.sum_le_sum fun i _ ↦ sum_sq_norm_crossoverArcAmplitudeMeanKernel_row_le q hq i
    _ = _ := by simp [Nat.cast_succ]

theorem ginibreComplexFrobeniusSq_crossoverArcMeanBaseResidual_le
    (q a : J→ℂ) (hq : ∀ i,q i≠0) (ε : ℂ) {B : ℝ} (hB : ∀ i,‖a i‖≤B) :
    ginibreComplexFrobeniusSq (Matrix.diagonal (fun i ↦ ε*a i)*(crossoverArcAmplitudeMeanKernel q-1))≤
      4*(l+1:ℝ)*‖ε‖^2*B^2 := by
  let K := crossoverArcAmplitudeMeanKernel q
  have h₁ : ginibreComplexFrobeniusSq (-(1:M))=(l+1:ℝ) := by
    unfold ginibreComplexFrobeniusSq
    simp only [Matrix.neg_apply,norm_neg,Matrix.one_apply]
    have h (i j : J) : ‖(if i=j then (1:ℂ) else 0)‖^2=if i=j then 1 else (0:ℝ) := by
      by_cases hij : i=j <;> simp [hij]
    simp only [h,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    simp [Nat.cast_succ]
  have hK : ginibreComplexFrobeniusSq (K-1)≤4*(l+1:ℝ) := by
    rw [sub_eq_add_neg]
    exact (ginibreComplexFrobeniusSq_add_le K (-(1:M))).trans (by
      rw [h₁]
      linarith only [ginibreComplexFrobeniusSq_crossoverArcAmplitudeMeanKernel_le q hq])
  have h : ginibreComplexFrobeniusSq (Matrix.diagonal (fun i ↦ ε*a i)*(K-1))≤
      (‖ε‖^2*B^2)*ginibreComplexFrobeniusSq (K-1) := by
    simp only [ginibreComplexFrobeniusSq,Matrix.diagonal_mul,norm_mul,mul_pow,Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hB i) 2) (sq_nonneg _)) (sq_nonneg _)
  exact (h.trans (mul_le_mul_of_nonneg_left hK (mul_nonneg (sq_nonneg _) (sq_nonneg _)))).trans_eq (by ring)

theorem ginibreComplexFrobeniusSq_crossoverArcMeanBaseResidual_le_width
    (q a : J→ℂ) (hq : ∀ i,q i≠0) (ε : ℂ) {W B : ℝ} (hW : 0<W)
    (hε : W*(l+1:ℝ)*‖ε‖^2=1) (hB : ∀ i,‖a i‖≤B) :
    ginibreComplexFrobeniusSq (Matrix.diagonal (fun i ↦ ε*a i)*(crossoverArcAmplitudeMeanKernel q-1))≤
      4*B^2/W := by
  refine (ginibreComplexFrobeniusSq_crossoverArcMeanBaseResidual_le q a hq ε hB).trans_eq ?_
  apply (eq_div_iff hW.ne').mpr
  calc
    _ = (4*B^2)*(W*(l+1:ℝ)*‖ε‖^2) := by ring
    _ = _ := by rw [hε,mul_one]

end NHBandPoisson
