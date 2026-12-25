module

public import NHBandPoisson.BoxIntervalTailGeometry
public import NHBandPoisson.GinibreRingInverseSummability

/-! A local matrix acting on a causal kernel can be replaced in
normalized squared kernel norm by its row sum. The exceptional
diagonal strip and the two ends of the cut have vanishing area. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

variable {L : ℕ} [NeZero L] {R : Type*} [NormedRing R]
local notation "J" => Fin L
local notation "M" => Matrix J J R

def crossoverOrderedMatrix (upper : Bool) (U : M) : M :=
  fun i j ↦ if (if upper then i < j else j < i) then U i j else 0

def crossoverCausalMatrix (U : M) : M := crossoverOrderedMatrix false U

def crossoverRowSumDiagonal (A : M) : M :=
  Matrix.diagonal (fun i ↦ ∑ k,A i k)

private theorem crossover_openBlockDistance_le_of_cyclic_near_cutAway {r : ℕ} {i k : J}
    (hi : i ∉ cyclicBlockBall 0 r) (hk : cyclicBlockDistance i k≤r) :
    openBlockDistance i k≤r := by
  have h₀ : r<cyclicBlockDistance (0:J) i := lt_of_not_ge (fun h ↦ hi (mem_cyclicBlockBall.mpr h))
  rw [cyclicBlockDistance_eq_min_open,lt_min_iff] at h₀
  have h₁ : openBlockDistance (0:J) i=i.val := by simp [openBlockDistance]
  rw [h₁] at h₀
  rw [cyclicBlockDistance_eq_min_open,min_le_iff] at hk
  rcases hk with h|h
  · exact h
  · have hkL := k.isLt
    have hiL := i.isLt
    unfold openBlockDistance at *
    omega

private theorem crossover_causal_order_eq_of_near_cutAway (upper : Bool) {r : ℕ} {i j k : J}
    (hi : i ∉ cyclicBlockBall 0 r) (hj : j ∉ cyclicBlockBall i r)
    (hk : cyclicBlockDistance i k≤r) :
    (if upper then k < j else j < k) ↔ (if upper then i < j else j < i) := by
  have h₁ := crossover_openBlockDistance_le_of_cyclic_near_cutAway hi hk
  have h₂ : r<cyclicBlockDistance i j := lt_of_not_ge (fun h ↦ hj (mem_cyclicBlockBall.mpr h))
  rw [cyclicBlockDistance_eq_min_open,lt_min_iff] at h₂
  have h₂' := h₂.1
  unfold openBlockDistance at h₁ h₂'
  cases upper
  · change j.val < k.val ↔ j.val < i.val
    omega
  · change k.val < j.val ↔ i.val < j.val
    omega

set_option maxHeartbeats 4200000 in
theorem crossover_orderedLocalContraction_error_sq_le
    (upper : Bool) (A U : M) (r : ℕ) {C T B ε : ℝ} (hC : 0≤C) (hT : 0≤T) (hB : 0≤B) (hε : 0≤ε)
    (hA : ∀ i, (∑ k,‖A i k‖)≤C)
    (hTail : ∀ i, (∑ k with r<cyclicBlockDistance i k,‖A i k‖)≤T)
    (hU : ∀ i j,‖U i j‖≤B)
    (hChange : ∀ i j k,openBlockDistance i k≤r → ‖U k j-U i j‖≤ε) :
    let V := crossoverOrderedMatrix upper U
    let S := crossoverRowSumDiagonal A
    (∑ i,∑ j,‖(A*V-S*V) i j‖^2)/(L:ℝ)^2 ≤
      (C*ε+2*B*T)^2+(2*B*C)^2*(2*(2*(r:ℝ)+1)/(L:ℝ)) := by
  intro V S
  let f (i j k : J) := ‖A i k‖*‖V k j-V i j‖
  have hV (i j : J) : ‖V i j‖≤B := by
    by_cases h : if upper then i < j else j < i
    · simpa only [V,crossoverOrderedMatrix,ite_eq_left h] using hU i j
    · simpa only [V,crossoverOrderedMatrix,ite_eq_right h,norm_zero] using hB
  have hDiff (i j : J) : ‖(A*V-S*V) i j‖≤∑ k,f i j k := by
    unfold S crossoverRowSumDiagonal
    rw [Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_apply,
      Finset.sum_mul,← Finset.sum_sub_distrib]
    simp only [← mul_sub]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ norm_mul_le _ _)
  have hAll (i j : J) : ‖(A*V-S*V) i j‖≤2*B*C := by
    refine (hDiff i j).trans ?_
    calc
      _ ≤ ∑ k,‖A i k‖*(2*B) := by
        apply Finset.sum_le_sum
        intro k _
        refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
        simpa only [two_mul] using add_le_add (hV k j) (hV i j)
      _ = (∑ k,‖A i k‖)*(2*B) := (Finset.sum_mul ..).symm
      _ ≤ _ := (mul_le_mul_of_nonneg_right (hA i) (by positivity)).trans_eq (by ring)
  have hGood (i j : J) (hi : i ∉ cyclicBlockBall 0 r) (hj : j ∉ cyclicBlockBall i r) :
      ‖(A*V-S*V) i j‖≤C*ε+2*B*T := by
    let D := (Finset.univ : Finset J).filter fun k ↦ r<cyclicBlockDistance i k
    have hPoint (k : J) : f i j k≤‖A i k‖*ε+(↑D : Set J).indicator (fun k ↦ (2*B)*‖A i k‖) k := by
      by_cases hk : cyclicBlockDistance i k≤r
      · have hD : k∉D := fun h ↦ (not_lt_of_ge hk) (Finset.mem_filter.mp h).2
        have hOrder := crossover_causal_order_eq_of_near_cutAway upper hi hj hk
        have he : ‖V k j-V i j‖≤ε := by
          unfold V crossoverOrderedMatrix
          by_cases h : if upper then i < j else j < i
          · rw [ite_eq_left h,ite_eq_left (hOrder.mpr h)]
            exact hChange i j k (crossover_openBlockDistance_le_of_cyclic_near_cutAway hi hk)
          · rw [ite_eq_right h,ite_eq_right (mt hOrder.mp h),sub_self,norm_zero]
            exact hε
        rw [Set.indicator_of_notMem hD,add_zero]
        exact mul_le_mul_of_nonneg_left he (norm_nonneg _)
      · have hD : k∈D := Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_not_ge hk⟩
        rw [Set.indicator_of_mem hD]
        have hh : ‖V k j-V i j‖≤2*B :=
          (norm_sub_le _ _).trans (by simpa only [two_mul] using add_le_add (hV k j) (hV i j))
        exact ((mul_le_mul_of_nonneg_left hh (norm_nonneg _)).trans_eq (mul_comm _ _)).trans
          (le_add_of_nonneg_left (mul_nonneg (norm_nonneg _) hε))
    refine (hDiff i j).trans ((Finset.sum_le_sum fun k _ ↦ hPoint k).trans ?_)
    rw [Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_indicator_subset _ (Finset.subset_univ D),
      ← Finset.mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_right (hA i) hε)
      (mul_le_mul_of_nonneg_left (hTail i) (by positivity))
  let e := (C*ε+2*B*T)^2
  let b := (2*B*C)^2
  let H := cyclicBlockBall (0:J) r
  let D (i : J) := cyclicBlockBall i r
  have hEntry (i j : J) :
      ‖(A*V-S*V) i j‖^2≤ e+((↑H : Set J).indicator (fun _ ↦ b) i+(↑(D i) : Set J).indicator (fun _ ↦ b) j) := by
    by_cases hi : i∈H
    · rw [Set.indicator_of_mem hi]
      exact (pow_le_pow_left₀ (norm_nonneg _) (hAll i j) _).trans
        ((le_add_of_nonneg_right (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)).trans
          (le_add_of_nonneg_left (sq_nonneg _)))
    · by_cases hj : j∈D i
      · rw [Set.indicator_of_mem hj,Set.indicator_of_notMem hi,zero_add]
        exact (pow_le_pow_left₀ (norm_nonneg _) (hAll i j) _).trans (le_add_of_nonneg_left (sq_nonneg _))
      · exact (pow_le_pow_left₀ (norm_nonneg _) (hGood i j hi hj) _).trans (le_add_of_nonneg_right (add_nonneg
          (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _) (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)))
  have hL : 0<(L:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hSum : (∑ i,∑ j,‖(A*V-S*V) i j‖^2)≤(L:ℝ)^2*e+b*(2*(2*(r:ℝ)+1)*(L:ℝ)) := by
    refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hEntry i j).trans ?_
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul]
    rw [← Finset.mul_sum]
    have hH : (∑ i,(↑H : Set J).indicator (fun _ ↦ b) i)≤(2*(r:ℝ)+1)*b := by
      rw [Finset.sum_indicator_subset _ (Finset.subset_univ H),Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_cyclicBlockBall_le 0 r) (sq_nonneg _)
    have hD (i : J) : (∑ j,(↑(D i) : Set J).indicator (fun _ ↦ b) j)≤(2*(r:ℝ)+1)*b := by
      rw [Finset.sum_indicator_subset _ (Finset.subset_univ (D i)),Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_cyclicBlockBall_le i r) (sq_nonneg _)
    have hD' : (∑ i,∑ j,(↑(D i) : Set J).indicator (fun _ ↦ b) j)≤(L:ℝ)*((2*(r:ℝ)+1)*b) := by
      simpa only [Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
        (Finset.sum_le_sum (s:=(Finset.univ : Finset J)) fun i _ ↦ hD i)
    have hBound := add_le_add (mul_le_mul_of_nonneg_left hH hL.le) hD'
    calc
      _ ≤ (L:ℝ)*((L:ℝ)*e) + ((L:ℝ)*((2*(r:ℝ)+1)*b) + (L:ℝ)*((2*(r:ℝ)+1)*b)) :=
        add_le_add le_rfl hBound
      _ = _ := by ring
  apply (div_le_iff₀ (sq_pos_of_pos hL)).mpr
  refine hSum.trans_eq ?_
  change _=(e+b*(2*(2*(r:ℝ)+1)/(L:ℝ)))*(L:ℝ)^2
  field_simp

theorem crossover_causalLocalContraction_error_sq_le
    (A U : M) (r : ℕ) {C T B ε : ℝ} (hC : 0≤C) (hT : 0≤T) (hB : 0≤B) (hε : 0≤ε)
    (hA : ∀ i, (∑ k,‖A i k‖)≤C)
    (hTail : ∀ i, (∑ k with r<cyclicBlockDistance i k,‖A i k‖)≤T)
    (hU : ∀ i j,‖U i j‖≤B)
    (hChange : ∀ i j k,openBlockDistance i k≤r → ‖U k j-U i j‖≤ε) :
    let V := crossoverCausalMatrix U
    let S := crossoverRowSumDiagonal A
    (∑ i,∑ j,‖(A*V-S*V) i j‖^2)/(L:ℝ)^2 ≤
      (C*ε+2*B*T)^2+(2*B*C)^2*(2*(2*(r:ℝ)+1)/(L:ℝ)) :=
  crossover_orderedLocalContraction_error_sq_le false A U r hC hT hB hε hA hTail hU hChange

end NHBandPoisson
