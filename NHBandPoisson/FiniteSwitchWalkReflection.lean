module

public import NHBandPoisson.PoissonCumulativeSwitchGaussianLimit
public import Mathlib.MeasureTheory.Constructions.Pi

/-! A finite walk with independent symmetric increments can be
reflected after its first crossing of a level. -/

@[expose] public noncomputable section

open Function MeasureTheory Set
open scoped BigOperators

namespace NHBandPoisson

theorem switchIncrementPrefixSum_eq_sum_ite {n : ℕ} (x : Fin n → ℝ) (j : Fin (n+1)) :
    switchIncrementPrefixSum x j = ∑ i : Fin n, if i.val < j.val then x i else 0 := by
  classical
  unfold switchIncrementPrefixSum
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun i _ ↦ ⟨i.val,i.isLt.trans_le (Nat.le_of_lt_succ j.isLt)⟩) ?_ ?_ ?_ ?_
  · intro i _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,i.isLt⟩
  · intro i _ l _ h
    exact Fin.ext (congrArg (fun j : Fin n ↦ j.val) h)
  · intro i hi
    exact ⟨⟨i.val,(Finset.mem_filter.mp hi).2⟩,Finset.mem_univ _,Fin.ext rfl⟩
  · intro _ _
    rfl

theorem switchIncrementPrefixSum_succ {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    switchIncrementPrefixSum x i.succ = switchIncrementPrefixSum x i.castSucc+x i := by
  let f (j : Fin (i.val+1)) := x ⟨j.val,j.isLt.trans_le i.isLt⟩
  change (∑ j, f j) = _
  rw [Fin.sum_univ_castSucc f]
  rfl

def reflectSwitchWalkAfter {n : ℕ} (j : Fin (n+1)) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  if j.val ≤ i.val then -x i else x i

theorem measurable_reflectSwitchWalkAfter {n : ℕ} (j : Fin (n+1)) :
    Measurable (reflectSwitchWalkAfter j) := by
  apply Measurable.of_eval
  intro i
  by_cases h : j.val ≤ i.val
  · simp only [reflectSwitchWalkAfter,ite_eq_left h]
    change Measurable (-(fun f : Fin n → ℝ ↦ f i))
    exact (measurable_pi_apply i).neg
  · simp only [reflectSwitchWalkAfter,ite_eq_right h]
    exact measurable_pi_apply i

theorem switchIncrementPrefixSum_reflect_before {n : ℕ} (x : Fin n → ℝ) {j k : Fin (n+1)}
    (h : k ≤ j) :
    switchIncrementPrefixSum (reflectSwitchWalkAfter j x) k = switchIncrementPrefixSum x k := by
  unfold switchIncrementPrefixSum
  apply Finset.sum_congr rfl
  intro i _
  exact ite_eq_right (not_le.mpr (i.isLt.trans_le h))

theorem switchIncrementPrefixSum_reflect_after {n : ℕ} (x : Fin n → ℝ) {j k : Fin (n+1)}
    (h : j ≤ k) :
    switchIncrementPrefixSum (reflectSwitchWalkAfter j x) k =
      2*switchIncrementPrefixSum x j-switchIncrementPrefixSum x k := by
  apply (eq_sub_iff_add_eq).mpr
  simp only [switchIncrementPrefixSum_eq_sum_ite]
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h₁ : i.val < j.val
  · have hk := h₁.trans_le h
    simp only [hk,ite_true,h₁,reflectSwitchWalkAfter,ite_eq_right (not_le.mpr h₁),two_mul]
  · by_cases hk : i.val < k.val
    · simp only [hk,ite_true,h₁,ite_false,reflectSwitchWalkAfter,ite_eq_left (le_of_not_gt h₁),
        neg_add_cancel,mul_zero]
    · simp [hk,h₁]

theorem map_pi_reflectSwitchWalkAfter {n : ℕ} (ν : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (hSym : ∀ i, (ν i).map (fun x : ℝ ↦ -x) = ν i)
    (j : Fin (n+1)) :
    (Measure.pi ν).map (reflectSwitchWalkAfter j) = Measure.pi ν := by
  let f (i : Fin n) : ℝ → ℝ := if j.val ≤ i.val then fun x ↦ -x else id
  have hf (i : Fin n) : Measurable (f i) := by
    unfold f
    split
    · exact measurable_id.neg
    · exact measurable_id
  have hν (i : Fin n) : (ν i).map (f i) = ν i := by
    unfold f
    split
    · exact hSym i
    · exact Measure.map_id
  have he : reflectSwitchWalkAfter j = fun x i ↦ f i (x i) := by
    funext x i
    by_cases h : j.val ≤ i.val <;> simp [f,reflectSwitchWalkAfter,h]
  rw [he,Measure.pi_map_pi (fun i ↦ (hf i).aemeasurable)]
  simp only [hν]

def switchWalkFirstAbove {n : ℕ} (a : ℝ) (j : Fin (n+1)) : Set (Fin n → ℝ) :=
  {x | a < switchIncrementPrefixSum x j ∧ ∀ i < j, switchIncrementPrefixSum x i ≤ a}

theorem measurableSet_switchWalkFirstAbove {n : ℕ} (a : ℝ) (j : Fin (n+1)) :
    MeasurableSet (switchWalkFirstAbove a j) := by
  have hM (i : Fin (n+1)) : Measurable (fun x : Fin n → ℝ ↦ switchIncrementPrefixSum x i) :=
    (measurable_pi_apply i).comp (continuous_switchIncrementPrefixSum n).measurable
  have he : switchWalkFirstAbove a j =
      {x | a < switchIncrementPrefixSum x j} ∩ ⋂ i : Fin (n+1), {x | i < j → switchIncrementPrefixSum x i ≤ a} := by
    ext x
    simp [switchWalkFirstAbove]
  rw [he]
  refine (measurableSet_lt measurable_const (hM j)).inter (MeasurableSet.iInter fun i ↦ ?_)
  by_cases hi : i < j
  · simpa only [hi,true_implies] using measurableSet_le (hM i) measurable_const
  · simp only [hi,false_implies,Set.ofPred_true]
    exact MeasurableSet.univ

theorem pairwiseDisjoint_switchWalkFirstAbove {n : ℕ} (a : ℝ) :
    Pairwise (Disjoint on (switchWalkFirstAbove (n:=n) a)) := by
  intro i j hij
  apply disjoint_left.mpr
  intro x hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · exact hi.1.not_ge (hj.2 i h)
  · exact hj.1.not_ge (hi.2 j h)

theorem iUnion_switchWalkFirstAbove {n : ℕ} (a : ℝ) :
    (⋃ j : Fin (n+1), switchWalkFirstAbove a j) = {x | ∃ j, a < switchIncrementPrefixSum x j} := by
  classical
  ext x
  simp only [mem_iUnion,mem_ofPred_eq]
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨j,hj.1⟩
  · rintro ⟨i,hi⟩
    let S := Finset.univ.filter (fun j : Fin (n+1) ↦ a < switchIncrementPrefixSum x j)
    have hS : S.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    let j := S.min' hS
    have hj := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
    refine ⟨j,hj,fun l hl ↦ le_of_not_gt fun hlt ↦ ?_⟩
    exact hl.not_ge (Finset.min'_le S l (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hlt⟩))

theorem reflectSwitchWalkAfter_mem_firstAbove_iff {n : ℕ} (a : ℝ) (j : Fin (n+1)) (x : Fin n → ℝ) :
    reflectSwitchWalkAfter j x ∈ switchWalkFirstAbove a j ↔ x ∈ switchWalkFirstAbove a j := by
  change (a < switchIncrementPrefixSum (reflectSwitchWalkAfter j x) j ∧
    ∀ i < j, switchIncrementPrefixSum (reflectSwitchWalkAfter j x) i ≤ a) ↔
    (a < switchIncrementPrefixSum x j ∧ ∀ i < j, switchIncrementPrefixSum x i ≤ a)
  rw [switchIncrementPrefixSum_reflect_before x le_rfl]
  exact and_congr_right fun _ ↦ forall₂_congr fun _ hi ↦
    by rw [switchIncrementPrefixSum_reflect_before x hi.le]

theorem measure_switchWalkFirstAbove_endpoint_le_eq_reflected {n : ℕ}
    (ν : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (hSym : ∀ i, (ν i).map (fun x : ℝ ↦ -x) = ν i) (a b : ℝ) (j : Fin (n+1)) :
    (Measure.pi ν) (switchWalkFirstAbove a j ∩ {x | switchIncrementPrefixSum x (Fin.last n) ≤ b}) =
      (Measure.pi ν) (switchWalkFirstAbove a j ∩
        {x | 2*switchIncrementPrefixSum x j-b ≤ switchIncrementPrefixSum x (Fin.last n)}) := by
  let μ := Measure.pi ν
  let R := reflectSwitchWalkAfter j
  let A := switchWalkFirstAbove a j ∩ {x | switchIncrementPrefixSum x (Fin.last n) ≤ b}
  let B := switchWalkFirstAbove a j ∩ {x | 2*switchIncrementPrefixSum x j-b ≤ switchIncrementPrefixSum x (Fin.last n)}
  have hA : MeasurableSet A := (measurableSet_switchWalkFirstAbove a j).inter
    (measurableSet_le ((measurable_pi_apply _).comp (continuous_switchIncrementPrefixSum n).measurable) measurable_const)
  have he : R ⁻¹' A = B := by
    ext x
    change (R x ∈ switchWalkFirstAbove a j ∧ switchIncrementPrefixSum (R x) (Fin.last n) ≤ b) ↔
      (x ∈ switchWalkFirstAbove a j ∧ 2*switchIncrementPrefixSum x j-b ≤ switchIncrementPrefixSum x (Fin.last n))
    rw [reflectSwitchWalkAfter_mem_firstAbove_iff,
      switchIncrementPrefixSum_reflect_after x (Fin.le_last j)]
    exact and_congr_right fun _ ↦ by constructor <;> intro h <;> linarith
  change μ A = μ B
  calc
    μ A = μ.map R A := congrArg (fun σ : Measure (Fin n → ℝ) ↦ σ A) (map_pi_reflectSwitchWalkAfter ν hSym j).symm
    _ = μ (R ⁻¹' A) := Measure.map_apply (measurable_reflectSwitchWalkAfter j) hA
    _ = μ B := congrArg μ he

end NHBandPoisson
