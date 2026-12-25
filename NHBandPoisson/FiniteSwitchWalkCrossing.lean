module

public import NHBandPoisson.FiniteSwitchWalkReflection

/-! Reflection bounds the first-crossing probability in terms of the
endpoint tail and the largest individual increment. -/

@[expose] public noncomputable section

open Function MeasureTheory Set
open scoped BigOperators

namespace NHBandPoisson

set_option maxHeartbeats 7000000 in
theorem switchWalk_endpoint_crossing_estimates {n : ℕ} (ν : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (hSym : ∀ i, (ν i).map (fun x : ℝ ↦ -x) = ν i)
    {a b δ : ℝ} (ha : 0 ≤ a) (hb : b ≤ a) (hδ : 0 ≤ δ) :
    let μ := Measure.pi ν
    let E : Set (Fin n → ℝ) := {x | (∃ j : Fin (n+1), a < switchIncrementPrefixSum x j) ∧
      switchIncrementPrefixSum x (Fin.last n) ≤ b}
    let T (b : ℝ) : Set (Fin n → ℝ) := {x | b < switchIncrementPrefixSum x (Fin.last n)}
    let U : Set (Fin n → ℝ) := {x | ∃ i : Fin n, δ < |x i|}
    μ.real E ≤ μ.real (T (2*a-b)) ∧ μ.real (T (2*a-b+2*δ)) ≤ μ.real E+μ.real U := by
  intro μ E T U
  let J := Fin.last n
  let S (j : Fin (n+1)) (x : Fin n → ℝ) := switchIncrementPrefixSum x j
  let A (j : Fin (n+1)) := switchWalkFirstAbove a j ∩ {x | S J x ≤ b}
  let B (j : Fin (n+1)) := switchWalkFirstAbove a j ∩ {x | 2*S j x-b ≤ S J x}
  have hS j : Measurable (S j) :=
    (measurable_pi_apply j).comp (continuous_switchIncrementPrefixSum n).measurable
  have hA j : MeasurableSet (A j) := (measurableSet_switchWalkFirstAbove a j).inter
    (measurableSet_le (hS J) measurable_const)
  have hB j : MeasurableSet (B j) := (measurableSet_switchWalkFirstAbove a j).inter
    (measurableSet_le (((hS j).const_mul (2:ℝ)).sub_const b) (hS J))
  have hDisA : Pairwise (Disjoint on A) :=
    fun j k hjk ↦ (pairwiseDisjoint_switchWalkFirstAbove (n:=n) a hjk).mono inter_subset_left inter_subset_left
  have hDisB : Pairwise (Disjoint on B) :=
    fun j k hjk ↦ (pairwiseDisjoint_switchWalkFirstAbove (n:=n) a hjk).mono inter_subset_left inter_subset_left
  have hU : (⋃ j, A j) = E := by
    change (⋃ j, switchWalkFirstAbove a j ∩ {x | S J x ≤ b}) = _
    rw [← iUnion_inter,iUnion_switchWalkFirstAbove]
    rfl
  have hRefl : μ.real (⋃ j, A j) = μ.real (⋃ j, B j) := by
    rw [measureReal_iUnion_fintype hDisA hA,measureReal_iUnion_fintype hDisB hB]
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg ENNReal.toReal (measure_switchWalkFirstAbove_endpoint_le_eq_reflected ν hSym a b j)
  have hEq : μ.real E = μ.real (⋃ j, B j) := by rw [← hU,hRefl]
  have hUpper : (⋃ j, B j) ⊆ T (2*a-b) := by
    intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    have h₁ : a < S j x := hj.1.1
    have h₂ : 2*S j x-b ≤ S J x := hj.2
    change 2*a-b < S J x
    linarith
  have hLower : T (2*a-b+2*δ) ⊆ (⋃ j, B j) ∪ U := by
    intro x hx
    by_cases h : x ∈ U
    · exact Or.inr h
    · have hSmall (i : Fin n) : |x i| ≤ δ := le_of_not_gt fun hi ↦ h ⟨i,hi⟩
      have hEnd : 2*a-b+2*δ < S J x := hx
      have hE : x ∈ {x | ∃ j : Fin (n+1), a < S j x} := ⟨J,by linarith⟩
      have hj₀ : x ∈ ⋃ j : Fin (n+1), switchWalkFirstAbove a j := by
        rwa [iUnion_switchWalkFirstAbove]
      obtain ⟨j,hj⟩ := mem_iUnion.mp hj₀
      have hCross (j : Fin (n+1)) (hj : x ∈ switchWalkFirstAbove a j) : S j x ≤ a+δ := by
        induction j using Fin.cases with
        | zero =>
          change switchIncrementPrefixSum x (0:Fin (n+1)) ≤ a+δ
          rw [switchIncrementPrefixSum_eq_sum_ite]
          simp only [Fin.val_zero,Nat.not_lt_zero,ite_false,Finset.sum_const_zero]
          exact add_nonneg ha hδ
        | succ i =>
          have hi : i.castSucc < i.succ := by change i.val < i.val+1; omega
          have hb : S i.castSucc x ≤ a := hj.2 i.castSucc hi
          have hstep : x i ≤ δ := (le_abs_self _).trans (hSmall i)
          change switchIncrementPrefixSum x i.succ ≤ _
          rw [switchIncrementPrefixSum_succ]
          exact add_le_add hb hstep
      refine Or.inl (mem_iUnion.mpr ⟨j,hj,?_⟩)
      change 2*S j x-b ≤ S J x
      linarith [hCross j hj]
  have hU' := measureReal_mono (μ:=μ) hUpper
  have hL' := (measureReal_mono (μ:=μ) hLower).trans (measureReal_union_le _ _)
  exact ⟨by linarith,by linarith⟩

theorem switchWalk_crossing_estimates {n : ℕ} (ν : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (hSym : ∀ i, (ν i).map (fun x : ℝ ↦ -x) = ν i)
    {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 ≤ δ) :
    let μ := Measure.pi ν
    let E : Set (Fin n → ℝ) := {x | ∃ j : Fin (n+1), a < switchIncrementPrefixSum x j}
    let T (b : ℝ) : Set (Fin n → ℝ) := {x | b < switchIncrementPrefixSum x (Fin.last n)}
    let U : Set (Fin n → ℝ) := {x | ∃ i : Fin n, δ < |x i|}
    μ.real E ≤ 2*μ.real (T a) ∧ μ.real (T a)+μ.real (T (a+2*δ)) ≤ μ.real E+μ.real U := by
  intro μ E T U
  let B := E ∩ {x | switchIncrementPrefixSum x (Fin.last n) ≤ a}
  have hT : T a ⊆ E := fun _ hx ↦ ⟨Fin.last n,hx⟩
  have hB : MeasurableSet B := by
    have hE : MeasurableSet E := by
      change MeasurableSet {x : Fin n → ℝ | ∃ j : Fin (n+1), a < switchIncrementPrefixSum x j}
      rw [← iUnion_switchWalkFirstAbove]
      exact MeasurableSet.iUnion (measurableSet_switchWalkFirstAbove a)
    exact hE.inter (measurableSet_le
      ((measurable_pi_apply _).comp (continuous_switchIncrementPrefixSum n).measurable) measurable_const)
  have hU : T a ∪ B = E := by
    apply Subset.antisymm (union_subset hT inter_subset_left)
    intro x hx
    rcases le_or_gt (switchIncrementPrefixSum x (Fin.last n)) a with h | h
    · exact Or.inr ⟨hx,h⟩
    · exact Or.inl h
  have hd : Disjoint (T a) B :=
    disjoint_left.mpr fun x hx hy ↦ (show a < switchIncrementPrefixSum x (Fin.last n) from hx).not_ge hy.2
  have hEq : μ.real E = μ.real (T a)+μ.real B := by rw [← hU,measureReal_union hd hB]
  have h := switchWalk_endpoint_crossing_estimates ν hSym ha (b:=a) le_rfl hδ
  rw [show 2*a-a = a by ring] at h
  change μ.real B ≤ μ.real (T a) ∧ μ.real (T (a+2*δ)) ≤ μ.real B+μ.real U at h
  exact ⟨by linarith [h.1],by linarith [h.2]⟩

end NHBandPoisson
