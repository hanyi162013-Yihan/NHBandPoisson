module

public import NHBandPoisson.PoissonJointSwitchIncrementGaussianLimit

/-! The cumulative counts at finitely many ordered times converge
jointly to the partial sums of independent Gaussian increments. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology BigOperators

namespace NHBandPoisson

def switchIncrementPrefixSum {k : ℕ} (x : Fin k → ℝ) (j : Fin (k+1)) : ℝ :=
  ∑ i : Fin j.val, x ⟨i.val,i.isLt.trans_le (Nat.le_of_lt_succ j.isLt)⟩

theorem continuous_switchIncrementPrefixSum (k : ℕ) :
    Continuous (switchIncrementPrefixSum (k:=k)) := by
  apply continuous_pi
  intro j
  exact continuous_finsetSum _ (fun _ _ ↦ continuous_apply _)

theorem switchIncrementPrefixSum_adjacent {k : ℕ} (x : Fin (k+1) → ℝ) (j : Fin (k+1)) :
    switchIncrementPrefixSum (fun i ↦ x i.succ-x i.castSucc) j = x j-x 0 := by
  let f (n : ℕ) := if h : n < k+1 then x ⟨n,h⟩ else 0
  have he : switchIncrementPrefixSum (fun i ↦ x i.succ-x i.castSucc) j =
      ∑ i : Fin j.val, (f (i.val+1)-f i.val) := by
    unfold switchIncrementPrefixSum
    apply Finset.sum_congr rfl
    intro i _
    have hi : i.val+1 < k+1 := Nat.succ_lt_succ (i.isLt.trans_le (Nat.le_of_lt_succ j.isLt))
    rw [show f (i.val+1) = x ⟨i.val+1,hi⟩ from dite_eq_left hi,
      show f i.val = x ⟨i.val,lt_trans i.isLt j.isLt⟩ from dite_eq_left (i.isLt.trans j.isLt)]
    rfl
  rw [he,Fin.sum_univ_eq_sum_range (fun n ↦ f (n+1)-f n),Finset.sum_range_sub]
  rw [show f j.val = x j from dite_eq_left j.isLt,show f 0 = x 0 from dite_eq_left (Nat.zero_lt_succ k)]

namespace PlanarPoissonSample

def poissonCumulativeSwitchGaussianLimitLaw {k : ℕ} (t : Fin (k+1) → ℝ) :
    ProbabilityMeasure (Fin (k+1) → ℝ) :=
  (poissonJointSwitchIncrementGaussianLimitLaw (fun i : Fin k ↦ t i.castSucc) (fun i ↦ t i.succ)).map
    switchIncrementPrefixSum

theorem ae_poissonCenteredSwitchIncrement_eq_cumulative_sub {a b r : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hr : 0 ≤ r) :
    poissonCenteredSwitchIncrement a b r =ᵐ[law]
      poissonCenteredSwitchIncrement 0 b r-poissonCenteredSwitchIncrement 0 a r := by
  have hB := mul_le_mul_of_nonneg_right hab hr
  filter_upwards [ae_poissonSwitchCountRealBetween_eq_sub (mul_nonneg ha hr) hB] with p hp
  simp only [Pi.sub_apply] at hp ⊢
  rw [poissonCenteredSwitchIncrement_eq hab hr,poissonCenteredSwitchIncrement_eq (ha.trans hab) hr,
    poissonCenteredSwitchIncrement_eq ha hr,hp]
  simp only [zero_mul,sub_zero,poissonSwitchCountRealBetween,poissonLineSwitchCountReal]
  ring

theorem tendsto_poissonCenteredSwitchCumulativeFamilyLaw {k : ℕ} (t : Fin (k+1) → ℝ)
    (hT : Monotone t) (h₀ : t 0 = 0) :
    Tendsto (poissonCenteredSwitchIncrementFamilyLaw (fun _ ↦ 0) t) atTop
      (𝓝 (poissonCumulativeSwitchGaussianLimitLaw t)) := by
  let a (i : Fin k) := t i.castSucc
  let b (i : Fin k) := t i.succ
  have hNonneg (j : Fin (k+1)) : 0 ≤ t j := h₀ ▸ hT (Fin.zero_le _)
  have hA (i : Fin k) : 0 ≤ a i := hNonneg i.castSucc
  have hAB (i : Fin k) : a i ≤ b i := hT (by
    change i.val ≤ i.val+1
    omega)
  have hSep (i j : Fin k) (hij : i ≠ j) : b i ≤ a j ∨ b j ≤ a i := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact Or.inl (hT (show i.succ ≤ j.castSucc from Nat.succ_le_of_lt h))
    · exact Or.inr (hT (show j.succ ≤ i.castSucc from Nat.succ_le_of_lt h))
  have h := (ProbabilityMeasure.continuous_map (continuous_switchIncrementPrefixSum k)).continuousAt.tendsto.comp
    (tendsto_poissonCenteredSwitchIncrementFamilyLaw a b hA hAB hSep)
  apply h.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
  apply ProbabilityMeasure.toMeasure_injective
  let F (p : State) (i : Fin k) := poissonCenteredSwitchIncrement (a i) (b i) r p
  let G (p : State) (j : Fin (k+1)) := poissonCenteredSwitchIncrement 0 (t j) r p
  have hF : Measurable F := Measurable.of_eval fun i ↦ measurable_poissonCenteredSwitchIncrement _ _ _
  change (law.map F).map switchIncrementPrefixSum = law.map G
  rw [Measure.map_map (continuous_switchIncrementPrefixSum k).measurable hF]
  apply Measure.map_congr
  filter_upwards [ae_all_iff.mpr (fun i ↦ ae_poissonCenteredSwitchIncrement_eq_cumulative_sub (hA i) (hAB i) hr)]
    with p hp
  have he : F p = fun i ↦ G p i.succ-G p i.castSucc := by
    funext i
    exact hp i
  have hZero : G p 0 = 0 := by
    change poissonCenteredSwitchIncrement 0 (t 0) r p = 0
    rw [h₀,poissonCenteredSwitchIncrement_eq le_rfl hr]
    simp [poissonSwitchCountRealBetween,poissonLineSwitchCount]
  funext j
  change switchIncrementPrefixSum (F p) j = G p j
  rw [he,switchIncrementPrefixSum_adjacent,hZero,sub_zero]

end PlanarPoissonSample

end NHBandPoisson
