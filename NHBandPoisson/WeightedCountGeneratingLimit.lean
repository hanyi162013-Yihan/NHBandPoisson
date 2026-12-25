module

public import NHBandPoisson.PoissonIIDSample

/-! A probability generating function with a bounded nonnegative sample
weight determines the limiting weighted expectation at each count. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped Topology

namespace NHBandPoisson

variable {Ω : Type*} [MeasurableSpace Ω]

def weightedCountAtom (μ : Measure Ω) (C : Ω→ℕ) (F : Ω→ℝ) (m : ℕ) : ℝ :=
  ∫ x in {x | C x=m},F x ∂μ

def weightedCountGenerating (μ : Measure Ω) (C : Ω→ℕ) (F : Ω→ℝ) (q : ℝ) : ℝ :=
  ∫ x,q^(C x)*F x ∂μ

theorem abs_weightedCountGenerating_sub_truncation_le
    (μ : Measure Ω) [IsProbabilityMeasure μ] {C : Ω→ℕ} {F : Ω→ℝ}
    (hC : Measurable C) (hF : Measurable F) (hF₁ : ∀ x,F x∈Icc (0:ℝ) 1)
    {q : ℝ} (hq₀ : 0≤q) (hq₁ : q≤1) (m : ℕ) :
    |weightedCountGenerating μ C F q-∑ j∈Finset.range (m+1),q^j*weightedCountAtom μ C F j|≤q^(m+1) := by
  classical
  let S (j : ℕ) := {x | C x=j}
  let A (j : ℕ) (x : Ω) := q^j*(S j).indicator F x
  let G (x : Ω) := q^(C x)*F x
  have hS j : MeasurableSet (S j) := measurableSet_eq_fun hC measurable_const
  have hFI : Integrable F μ := Integrable.of_bound hF.aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hF₁ x).1]; exact (hF₁ x).2)
  have hA j : Integrable (A j) μ := ((hFI.indicator (hS j)).const_mul _)
  have hAm j : (∫ x,A j x ∂μ)=q^j*weightedCountAtom μ C F j := by
    unfold A weightedCountAtom
    rw [integral_const_mul,integral_indicator (hS j)]
  have hGM : Measurable G :=
    ((Measurable.of_discrete : Measurable (fun j : ℕ ↦ q^j)).comp hC).mul hF
  have hG : Integrable G μ := Integrable.of_bound hGM.aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ by
      change ‖q^(C x)*F x‖≤1
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hq₀ _) (hF₁ x).1)]
      exact (mul_le_of_le_one_right (pow_nonneg hq₀ _) (hF₁ x).2).trans (pow_le_one₀ hq₀ hq₁))
  change |(∫ x,G x ∂μ)-∑ j∈Finset.range (m+1),q^j*weightedCountAtom μ C F j|≤_
  simp_rw [← hAm]
  rw [← integral_finsetSum _ (fun j _ ↦ hA j),
    ← integral_sub hG (integrable_finsetSum _ fun j _ ↦ hA j),← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (μ:=μ) (C:=q^(m+1)) (ae_of_all _ fun x ↦ ?_)).trans_eq ?_
  · change ‖G x-(∑ j∈Finset.range (m+1),A j x)‖≤q^(m+1)
    by_cases hx : C x∈Finset.range (m+1)
    · rw [Finset.sum_eq_single_of_mem (C x) hx]
      · have hEq : A (C x) x=G x := by
          change q^(C x)*(S (C x)).indicator F x=q^(C x)*F x
          rw [indicator_of_mem (show x∈S (C x) from rfl)]
        rw [hEq,sub_self,norm_zero]
        exact pow_nonneg hq₀ _
      · intro j _ hj
        simp only [A,indicator_of_notMem (show x∉S j from Ne.symm hj),mul_zero]
    · have hZero : (∑ j∈Finset.range (m+1),A j x)=0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have hne : x∉S j := fun h ↦ hx ((show C x=j from h) ▸ hj)
        simp only [A,indicator_of_notMem hne,mul_zero]
      rw [hZero,sub_zero]
      change ‖q^(C x)*F x‖≤q^(m+1)
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hq₀ _) (hF₁ x).1)]
      exact (mul_le_of_le_one_right (pow_nonneg hq₀ _) (hF₁ x).2).trans
        (pow_le_pow_of_le_one hq₀ hq₁ (le_of_not_gt (fun h ↦ hx (Finset.mem_range.mpr h))))
  · simp [measureReal_def]

set_option maxHeartbeats 1400000 in
theorem tendsto_weightedCountAtom_of_generating
    {Ωₙ : ℕ→Type*} [∀ n,MeasurableSpace (Ωₙ n)]
    (μₙ : ∀ n,Measure (Ωₙ n)) [∀ n,IsProbabilityMeasure (μₙ n)]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Cₙ : ∀ n,Ωₙ n→ℕ} {Fₙ : ∀ n,Ωₙ n→ℝ}
    (hCₙ : ∀ n,Measurable (Cₙ n)) (hFₙ : ∀ n,Measurable (Fₙ n))
    (hBₙ : ∀ n x,Fₙ n x∈Icc (0:ℝ) 1)
    {C : Ω→ℕ} {F : Ω→ℝ} (hC : Measurable C) (hF : Measurable F)
    (hB : ∀ x,F x∈Icc (0:ℝ) 1)
    (hG : ∀ q∈Ioo (0:ℝ) 1,Tendsto (fun n ↦ weightedCountGenerating (μₙ n) (Cₙ n) (Fₙ n) q)
      atTop (𝓝 (weightedCountGenerating μ C F q))) (m : ℕ) :
    Tendsto (fun n ↦ weightedCountAtom (μₙ n) (Cₙ n) (Fₙ n) m) atTop (𝓝 (weightedCountAtom μ C F m)) := by
  let A n j := weightedCountAtom (μₙ n) (Cₙ n) (Fₙ n) j
  let B j := weightedCountAtom μ C F j
  induction m using Nat.strong_induction_on with
  | h m ih =>
    apply Metric.tendsto_nhds.mpr
    intro η hη
    let q := min (η/8) (1/2)
    have hq₀ : 0<q := lt_min (by positivity) (by norm_num)
    have hq₁ : q<1 := (min_le_right _ _).trans_lt (by norm_num)
    have hqη : q≤η/8 := min_le_left _ _
    let U n := weightedCountGenerating (μₙ n) (Cₙ n) (Fₙ n) q-∑ j∈Finset.range m,q^j*A n j
    let V := weightedCountGenerating μ C F q-∑ j∈Finset.range m,q^j*B j
    have hS : Tendsto (fun n ↦ ∑ j∈Finset.range m,q^j*A n j) atTop (𝓝 (∑ j∈Finset.range m,q^j*B j)) :=
      tendsto_finsetSum _ (fun j hj ↦ (ih j (Finset.mem_range.mp hj)).const_mul (q^j))
    have hU : Tendsto U atTop (𝓝 V) := (hG q ⟨hq₀,hq₁⟩).sub hS
    have hqm : 0<q^m := pow_pos hq₀ _
    filter_upwards [Metric.tendsto_nhds.mp hU (q^m*(η/2)) (by positivity)] with n hn
    have hUn := abs_weightedCountGenerating_sub_truncation_le (μₙ n) (hCₙ n) (hFₙ n) (hBₙ n) hq₀.le hq₁.le m
    have hV := abs_weightedCountGenerating_sub_truncation_le μ hC hF hB hq₀.le hq₁.le m
    rw [Finset.sum_range_succ,← sub_sub] at hUn hV
    have hu : |U n-q^m*A n m|≤q^(m+1) := hUn
    have hv : |V-q^m*B m|≤q^(m+1) := hV
    rw [Real.dist_eq] at hn
    have hTri : |q^m*A n m-q^m*B m|≤|U n-q^m*A n m|+(|U n-V|+|V-q^m*B m|) := by
      rw [abs_sub_comm (U n) (q^m*A n m)]
      exact (abs_sub_le _ (U n) _).trans (add_le_add le_rfl (abs_sub_le _ V _))
    have hBound : |q^m*A n m-q^m*B m|<q^m*η := by
      have ht := hTri.trans (add_le_add hu (add_le_add hn.le hv))
      have he : q^(m+1)≤q^m*(η/8) := by
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_left hqη hqm.le
      have hηm := mul_pos hqm hη
      linarith only [ht,he,hηm]
    rw [← mul_sub,abs_mul,abs_of_nonneg hqm.le] at hBound
    rw [Real.dist_eq]
    exact lt_of_mul_lt_mul_left hBound hqm.le

end NHBandPoisson
