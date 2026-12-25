module

public import NHBandPoisson.PlanarPoissonCompactWindowLaplace
public import Mathlib.MeasureTheory.Function.Floor

/-! Quantize the values of a continuous test into a finite family
of bounded Borel windows. -/

@[expose] public section

open MeasureTheory Metric Set
open scoped BigOperators

namespace NHBandPoisson

theorem measurable_planarWindowStep {I : Type*} [Fintype I] {B : I→Set ℂ}
    (hB : ∀ i,MeasurableSet (B i)) (t : I→ℝ) : Measurable (planarWindowStep B t) :=
  Finset.measurable_fun_sum _ fun i _ ↦ (measurable_const.indicator (hB i)).const_mul _

theorem planarWindowStep_nonneg {I : Type*} [Fintype I] (B : I→Set ℂ)
    {t : I→ℝ} (ht : ∀ i,0≤t i) (w : ℂ) : 0≤planarWindowStep B t w :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (ht i) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) w)

theorem planarWindowStep_eq_zero_of_notMem {I : Type*} [Fintype I]
    {B : I→Set ℂ} (t : I→ℝ) {w : ℂ} (h : ∀ i,w∉B i) : planarWindowStep B t w=0 := by
  apply Finset.sum_eq_zero
  intro i _
  rw [Set.indicator_of_notMem (h i),mul_zero]

set_option maxHeartbeats 800000 in
theorem exists_planarWindowStep_uniform_approximation_of_measurable {f : ℂ→ℝ}
    (hf : Measurable f) (hf₀ : ∀ w,0≤f w) {K : Set ℂ} (hK : MeasurableSet K)
    (hBound : BddAbove (f '' K)) {η : ℝ} (hη : 0<η) (hOut : ∀ w∉K,f w=0) :
    ∃ (k : ℕ) (B : Fin k→Set ℂ) (t : Fin k→ℝ),
      (∀ i,MeasurableSet (B i)) ∧ (∀ i,B i⊆K) ∧ (∀ i,0≤t i) ∧
      ∀ w,|f w-planarWindowStep B t w|≤η*K.indicator (1:ℂ→ℝ) w := by
  classical
  let b (w : ℂ) := ⌊f w/η⌋₊
  obtain ⟨M,hM⟩ := hBound
  obtain ⟨k,hk⟩ := exists_nat_gt (M/η)
  let B (i : Fin k) := K∩b ⁻¹' {i.val}
  let t (i : Fin k) := (i.val:ℝ)*η
  have hB (i : Fin k) : MeasurableSet (B i) := hK.inter
    (((hf.div_const η).nat_floor) (measurableSet_singleton _))
  refine ⟨k,B,t,hB,fun _ ↦ inter_subset_left,fun _ ↦ by unfold t; positivity,?_⟩
  intro w
  by_cases hw : w∈K
  · have hW : f w≤M := hM (mem_image_of_mem _ hw)
    have hb : b w<k := by
      have h := (Nat.floor_le (div_nonneg (hf₀ w) hη.le)).trans_lt
        ((div_le_div_of_nonneg_right hW hη.le).trans_lt hk)
      exact_mod_cast h
    let j : Fin k := ⟨b w,hb⟩
    have hMem : w∈B j := ⟨hw,mem_singleton _⟩
    have hPoint : planarWindowStep B t w=t j := by
      unfold planarWindowStep
      rw [Finset.sum_eq_single j]
      · rw [Set.indicator_of_mem hMem,Pi.one_apply,mul_one]
      · intro i _ hij
        have hn : w∉B i := fun h ↦ hij (Fin.ext (mem_singleton_iff.mp h.2).symm)
        rw [Set.indicator_of_notMem hn,mul_zero]
      · simp
    rw [hPoint,Set.indicator_of_mem hw,Pi.one_apply,mul_one]
    have hl : t j≤f w := (le_div_iff₀ hη).mp (Nat.floor_le (div_nonneg (hf₀ w) hη.le))
    have hu : f w<t j+η := by
      have h := (div_lt_iff₀ hη).mp (Nat.lt_floor_add_one (f w/η))
      unfold t j
      linarith [h]
    rw [abs_of_nonneg (sub_nonneg.mpr hl)]
    linarith
  · have he : planarWindowStep B t w=0 := planarWindowStep_eq_zero_of_notMem t
      (fun i hi ↦ hw hi.1)
    rw [hOut w hw,he,Set.indicator_of_notMem hw,sub_zero,abs_zero,mul_zero]

theorem exists_planarWindowStep_uniform_approximation {f : ℂ→ℝ}
    (hf : Continuous f) (hf₀ : ∀ w,0≤f w)
    {R η : ℝ} (hη : 0<η) (hOut : ∀ w∉closedBall (0:ℂ) R,f w=0) :
    ∃ (k : ℕ) (B : Fin k→Set ℂ) (t : Fin k→ℝ),
      (∀ i,MeasurableSet (B i)) ∧ (∀ i,B i⊆closedBall (0:ℂ) R) ∧ (∀ i,0≤t i) ∧
      ∀ w,|f w-planarWindowStep B t w|≤η*(closedBall (0:ℂ) R).indicator (1:ℂ→ℝ) w :=
  exists_planarWindowStep_uniform_approximation_of_measurable hf.measurable hf₀ measurableSet_closedBall
    ((isCompact_closedBall (0:ℂ) R).bddAbove_image hf.continuousOn) hη hOut

end NHBandPoisson
