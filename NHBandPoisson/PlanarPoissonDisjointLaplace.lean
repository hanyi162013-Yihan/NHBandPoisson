module

public import NHBandPoisson.PlanarPoissonCompactWindowLaplace

/-! Windows that are disjoint up to planar null sets have a factorized
joint Poisson Laplace transform. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal BigOperators

namespace NHBandPoisson

variable {I : Type*} [Fintype I]

private theorem planarWindowStep_eq_at_only_window
    {B : I→Set ℂ} (t : I→ℝ) {w : ℂ} {i : I}
    (hi : w∈B i) (hOff : ∀ j≠i,w∉B j) : planarWindowStep B t w=t i := by
  classical
  unfold planarWindowStep
  rw [Finset.sum_eq_single i]
  · rw [Set.indicator_of_mem hi,Pi.one_apply,mul_one]
  · intro j _ hj
    rw [Set.indicator_of_notMem (hOff j hj),mul_zero]
  · simp

private theorem planarWindowStep_eq_zero_outside
    {B : I→Set ℂ} (t : I→ℝ) {w : ℂ} (hw : ∀ i,w∉B i) :
    planarWindowStep B t w=0 := by
  unfold planarWindowStep
  exact Finset.sum_eq_zero (fun i _ ↦ by rw [Set.indicator_of_notMem (hw i),mul_zero])

theorem unitPlanarPoissonLaplace_windowStep_disjoint {B : I→Set ℂ}
    (hB : ∀ i,MeasurableSet (B i)) (hFin : ∀ i,volume (B i)≠∞)
    (hDis : ∀ i j,i≠j → volume (B i∩B j)=0) (t : I→ℝ) :
    unitPlanarPoissonLaplace (planarWindowStep B t)=
      ∏ i,Real.exp ((volume (B i)).toReal*(Real.exp (-t i)-1)) := by
  classical
  let a (i : I) := 1-Real.exp (-t i)
  have hNull : ∀ᵐ w : ℂ ∂volume,∀ i j,i≠j → w∉B i∩B j := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    by_cases he : i=j
    · exact ae_of_all _ (fun _ hn ↦ (hn he).elim)
    · have h : ∀ᵐ w : ℂ ∂volume,w∉B i∩B j := by
        rw [ae_iff]
        simpa only [not_not,Set.ofPred_mem_eq] using hDis i j he
      exact h.mono (fun _ hw _ ↦ hw)
  have hEq : ∀ᵐ w : ℂ ∂volume,1-Real.exp (-planarWindowStep B t w)=planarWindowStep B a w := by
    filter_upwards [hNull] with w hw
    by_cases h : ∃ i,w∈B i
    · obtain ⟨i,hi⟩ := h
      have hOff (j : I) (hj : j≠i) : w∉B j := fun hJ ↦ hw i j hj.symm ⟨hi,hJ⟩
      rw [planarWindowStep_eq_at_only_window t hi hOff,planarWindowStep_eq_at_only_window a hi hOff]
    · have hOut : ∀ i,w∉B i := fun i hi ↦ h ⟨i,hi⟩
      rw [planarWindowStep_eq_zero_outside t hOut,planarWindowStep_eq_zero_outside a hOut,
        neg_zero,Real.exp_zero,sub_self]
  unfold unitPlanarPoissonLaplace
  rw [integral_congr_ae hEq,integral_planarWindowStep_of_finiteMeasure (volume : Measure ℂ) hB hFin a,
    ← Real.exp_sum,← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change -(a i*(volume (B i)).toReal)=(volume (B i)).toReal*(Real.exp (-t i)-1)
  unfold a
  ring

theorem integral_unitPlanarPoissonLaw_windowLaplace_disjoint {B : I→Set ℂ}
    (hB : ∀ i,IsCompact (B i)) (hDis : ∀ i j,i≠j → volume (B i∩B j)=0)
    (t : I→ℝ) (ht : ∀ i,0≤t i) :
    (∫ p : PlanarVagueMeasure,Real.exp (-(∑ i,t i*p.measure.real (B i))) ∂unitPlanarPoissonLaw)=
      ∏ i,Real.exp ((volume (B i)).toReal*(Real.exp (-t i)-1)) := by
  rw [integral_unitPlanarPoissonLaw_windowLaplace hB t ht]
  exact unitPlanarPoissonLaplace_windowStep_disjoint (fun i ↦ (hB i).measurableSet)
    (fun i ↦ (hB i).measure_lt_top.ne) hDis t

end NHBandPoisson
