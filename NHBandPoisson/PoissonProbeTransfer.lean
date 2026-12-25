module

public import NHBandPoisson.PoissonProbeDiskCost

/-! Combining Steps 1–5 of Section 7.2. Pole exclusion and the
denominator estimate are uniform in W. The two remaining tests are
the derivative supremum on the inner disk and the derivative tail at
the marked eigenvalue. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal Classical

namespace NHBandPoisson

variable {W n : ℕ}

/-- The exceptional raw weight is dominated by three measurable costs. -/
theorem poissonMissingProbe_weight_le (hW : 0 < W) {α A : ℝ} (hα : 0 < α) (hA : 0 < A)
    (p : OpenSpectralSample W n)
    (hm : ∀ i, (principalMinor (shiftedBandMatrix p.1 (orderedEigenvalues p.1 p.2)) i).det ≠ 0)
    (H : Site W n → ℂ × BandMatrix W n → ℝ≥0∞)
    (hH : ∀ i, poissonProbeRowLaw i (poissonProbeSupEvent i (poissonProbeRadius W n α) A
      (orderedEigenvalues p.1 p.2,p.1)) ≤ H i (orderedEigenvalues p.1 p.2,p.1)) :
    ENNReal.ofReal (poissonMissingProbeWeight p α A) ≤
      poissonSampleRowCost (fun i ↦ poissonPoleCount i (2 * poissonProbeRadius W n α)) p +
      poissonSampleRowCost (fun i ↦ poissonActionMean i A) p + poissonSampleRowCost H p := by
  unfold poissonMissingProbeWeight poissonSampleRowCost
  rw [ENNReal.ofReal_sum_of_nonneg (f := fun i ↦ if PoissonRowProbe p i α A then 0 else poissonSampleMark p i)
    (fun i _ ↦ ite_nonneg le_rfl (poissonOpenMark_nonneg _ _ i)),
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  split_ifs with h
  · simp
  rw [← mul_add,← mul_add]
  exact le_mul_of_one_le_right zero_le ((poissonMissingProbe_le hW hα hA p i (hm i) h).trans
    (add_le_add le_rfl (hH i)))

private theorem poissonProbe_parameters {δ C η : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (hη : 0 < η) :
    ∃ α > 0, 2 * α ≤ δ / 8 ∧ C * (2 * α) ^ 2 ≤ η / 3 ∧
      ∃ A₀ > 0, ∀ A ≥ A₀, 2 / (Real.pi * A ^ 2) ≤ η / 3 := by
  let α := min (δ / 16) (Real.sqrt (η / (12 * (C + 1))))
  have hα : 0 < α := by unfold α; positivity
  have h₁ : α ≤ δ / 16 := min_le_left _ _
  have h₂ := pow_le_pow_left₀ hα.le (show α ≤ Real.sqrt (η / (12 * (C + 1))) from min_le_right _ _) 2
  rw [Real.sq_sqrt (by positivity), le_div_iff₀ (by positivity)] at h₂
  refine ⟨α,hα,by linarith,by nlinarith [sq_nonneg α],
    Real.sqrt (6 / (Real.pi * η)), by positivity, ?_⟩
  intro A hA
  have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) hA 2
  rw [Real.sq_sqrt (by positivity),div_le_iff₀ (by positivity)] at hs
  have hp : 0 < A := lt_of_lt_of_le (by positivity) hA
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem poissonProbeTail_of_sup (h : PoissonProbeSupTail) : PoissonProbeTail := by
  intro δ hδ hδ' η hη
  obtain ⟨C,hC,_,_,_,_,M,_,hden,_⟩ := exists_poissonDensityAndMultipleHitEstimates hδ hδ'
  obtain ⟨α,hα,hsmall,hpole,A₀,hA₀,haction⟩ := poissonProbe_parameters hδ hC hη
  obtain ⟨A,hA',N,hder⟩ := h δ hδ hδ' (η / 3) (by positivity) α hα A₀ hA₀
  have hA := hA₀.trans_le hA'
  refine ⟨α,hα,A,hA,max M N,?_⟩
  intro W n hw hW hn hn' z r hr hz
  obtain ⟨H,hH,hSup,hCost⟩ := hder W n (by omega) hW hn hn'
  let ρ := poissonProbeRadius W n α
  let P (i : Site W n) := poissonPoleCount i (2 * ρ)
  let D (i : Site W n) := poissonActionMean i A
  have hP (i : Site W n) : Measurable (P i) := measurable_poissonPoleCount _ _
  have hD (i : Site W n) : Measurable (D i) := measurable_poissonActionMean _ _
  have hm := measurable_poissonSampleRowCost hH
  have hp := measurable_poissonSampleRowCost hP
  have hd := measurable_poissonSampleRowCost hD
  refine ⟨fun p ↦ poissonSampleRowCost P p + poissonSampleRowCost D p + poissonSampleRowCost H p,
    (hp.add hd).add hm, ?_, ?_⟩
  · filter_upwards [ae_restrict_of_ae (ae_pathColumn_regular (n := n) hW),
      ae_restrict_mem (measurableSet_poissonSampleDisk z r)] with p hreg hmem
    exact poissonMissingProbe_weight_le hW hα hA p hreg.2 H (fun i ↦ hSup i _ (hz hmem))
  · have hpole' (w : ℂ) (hw' : w ∈ bulk δ) (i : Site W n) :
        boxRowMarkedDensity (fun p ↦ OpenAdjacent p.1.1 p.2.1) i (P i) w ≤ ENNReal.ofReal (η / 3) := by
      have he : 2 * ρ = poissonProbeRadius W n (2 * α) := by
        unfold ρ poissonProbeRadius
        ring
      unfold P
      rw [he]
      exact (poissonPoleCount_bulk_le hδ hδ' hC hden hW (hW.trans hn) (by omega)
        i w hw' (by positivity) hsmall).trans (ENNReal.ofReal_le_ofReal hpole)
    have hact (w : ℂ) (i : Site W n) :
        boxRowMarkedDensity (fun p ↦ OpenAdjacent p.1.1 p.2.1) i (D i) w ≤ ENNReal.ofReal (η / 3) :=
      (poissonActionMean_marked_le hW i hA w).trans (ENNReal.ofReal_le_ofReal (haction A hA'))
    have h₁ := lintegral_poissonSampleRowCost_le hW hz hP (E := η/3)
      (fun w hw' ↦ poissonProbe_rowSum_le (hpole' w hw'))
    have h₂ := lintegral_poissonSampleRowCost_le hW hz hD (E := η/3)
      (fun w _ ↦ poissonProbe_rowSum_le (hact w))
    have h₃ := lintegral_poissonSampleRowCost_le hW hz hH hCost
    rw [lintegral_add_right _ hm,lintegral_add_right _ hd]
    refine (add_le_add (add_le_add h₁ h₂) h₃).trans_eq ?_
    rw [← add_mul,← add_mul,← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 2
    ring

theorem openNearMultipleHit_of_derivative_bounds (h : PoissonProbeSupTail)
    (ht : PoissonOpenDerivativeTail) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    OpenNearMultipleHit δ :=
  openNearMultipleHit_of_row_tests (poissonProbeTail_of_sup h) ht hδ hδ'

end NHBandPoisson
