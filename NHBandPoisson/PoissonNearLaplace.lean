module

public import NHBandPoisson.PoissonNearFirstMoment

/-! The independent path product and the transfer back to the ring in
the expanded Theorem 1.3. All three remaining analytic inputs are explicit. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace NHBandPoisson

private theorem tendsto_of_nearPoisson_error {a b : ℕ → ℝ} {x : ℝ}
    (hb : Tendsto b atTop (𝓝 x))
    (hab : Tendsto (fun n ↦ |a n-b n|) atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 x) := by
  have h : Tendsto (fun n ↦ a n-b n) atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simpa only [Real.dist_eq,sub_zero] using hab
  simpa only [sub_add_cancel,zero_add] using h.add hb

set_option maxHeartbeats 2600000 in
theorem poissonNearCriticalLaplace_of_path_estimates
    (hLowerAll : ∀ δ : ℝ,0<δ → δ<1 → ∃ c>0,∀ W : ℕ,1≤W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z)
    (hRate : GrowingWidthBulkDensityRate bulkMeanDensityLimit)
    (hOne : PoissonNearOnePoint)
    (hMultiple : ∀ δ : ℝ,0<δ → δ<1 → OpenNearMultipleHit δ)
    (hCompare : PoissonNearDiskComparison) : PoissonNearCriticalLaplace := by
  classical
  intro δ hδ hδ' W L z hW hL hZ hGrow hb hNear f hf hCpt hf₀
  obtain ⟨c,hc,hLower⟩ := hLowerAll δ hδ hδ'
  let ν (n : ℕ) := bulkMeanDensityLimit (W n) (z n)
  let s (n : ℕ) := Real.sqrt (((W n*L n:ℕ):ℝ)*ν n)
  have hW₀ (n : ℕ) : 0<W n := Nat.succ_le_iff.mp (hW n)
  have hL₀ (n : ℕ) : 0<L n := (by decide : 0<4).trans_le (hL n)
  have hν (n : ℕ) : c≤ν n := hLower (W n) (hW₀ n) (z n) (hZ n)
  have hNr (n : ℕ) : (0:ℝ)<((W n*L n:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos (hW₀ n) (hL₀ n)
  have hS n : 0<s n := Real.sqrt_pos_of_pos (mul_pos (hNr n) (hc.trans_le (hν n)))
  have hN : Tendsto (fun n ↦ W n*L n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_right _ (hL₀ n)) hGrow
  have hS_top : Tendsto s atTop atTop := by
    have hNr' : Tendsto (fun n ↦ ((W n*L n:ℕ):ℝ)) atTop atTop := tendsto_natCast_atTop_iff.mpr hN
    refine tendsto_atTop_mono ?_ (Real.tendsto_sqrt_atTop.comp (hNr'.const_mul_atTop hc))
    intro n
    apply Real.sqrt_le_sqrt
    change c*((W n*L n:ℕ):ℝ)≤_
    rw [mul_comm c]
    exact mul_le_mul_of_nonneg_left (hν n) (hNr n).le
  have hSN (n : ℕ) : c*((W n*L n:ℕ):ℝ)≤s n^2 := by
    have hNr : 0≤((W n*L n:ℕ):ℝ) := Nat.cast_nonneg _
    dsimp [s]
    rw [Real.sq_sqrt (mul_nonneg hNr (hc.le.trans (hν n))),mul_comm c]
    exact mul_le_mul_of_nonneg_left (hν n) hNr
  obtain ⟨P,hSizes⟩ := exists_isPoissonNearPartition hW hb hNear
  have hDiff := hCompare δ hδ hδ' W L z hW hL hZ hGrow hb hNear P hSizes
  have hMass := poissonNear_diskMass_of_comparison hδ hδ' hc hW₀ hL₀ hZ hS hS_top hSN hGrow P hSizes hDiff
  let μ (n : ℕ) := matrixLaw (W n) (L n)
  let X (n : ℕ) (A : BandMatrix (W n) (L n)) := fun j ↦ (s n:ℂ)*(orderedEigenvalues A j-z n)
  let Y (n : ℕ) (A : BandMatrix (W n) (L n)) := (P n).unfoldedRingLeafEigenvalues (s n) (z n) A
  have hX (n : ℕ) : Measurable (X n) := measurable_unfoldedRingEigenvalues (s n) (z n)
  have hY (n : ℕ) : Measurable (Y n) := (P n).measurable_unfoldedRingLeafEigenvalues (s n) (z n)
  let g (w : ℂ) := 1-Real.exp (-f w)
  have hg : Continuous g := continuous_const.sub (Real.continuous_exp.comp hf.neg)
  have hg₀ (w : ℂ) : 0≤g w := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf₀ w)))
  have hg₁ (w : ℂ) : g w≤1 := sub_le_self _ (Real.exp_nonneg _)
  have hgCpt : HasCompactSupport g := by
    refine hCpt.of_isClosed_subset isClosed_closure (closure_mono ?_)
    intro w hw
    apply Function.mem_support.mpr
    intro hz
    exact (Function.mem_support.mp hw) (by simp [g,hz])
  let Λ := ∫ w : ℂ, g w
  have hΛ : 0≤Λ := integral_nonneg hg₀
  have hLinearX : Tendsto (fun n ↦ ∫ A, ∑ j, g (X n A j) ∂μ n) atTop (𝓝 Λ) :=
    poissonNear_linearStatistic hOne hRate hδ hδ' hc hLower W L z hZ hW hL hGrow hb hNear hS_top hg hgCpt hg₀ hg₁
  have hLinearDiff := tendsto_abs_configurationFunction_sub_zero μ X Y hX hY hMass hDiff
    hg hgCpt hg₀ id (fun _ _ _ _ ↦ le_rfl)
    (fun n ↦ integrable_configurationTest_sum (μ n) (hX n) hg.measurable hg₀ hg₁)
    (fun n ↦ integrable_configurationTest_sum (μ n) (hY n) hg.measurable hg₀ hg₁)
  have hLinearY : Tendsto (fun n ↦ ∫ A, ∑ j, g (Y n A j) ∂μ n) atTop (𝓝 Λ) :=
    tendsto_of_nearPoisson_error hLinearX (by simpa only [id,abs_sub_comm] using hLinearDiff)
  let μp (n : ℕ) (i : (P n).Leaf) := openMatrixLaw (W n) ((P n).leafLength i)
  let a (n : ℕ) (i : (P n).Leaf) (A : BandMatrix (W n) ((P n).leafLength i)) :=
    fun j ↦ f ((s n:ℂ)*(orderedEigenvalues A j-z n))
  have ha (n : ℕ) (i : (P n).Leaf) : Measurable (a n i) := by
    apply measurable_pi_iff.mpr
    intro j
    exact hf.measurable.comp (((measurable_orderedEigenvalues.eval (a := j)).sub_const (z n)).const_mul _)
  have ha₀ (n : ℕ) (i : (P n).Leaf) (A : BandMatrix (W n) ((P n).leafLength i))
      (j : Fin (Fintype.card (Site (W n) ((P n).leafLength i)))) : 0≤a n i A j := hf₀ _
  have hLinear : Tendsto (fun n ↦ ∑ i, expectedBoxLinearized (μp n) (a n) i) atTop (𝓝 Λ) := by
    convert hLinearY using 1
    ext n
    exact (P n).sum_expectedBoxLinearized_eq_integral_unfoldedRingLeafTest (s n) (z n) hf.measurable hf₀
  obtain ⟨R,hR,hSupport⟩ := hCpt.isBounded.subset_ball_lt 0 (0:ℂ)
  have hSupp (w : ℂ) (hw : f w≠0) : ‖w‖<R := by
    simpa only [mem_ball,dist_zero_right] using hSupport (subset_tsupport _ (Function.mem_support.mpr hw))
  obtain ⟨hMean,hMulti⟩ := poissonNear_pathDiskMoments_tendsto hδ hδ' hc (hMultiple δ hδ hδ')
    P hZ hS hS_top hSN hW hL₀ hGrow hb hSizes hR
  have hErrors : Tendsto (fun n ↦ ∑ i,expectedBoxLoss (μp n) (a n) i^2) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ∑ i,expectedBoxMultipleHit (μp n) (a n) i) atTop (𝓝 0) := by
    have hE (n : ℕ) (i : (P n).Leaf) :=
      (P n).expectedBoxLoss_and_multipleHit_le_disk (W:=W n) i (hS n) (z n) R hf.measurable hf₀ hSupp
    constructor
    · apply squeeze_zero (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) ?_ hMean
      intro n
      apply Finset.sum_le_sum
      intro i _
      exact pow_le_pow_left₀ (expectedBoxLoss_nonneg (μp n) (a n) i (fun _ _ ↦ hf₀ _)) (hE n i).1 2
    · have h₀ (n : ℕ) (i : (P n).Leaf) : 0≤expectedBoxMultipleHit (μp n) (a n) i := by
        unfold expectedBoxMultipleHit
        apply integral_nonneg
        intro A
        change 0≤poissonCellMultipleHit (a n i A)
        unfold poissonCellMultipleHit
        exact ite_nonneg (poissonCellHitCount_nonneg _) le_rfl
      apply squeeze_zero (fun n ↦ Finset.sum_nonneg fun i _ ↦ h₀ n i) ?_ hMulti
      intro n
      exact Finset.sum_le_sum fun i _ ↦ (hE n i).2
  obtain ⟨hSq,hHits⟩ := hErrors
  have hProduct := independentBoxLaplace_tendsto atTop μp a ha ha₀ hΛ hSq hHits hLinear
  have hLaplaceY : Tendsto (fun n ↦ ∫ A, Real.exp (-(∑ j, f (Y n A j))) ∂μ n) atTop
      (𝓝 (Real.exp (-Λ))) := by
    convert hProduct using 1
    ext n
    exact (P n).integral_unfoldedRingLeafLaplace_eq_product (s n) (z n) hf.measurable
  have hLaplaceDiff := tendsto_abs_configurationFunction_sub_zero μ X Y hX hY hMass hDiff
    hf hCpt hf₀ (fun a ↦ Real.exp (-a)) (fun _ _ ha hb ↦ abs_exp_neg_sub_exp_neg_le ha hb)
    (fun n ↦ integrable_configurationLaplace (μ n) (hX n) hf.measurable hf₀)
    (fun n ↦ integrable_configurationLaplace (μ n) (hY n) hf.measurable hf₀)
  exact tendsto_of_nearPoisson_error hLaplaceY hLaplaceDiff

end NHBandPoisson
