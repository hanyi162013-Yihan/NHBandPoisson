module

public import NHBandPoisson.RevisedCoreComparison
public import NHBandPoisson.GrowingDensityActualReferenceExpansion

/-! Section 6.2 to Section 7.3. Use the existing growing-width density
theorem to keep the entire unfolded test disk in the bulk. The rates in
the probability estimates are uniform in the leaf and in the source. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Metric
open scoped ENNReal Matrix Topology

namespace NHBandPoisson

variable {δ : ℝ} {W L : ℕ→ℕ} {z : ℕ→ℂ} {P : ∀ n, OpenPathPartition (L n)}

theorem revisedCoreCutScale_atTop (h : PoissonNearCut δ W L z P) :
    Tendsto (poissonCutScale W L z) atTop atTop := by
  have hWide := tendsto_width_of_poissonAspectRoot_near h.aspect h.near
  have hN : Tendsto (fun n ↦ W n * L n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_right _ (by have := h.length n; omega)) hWide
  have hNr : Tendsto (fun n ↦ ((W n * L n:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  have hν := tendsto_bulkDensity_of_growingWidthRate growingWidthBulkDensityRate
    h.delta_pos h.delta_lt hWide h.center
  exact Real.tendsto_sqrt_atTop.comp (hNr.atTop_mul_pos (by positivity) hν)

theorem revisedCoreCutScale_bulk (h : PoissonNearCut δ W L z P) (R : ℝ) :
    ∀ᶠ n in atTop, ∀ u ∈ ball (0:ℂ) (R+1),
      z n + u / (poissonCutScale W L z n : ℂ) ∈ bulk (δ/2) := by
  have hδ := h.delta_pos
  have ht := revisedCoreCutScale_atTop h
  filter_upwards [ht.eventually_gt_atTop 0, ht.eventually_ge_atTop (8*(R+1)/δ)]
    with n hs hscale u hu
  have hGeo : (‖(0:ℂ)‖+(R+1))/poissonCutScale W L z n ≤ δ/8 := by
    simp only [norm_zero,zero_add]
    apply (div_le_iff₀ hs).mpr
    linarith [(div_le_iff₀ hδ).mp hscale]
  apply unfolded_closedBall_subset_bulk hδ h.delta_lt.le hs (h.center n) hGeo
  rw [mem_ball,dist_zero_right] at hu
  simpa only [zero_div,add_zero,mem_closedBall,dist_eq_norm,add_sub_cancel_left,
    norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs] using
    div_le_div_of_nonneg_right hu.le hs.le

theorem revisedCoreCut_depth (h : PoissonNearCut δ W L z P) (M : ℕ) :
    ∀ᶠ n in atTop, M * W n ≤ poissonCoreDepth (W n) (L n) := by
  filter_upwards [(tendsto_poissonCoreDepth_div_width h.width h.aspect).eventually_ge_atTop
    (M:ℝ)] with n hn
  have hw : 0 < (W n:ℝ) := by exact_mod_cast (show 0 < W n from h.width n)
  exact_mod_cast (le_div_iff₀ hw).mp hn

set_option maxHeartbeats 1100000 in
theorem poissonNearColumnDecay_of_revisedCore (hRatio : PoissonOpenRatioDecay)
    (hProp : RevisedCorePropagationEstimate) : PoissonNearColumnDecay := by
  intro δ W L z P hCut R _
  have hδ : 0 < δ/2 := half_pos hCut.delta_pos
  have hδ' : δ/2 < 1 := by linarith [hCut.delta_lt]
  obtain ⟨C,hC,c,hc,N,hN⟩ := hRatio _ hδ hδ'
  obtain ⟨d,hd,B,hB,M,hM⟩ := hProp _ hδ hδ'
  let K := revisedCoreConstant C B
  have hK : 0 ≤ K := revisedCoreConstant_nonneg hC.le hB
  refine ⟨d,hd,K,hK,K,hK,?_⟩
  have hW := tendsto_width_of_poissonAspectRoot_near hCut.aspect hCut.near
  have hTol := tendsto_revisedCoreTolerance hCut.width hCut.aspect hCut.near hd
  filter_upwards [hCut.sizes,hW.eventually_ge_atTop M,hW.eventually_ge_atTop N,
    revisedCoreCutScale_bulk hCut R,revisedCoreCut_depth hCut M,
    hTol.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/3)),
    hCut.aspect.eventually_ge_atTop 2] with n hp hwM hwN hz hr hε hsize j i hi u hu
  let r := poissonCoreDepth (W n) (L n)
  let w := z n + u / (poissonCutScale W L z n : ℂ)
  have hw := hCut.width n
  have hw' : w ∈ bulk (δ/2) := hz u hu
  have hn := hp.1.trans ((P n).leafLength_ge_of_minimumLength hp.2.1 j)
  obtain ⟨_,hL,hL',_⟩ := poissonNearBlocks_bounds hw hsize (hCut.near n)
  obtain ⟨ha,hb⟩ := (Finset.mem_filter.mp hi).2
  obtain ⟨a,b,_,_,hAB⟩ := hM _ _ r hwM hw (hp.1.trans hL) hL' hr (P n) j hn i ha hb w hw'
  have hRat (k : Fin ((P n).leafLength j)) :
      (∫⁻ Q, ENNReal.ofReal (probeMassRatio i k (pinnedRowCandidate Q w i))
        ∂openMatrixLaw (W n) ((P n).leafLength j)) ≤ ENNReal.ofReal C := by
    refine (hN _ _ hwN hw hn (hp.2.2 j).2 w hw' i k).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_of_le_one_right hC.le (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (Nat.cast_nonneg _)))
  simp_rw [poissonLeafColumn_eq_revisedCoreDifference]
  refine (revisedCore_comparison hw (P n) j i a b w hC.le hB
    (revisedCoreTolerance_pos _ _ _) hε hRat hAB).trans_eq ?_
  unfold revisedCoreTolerance K
  congr 1
  ring

end NHBandPoisson
