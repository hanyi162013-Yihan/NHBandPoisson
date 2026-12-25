module

public import NHBandPoisson.PhysicalPieceLaplaceLimit

/-! In a bounded unfolded Borel window the normalized barycenters of
both eigenlines have the Laplace law of a shared uniform location mark
on the Poisson spectrum. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Filter Set
open scoped Topology

namespace NHBandPoisson

def BulkPeriodicBarycenterPoissonLaplaceLimit : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ W L : ℕ→ℕ,
    (∀ n,1≤W n) → (∀ n,4≤L n) → Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
    ∀ (z : ℕ→ℂ),(∀ n,z n∈bulk δ) →
      ∀ B : Set ℂ,MeasurableSet B → Bornology.IsBounded B →
        ∀ fR fL : C(ℂ×ℝ,ℝ),0≤fR → 0≤fL →
          let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
          Tendsto (fun n ↦ ∫ A,periodicBarycenterLaplace (s n) (z n) B fR fL A ∂matrixLaw (W n) (L n))
            atTop (𝓝 (Real.exp (-physicalBarycenterPoissonExponent B fR fL)))

set_option maxHeartbeats 3100000 in
theorem bulkPeriodicBarycenterPoissonLaplaceLimit_of_pieceLaws
    (hLaw : BulkPeriodicPhysicalLeafWindowLawLimit.{0})
    (hMass : BulkPeriodicPartitionWindowEigenvectorMass)
    (hMean : UnfoldedWindowMeanLimit matrixLaw bulkMeanDensityLimit) :
    BulkPeriodicBarycenterPoissonLaplaceLimit := by
  intro δ hδ hδ' W L hW hL hN hScale z hz B hB hBb fR fL hfR hfL s
  let μ n := matrixLaw (W n) (L n)
  let ε n := poissonLocalizationTolerance (W n) (W n*L n)
  have hLtop := tendsto_ringBlockCount_atTop_of_poissonScale W L hW hL hN hScale
  have hε := tendsto_poissonLocalizationTolerance W (fun n ↦ W n*L n) hScale
  have hCount := tendsto_integral_scaledBandWindowCount_of_mean_limit matrixLaw bulkMeanDensityLimit hMean
    hδ hδ' W L hW hL hN hScale z hz hB hBb
  obtain ⟨R,hR,hBR⟩ := hBb.subset_ball_lt 0 (0:ℂ)
  let a : ℂ := ((R+1:ℝ):ℂ)
  have ha : a∉B := by
    intro h
    have hR' := hBR h
    rw [mem_ball,dist_zero_right] at hR'
    change ‖((R+1:ℝ):ℂ)‖<R at hR'
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at hR'
    linarith
  obtain ⟨gRight,hGR₀,hGR⟩ := exists_compactlySupported_locationSections hBb fR hfR
  obtain ⟨gLeft,hGL₀,hGL⟩ := exists_compactlySupported_locationSections hBb fL hfL
  apply Metric.tendsto_nhds.mpr
  intro η hη
  let V := (volume : Measure ℂ).real B
  have hV : 0≤V := measureReal_nonneg
  let ξ := η/(16*(V+1))
  have hξ : 0<ξ := by unfold ξ; positivity
  have hξV : 2*ξ*(V+1)=η/8 := by
    have h₀ : V+1≠0 := by positivity
    unfold ξ
    field_simp
    ring
  obtain ⟨dR,hdR,hModR⟩ := exists_locationSections_uniformModulus hBb fR hξ
  obtain ⟨dL,hdL,hModL⟩ := exists_locationSections_uniformModulus hBb fL hξ
  let d := min dR dL
  have hd : 0<d := lt_min hdR hdL
  have hFR w hw x hx y hy hxy := hModR w hw x hx y hy (le_trans hxy (min_le_left dR dL))
  have hFL w hw x hx y hy hxy := hModL w hw x hx y hy (le_trans hxy (min_le_right dR dL))
  obtain ⟨k,hk⟩ := exists_nat_gt (4/d)
  have hk' : 4/d<(k+1:ℝ) := hk.trans_le (by linarith)
  have hk₀ : 0<(k+1:ℝ) := by positivity
  have hWidthLim : 1/(k+1:ℝ)<d/4 := by
    apply (div_lt_iff₀ hk₀).mpr
    have h := (div_lt_iff₀ hd).mp hk'
    linarith
  let J := Fin (k+1)
  let P n := OpenPathPartition.balancedPath (L n) k
  let e n := OpenPathPartition.balancedPathLeafEquiv (L n) k
  let u := uniformLocationGrid k
  let gR (i : J) := gRight (u i)
  let gL (i : J) := gLeft (u i)
  have hCard n : Fintype.card (P n).Leaf≤k+1 := by
    rw [← Fintype.card_congr (e n),Fintype.card_fin]
  have hWidth : ∀ᶠ n in atTop,∀ i : J,((P n).leafLength (e n i):ℝ)/(L n:ℝ)<d/4 :=
    eventually_all.mpr (fun i ↦ (tendsto_order.mp (OpenPathPartition.tendsto_balancedPath_leafProportion
      L hLtop k i)).2 _ hWidthLim)
  have hStart : ∀ᶠ n in atTop,∀ i : J,|(P n).leafStart (e n i)/(L n:ℝ)-u i|<d/4 := by
    apply eventually_all.mpr
    intro i
    have h := OpenPathPartition.tendsto_balancedPath_leafStartRatio L hLtop k i
    simpa only [Real.dist_eq,P,e,u,uniformLocationGrid] using Metric.tendsto_nhds.mp h (d/4) (by positivity)
  have hεWidth := (tendsto_order.mp hε).2 (d/4) (by positivity)
  have hCountBound := (tendsto_order.mp hCount).2 (V+1) (lt_add_of_pos_right V zero_lt_one)
  have hMassLimit := hMass δ hδ hδ' W L hW hL hN hScale P (k+1) hCard z hz B hB hBb
  have hMassBound := (tendsto_order.mp hMassLimit).2 (η/4) (by positivity)
  have hDiscrete := tendsto_balancedPhysicalPieceLaplace hLaw hδ hδ' W L hW hL hN hScale z hz hB hBb ha k
    fR fL hfR hfL (gR:=gR) (gL:=gL) (fun i ↦ hGR₀ (u i)) (fun i ↦ hGL₀ (u i))
    (fun i ↦ hGR (u i)) (fun i ↦ hGL (u i))
  have hDiscBound := Metric.tendsto_nhds.mp hDiscrete (η/4) (by positivity)
  have hDiv : 1/(k+1:ℝ)≤d := hWidthLim.le.trans (by linarith)
  have hGrid := (abs_exp_neg_sub_exp_neg_le (physicalBarycenterGridExponent_nonneg k hfR hfL)
    (physicalBarycenterPoissonExponent_nonneg (B:=B) hfR hfL)).trans
    (abs_physicalBarycenterGridExponent_sub_le k hB hBb hfR hfL hDiv hFR hFL)
  have hGrid' : |Real.exp (-physicalBarycenterGridExponent k B fR fL)-
      Real.exp (-physicalBarycenterPoissonExponent B fR fL)|≤η/8 := by
    refine hGrid.trans ?_
    rw [← hξV]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)
  filter_upwards [hWidth,hStart,hεWidth,hCountBound,hMassBound,hDiscBound] with n hnW hnS hnε hnC hnM hnD
  have hnLoc (i : J) : ((P n).leafLength (e n i):ℝ)/(L n:ℝ)+ε n+
      |(P n).leafStart (e n i)/(L n:ℝ)-u i|≤d := by
    change ε n<d/4 at hnε
    linarith only [hnW i,hnS i,hnε,hd]
  have hL₀ : 0<L n := (by decide : 0<4).trans_le (hL n)
  have hErr := abs_integral_periodicBarycenterLaplace_sub_pieceTests_le
    (P n) (e n) (hW n) hL₀ (s n) (z n) hB ha hξ.le u (uniformLocationGrid_mem k) hnLoc
    fR fL hfR hfL gR gL (fun i ↦ hGR₀ (u i)) (fun i ↦ hGL₀ (u i))
    (fun i ↦ hGR (u i)) (fun i ↦ hGL (u i)) hFR hFL
  let F := ∫ A,periodicBarycenterLaplace (s n) (z n) B fR fL A ∂μ n
  let G := ∫ A,physicalPieceLaplace gR gL (physicalLeafWindowObservation
    (P n) (e n) (s n) (z n) a B (ε n) A) ∂μ n
  let X := Real.exp (-physicalBarycenterGridExponent k B fR fL)
  let Y := Real.exp (-physicalBarycenterPoissonExponent B fR fL)
  have hProd : (2*ξ)*(∫ A,(scaledBandWindowCount (s n) (z n) B A:ℝ) ∂μ n)≤η/8 :=
    (mul_le_mul_of_nonneg_left hnC.le (by positivity : 0≤2*ξ)).trans_eq hξV
  have h1 : |F-G|<η/8+η/4 := hErr.trans_lt (add_lt_add_of_le_of_lt hProd hnM)
  have h2 : |G-X|<η/4 := by simpa only [Real.dist_eq] using hnD
  change dist F Y<η
  rw [Real.dist_eq]
  have h3 : |X-Y|≤η/8 := hGrid'
  have h := (abs_sub_le F G Y).trans (add_le_add le_rfl (abs_sub_le G X Y))
  linarith only [h,h1,h2,h3,hη]

end NHBandPoisson
