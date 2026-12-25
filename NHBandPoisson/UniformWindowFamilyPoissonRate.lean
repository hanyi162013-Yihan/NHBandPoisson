module

public import NHBandPoisson.CoupledWindowCountEventVariation
public import NHBandPoisson.CutPathWindowCountProjection
public import NHBandPoisson.PoissonPartitionFiniteControls
public import NHBandPoisson.RingPartitionWindowBoundaryGap
public import NHBandPoisson.SingleCutWindowBoundaryRate

/-! Poisson count variation uniformly over finite families that can
grow with system size, using the area of a single union of frontier
neighborhoods. -/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal BigOperators

namespace NHBandPoisson

universe u

def windowFrontierUnion {I : Type*} (r : ℝ) (B : I→Set ℂ) : Set ℂ :=
  ⋃ i,thickening r (frontier (B i))

theorem isOpen_windowFrontierUnion {I : Type*} (r : ℝ) (B : I→Set ℂ) :
    IsOpen (windowFrontierUnion r B) := isOpen_iUnion fun _ ↦ isOpen_thickening

theorem windowFrontierUnion_subset_closedBall_add_one {I : Type*} {r R : ℝ} {B : I→Set ℂ}
    (hr : r≤1) (hB : ∀ i,B i⊆closedBall (0:ℂ) R) :
    windowFrontierUnion r B⊆closedBall (0:ℂ) (R+1) :=
  iUnion_subset fun i ↦ frontier_thickening_subset_closedBall_add_one (hB i) hr

theorem mem_window_iff_in_ball_outside_windowFrontierUnion {I : Type*}
    {r : ℝ} (hr : 0<r) {B : I→Set ℂ} {w : ℂ} (hw : w∉windowFrontierUnion r B)
    (i : I) : ∀ y∈ball w r,y∈B i ↔ w∈B i :=
  mem_window_iff_in_ball_outside_frontier_thickening hr
    (fun h ↦ hw ((subset_iUnion (fun j ↦ thickening r (frontier (B j))) i) h))

def BulkUniformWindowFamilyPoissonRate (μ : ∀ W L : ℕ,Measure (BandMatrix W L)) : Prop :=
  ∀ δ R : ℝ,0<δ → δ<1 → 0<R →
    ∀ W L : ℕ→ℕ,(∀ n,1≤W n) → (∀ n,4≤L n) →
      Tendsto (fun n ↦ W n*L n) atTop atTop →
      Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
      ∃ H>0,∀ᶠ n in atTop,∀ z∈bulk δ,∀ (I : Type u) [Fintype I],∀ B : I→Set ℂ,
        (∀ i,MeasurableSet (B i)) → (∀ i,B i⊆closedBall (0:ℂ) R) → ∀ S : Set (I→ℕ),
        let N := W n*L n
        let s := Real.sqrt ((N:ℝ)*bulkMeanDensityLimit (W n) z)
        |(scaledBandWindowCountVectorLaw (μ (W n) (L n)) s z B).real S-
          (PlanarPoissonSample.borelWindowCountVectorLaw B).real S|≤
          H*(volume.real (windowFrontierUnion (N:ℝ)⁻¹ B)+poissonBandwidthRatio (W n) N^(1/4:ℝ))

set_option maxHeartbeats 2100000 in
theorem bulkRingUniformWindowFamilyPoissonRate_of_bulkLower
    (hLower : ∀ δ : ℝ,0<δ → δ<1 →
      ∃ c>0,∀ W : ℕ,1≤W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z)
    (hPosition : BulkPoissonPathWindowPositionQuarterRootRate) :
    BulkUniformWindowFamilyPoissonRate.{u} matrixLaw := by
  intro δ R hδ hδ' hR W L hW hL hN hScale
  obtain ⟨c,hc,hLower⟩ := hLower δ hδ hδ'
  obtain ⟨C,hC,B₀,hB₀,_,_,M₀,hUpper,hOpen,_⟩ := exists_poissonDensityAndMultipleHitEstimates hδ hδ'
  obtain ⟨A,hA,α,hα,a,ha,b,hb,hControls⟩ :=
    exists_poissonPartition_finite_controls hδ hδ' hc hC hB₀ hUpper hOpen
  obtain ⟨P,hSizes⟩ := exists_poissonPathLengthControlledPartition W L hW hL hN hScale
  let T := R+1
  have hT : 0<T := by unfold T; positivity
  obtain ⟨K,hK,hPosition⟩ := hPosition δ hδ hδ' W L hW hL hN hScale P hSizes T hT
  let Q := closedBall (0:ℂ) R
  have hQ : MeasurableSet Q := isClosed_closedBall.measurableSet
  have hQb : Bornology.IsBounded Q := (isCompact_closedBall _ _).isBounded
  have hQFin : volume Q≠∞ := (isCompact_closedBall _ _).measure_lt_top.ne
  have hQT : Q⊆ball (0:ℂ) T := closedBall_subset_ball (by unfold T; linarith)
  let M := max M₀ 6
  let E := (3*A+(992*Real.exp 24/3)*C*(8/δ)*(T*Real.sqrt (2/c)))/c
  let m := 1+E+C/c
  let d := (8*C/c)*(a+2)+b/Real.pi
  let H := 1+m+d*volume.real Q+K
  have hE₀ : 0≤E := by unfold E; positivity
  have hm : 0≤m := by unfold m; positivity
  have hd : 0≤d := by unfold d; positivity
  refine ⟨H,by unfold H; positivity,?_⟩
  filter_upwards [eventually_poissonQuarterRoot_conditions ha hα hδ (c:=c) T M W L hW hL hN hScale,
    hSizes,hPosition] with n hCond hSize hPos
  intro z hz I _ B hB hBQ S N s
  obtain ⟨hL₆,hN₄,hLog,hCollar,hMin,hMax,hM,hβ,hαβ,hSmall⟩ := hCond
  let k := poissonPathBlocks N
  let τ := poissonCollarBlocks a (W n) N
  let r := (N:ℝ)⁻¹
  let β := poissonBandwidthRatio (W n) N
  let γ := Real.sqrt (Real.sqrt β)
  let q := (W n:ℝ)*(k:ℝ)/(N:ℝ)
  let η := (A*(W n:ℝ)^636*(Real.exp (-α*(L n:ℝ)/W n)+2*Real.exp (-α*(k:ℝ)/W n))+
    (992*Real.exp 24/3)*C*(8/δ)*(T*Real.sqrt (q/c)))/c
  let Δ := (8*C*Real.pi*r^2/c)*((τ:ℝ)/(k:ℝ))+b*(N:ℝ)^(-(3:ℝ))
  let U := windowFrontierUnion r B
  have hU : MeasurableSet U := (isOpen_windowFrontierUnion r B).measurableSet
  have hτ : 0<τ := poissonCollarBlocks_pos a (W n) N
  have hk : 0<k := (by omega : 0<2*τ).trans_le hMin
  have hk₆ : 6≤k := ((le_max_right M₀ 6).trans hM).trans hMin
  have hM₀ : M₀≤2*τ := (le_max_left _ _).trans hM
  have hW₀ : 0<W n := Nat.succ_le_iff.mp (hW n)
  have hL₀ : 0<L n := (by decide : 0<6).trans_le hL₆
  have hN₀ : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hN₁ : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hr : 0<r := inv_pos.mpr hN₀
  have hr₁ : r≤1 := inv_le_one_of_one_le₀ hN₁
  have hUT : U⊆closedBall (0:ℂ) T := windowFrontierUnion_subset_closedBall_add_one hr₁ hBQ
  have hβ₀ : 0≤β := poissonBandwidthRatio_nonneg _ (by omega)
  have hγ₀ : 0≤γ := Real.sqrt_nonneg _
  have hγ₁ : γ≤1 := (roots_le_quarterRoot hβ₀ hβ).2.2
  have hν := hLower _ (hW n) z hz
  obtain ⟨_,hBulk,hρ,hDisk⟩ := hControls (P n) hW₀ hL₆ hk₆ hτ hCollar hMin hSize.1 hM₀
    (poissonCollarBlocks_log_le a (W n) N) z hz hν T hT.le hSmall
  obtain ⟨hCollarError,_,_,hInv,_,hη⟩ := poissonErrors_le_bandwidthQuarterRoot ha.le hα hc hC hA.le
    hδ hT.le hT.le hW₀ hL₀ hN₄ hLog hMax hβ hαβ
  have hηE : η≤E := hη.trans (mul_le_of_le_one_right hE₀ hγ₁)
  have hΔ : (Real.pi*r^2)⁻¹*Δ≤d*γ := by
    have he : (Real.pi*r^2)⁻¹*Δ=(8*C/c)*((τ:ℝ)/(k:ℝ))+(b/Real.pi)*r := by
      unfold Δ r
      rw [Real.rpow_neg hN₀.le,Real.rpow_ofNat]
      field_simp [Real.pi_ne_zero,hc.ne',hN₀.ne']
    rw [he]
    exact (add_le_add (mul_le_mul_of_nonneg_left hCollarError (by positivity))
      (mul_le_mul_of_nonneg_left hInv (by positivity))).trans_eq (by unfold d; ring)
  let X (A : BandMatrix (W n) (L n)) := fun j ↦ (s:ℂ)*(orderedEigenvalues A j-z)
  let Y := (P n).unfoldedRingLeafEigenvalues (W:=W n) s z
  have hDen (l : (P n).Leaf) (u : ℂ) (hu : u∈U) :
      (finiteOpenDensity (W n) ((P n).leafLength l) (z+u/(s:ℂ))).toReal≤C :=
    ENNReal.toReal_le_of_le_ofReal hC
      (hOpen _ _ hW₀ ((hM₀.trans hMin).trans ((P n).leafLength_ge_of_minimumLength hSize.1 l))
        _ (hBulk u (hUT hu)))
  have hMass := (P n).integral_unfoldedRing_and_leaf_windowCount_le_of_density
    ((P n).minimumLength_mono (Nat.succ_le_iff.mpr hk) hSize.1) hW₀ hL₀ hc hC z hν hU hUT
    (fun u hu ↦ hρ u (hUT hu)) hDen
  have hX : Measurable X := measurable_unfoldedRingEigenvalues s z
  have hY : Measurable Y := (P n).measurable_unfoldedRingLeafEigenvalues s z
  have hCmp := abs_windowCountVectorLaw_sub_le_of_diskComparison (matrixLaw (W n) (L n)) hX hY
    hB hQ hU hQFin hBQ hr
    (fun i w hw ↦ mem_window_iff_in_ball_outside_windowFrontierUnion hr hw i)
    (fun w hw ↦ hDisk w r hr.le
      (add_le_add (by simpa only [Q,mem_closedBall,dist_zero_right] using hw) hr₁)) S
  have hCompare : |(scaledBandWindowCountVectorLaw (matrixLaw (W n) (L n)) s z B).real S-
      ((matrixLaw (W n) (L n)).map (fun A i ↦ finitePointWindowCount (Y A) (B i))).real S|≤
        m*volume.real U+(d*volume.real Q)*γ := by
    refine hCmp.trans (add_le_add (hMass.trans ?_) ?_)
    · exact mul_le_mul_of_nonneg_right (by unfold m; linarith only [hηE]) measureReal_nonneg
    · rw [show (Real.pi*r^2)⁻¹*(volume.real Q*Δ)=volume.real Q*((Real.pi*r^2)⁻¹*Δ) by ring]
      exact (mul_le_mul_of_nonneg_left hΔ measureReal_nonneg).trans_eq (by ring)
  have hPoisson := (P n).abs_cutPathBorelWindowCountVectorLaw_sub_poisson_le_of_windowConfiguration s z
    hB hQ hQb hBQ (hPos z hz Q hQ hQb hQT) S
  rw [← sqrt_sqrt_eq_rpow_quarter hβ₀] at hPoisson ⊢
  let mid := ((matrixLaw (W n) (L n)).map (fun A i ↦ finitePointWindowCount (Y A) (B i))).real S
  refine ((abs_sub_le _ mid _).trans (add_le_add hCompare hPoisson)).trans ?_
  change m*volume.real U+(d*volume.real Q)*γ+K*γ≤H*(volume.real U+γ)
  rw [mul_add,add_assoc,← add_mul]
  have hmH : m≤H := by
    unfold H
    linarith only [mul_nonneg hd (measureReal_nonneg (μ:=volume) (s:=Q)),hK]
  exact add_le_add (mul_le_mul_of_nonneg_right hmH measureReal_nonneg)
    (mul_le_mul_of_nonneg_right (by unfold H; linarith only [hm]) hγ₀)

end NHBandPoisson
