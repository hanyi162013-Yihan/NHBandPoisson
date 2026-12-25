module

public import NHBandPoisson.UniformWindowFamilyPoissonRate
public import NHBandPoisson.GrowingCutPathWindowPoissonRate

/-! Quantitative Poisson approximation for arbitrary finite families
of unfolded count windows in a growing observation disk. -/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal BigOperators

namespace NHBandPoisson

universe u

def BulkGrowingWindowFamilyPoissonRate (μ : ∀ W L : ℕ,Measure (BandMatrix W L)) : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 →
    ∀ W L : ℕ→ℕ,(∀ n,1≤W n) → (∀ n,4≤L n) →
      Tendsto (fun n ↦ W n*L n) atTop atTop →
      Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
      ∃ H>0,∃ a>0,∀ᶠ n in atTop,∀ R>0,
        poissonObservationErrorScale (W n) (W n*L n) (R+1)≤a →
        ∀ z∈bulk δ,∀ (I : Type u) [Fintype I],∀ B : I→Set ℂ,
          (∀ i,MeasurableSet (B i)) → (∀ i,B i⊆closedBall (0:ℂ) R) → ∀ S : Set (I→ℕ),
          let N := W n*L n
          let s := Real.sqrt ((N:ℝ)*bulkMeanDensityLimit (W n) z)
          |(scaledBandWindowCountVectorLaw (μ (W n) (L n)) s z B).real S-
            (PlanarPoissonSample.borelWindowCountVectorLaw B).real S|≤
            H*(volume.real (windowFrontierUnion (N:ℝ)⁻¹ B)+poissonObservationErrorScale (W n) N (R+1))

set_option maxHeartbeats 2250000 in
theorem bulkRingGrowingWindowFamilyPoissonRate_of_bulkLower
    (hLower : ∀ δ : ℝ,0<δ → δ<1 →
      ∃ c>0,∀ W : ℕ,1≤W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z)
    (hPosition : BulkGrowingCutPathWindowPositionRate) :
    BulkGrowingWindowFamilyPoissonRate.{u} matrixLaw := by
  intro δ hδ hδ' W L hW hL hN hScale
  obtain ⟨c,hc,hLower⟩ := hLower δ hδ hδ'
  obtain ⟨C,hC,B₀,hB₀,_,_,M₀,hUpper,hOpen,_⟩ := exists_poissonDensityAndMultipleHitEstimates hδ hδ'
  obtain ⟨A,hA,α,hα,a,ha,b,hb,hControls⟩ :=
    exists_poissonPartition_finite_controls hδ hδ' hc hC hB₀ hUpper hOpen
  obtain ⟨P,hSizes⟩ := exists_poissonPathLengthControlledPartition W L hW hL hN hScale
  obtain ⟨K,hK,d,hd,hPosition⟩ := hPosition δ hδ hδ' W L hW hL hN hScale P hSizes
  let M := max M₀ 6
  let G := Real.sqrt (2/c)
  let V := (992*Real.exp 24/3)*C*(8/δ)
  let E := (3*A+V*(δ/16))/c
  let m := 1+E+C/c
  let e := (8*C/c)*(a+2)+b/Real.pi
  let H := 1+m+Real.pi*e+K
  let t := min d (min 1 (δ/(16*G)))
  have hG : 0<G := Real.sqrt_pos_of_pos (by positivity)
  have hV : 0≤V := by unfold V; positivity
  have hm : 0≤m := by unfold m E; positivity
  have he : 0≤e := by unfold e; positivity
  have hH : 0<H := by unfold H; positivity
  have ht : 0<t := lt_min hd (lt_min zero_lt_one (by positivity))
  refine ⟨H,hH,t,ht,?_⟩
  filter_upwards [eventually_poissonQuarterRoot_conditions ha hα hδ (c:=c) 0 M W L hW hL hN hScale,
    hSizes,hPosition] with n hCond hSize hPos
  intro R hR hSmall z hz I _ B hB hBQ S N s
  obtain ⟨hL₆,hN₄,hLog,hCollar,hMin,hMax,hM,_,hαβ,_⟩ := hCond
  let T := R+1
  let Q := closedBall (0:ℂ) R
  let k := poissonPathBlocks N
  let τ := poissonCollarBlocks a (W n) N
  let r := (N:ℝ)⁻¹
  let β := poissonBandwidthRatio (W n) N
  let θ := poissonObservationErrorScale (W n) N T
  let q := (W n:ℝ)*(k:ℝ)/(N:ℝ)
  let η := (A*(W n:ℝ)^636*(Real.exp (-α*(L n:ℝ)/W n)+2*Real.exp (-α*(k:ℝ)/W n))+
    V*(T*Real.sqrt (q/c)))/c
  let Δ := (8*C*Real.pi*r^2/c)*((τ:ℝ)/(k:ℝ))+b*(N:ℝ)^(-(3:ℝ))
  let U := windowFrontierUnion r B
  have hU : MeasurableSet U := (isOpen_windowFrontierUnion r B).measurableSet
  have hT : 0<T := by unfold T; positivity
  have hQ : MeasurableSet Q := measurableSet_closedBall
  have hQb : Bornology.IsBounded Q := (isCompact_closedBall _ _).isBounded
  have hQFin : volume Q≠∞ := (isCompact_closedBall _ _).measure_lt_top.ne
  have hQT : Q⊆ball (0:ℂ) T := closedBall_subset_ball (by unfold T; linarith)
  have hθ₁ : θ≤1 := hSmall.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hθg : θ≤δ/(16*G) := hSmall.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hGeo : T*Real.sqrt (q/c)≤δ/16 := by
    have h := (poissonGrowingWindow_errors_le_observationScale hc hT.le (hW n) hN₄ hLog hθ₁).1
    change T*Real.sqrt (q/c)≤G*θ at h
    exact (h.trans (mul_le_mul_of_nonneg_left hθg hG.le)).trans_eq (by field_simp [hG.ne'])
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
  have hν := hLower _ (hW n) z hz
  obtain ⟨_,hBulk,hρ,hDisk⟩ := hControls (P n) hW₀ hL₆ hk₆ hτ hCollar hMin hSize.1 hM₀
    (poissonCollarBlocks_log_le a (W n) N) z hz hν T hT.le hGeo
  obtain ⟨hCollarRatio,_,_,hInv⟩ := poissonPathErrors_le_bandwidthRatio ha.le hc hT.le (hW n) hN₄ hLog
  have hΔ : (Real.pi*r^2)⁻¹*Δ≤e*β := by
    have hEq : (Real.pi*r^2)⁻¹*Δ=(8*C/c)*((τ:ℝ)/(k:ℝ))+(b/Real.pi)*r := by
      unfold Δ r
      rw [Real.rpow_neg hN₀.le,Real.rpow_ofNat]
      field_simp [Real.pi_ne_zero,hc.ne',hN₀.ne']
    rw [hEq]
    exact (add_le_add (mul_le_mul_of_nonneg_left hCollarRatio (by positivity))
      (mul_le_mul_of_nonneg_left hInv (by positivity))).trans_eq (by unfold e; ring)
  obtain ⟨hExpL,hExpk⟩ := poisson_referenceDensity_exp_le_inv_power hα (p:=1) zero_le_one hW₀ hL₀
    hN₄ hMax hαβ
  rw [Real.rpow_neg_one] at hExpL hExpk
  have hExp : A*(W n:ℝ)^636*(Real.exp (-α*(L n:ℝ)/W n)+2*Real.exp (-α*(k:ℝ)/W n))≤3*A := by
    have h1 := mul_le_mul_of_nonneg_left (hExpL.trans hr₁) hA.le
    have h2 := mul_le_mul_of_nonneg_left (hExpk.trans hr₁) hA.le
    nlinarith only [h1,h2]
  have hηE : η≤E := div_le_div_of_nonneg_right
    (add_le_add hExp (mul_le_mul_of_nonneg_left hGeo hV)) hc.le
  have hVolQ : volume.real Q=Real.pi*R^2 := by
    unfold Q
    rw [measureReal_def,Complex.volume_closedBall,ENNReal.toReal_mul,ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hR.le,ENNReal.coe_toReal,NNReal.coe_real_pi,mul_comm]
  have hRβ : R^2*β≤θ := by
    have hβ₀ : 0≤β := poissonBandwidthRatio_nonneg _ (by omega)
    apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR.le (show R≤T by unfold T; linarith) 2) hβ₀)
    exact radiusSq_mul_poissonBandwidthRatio_le_observationScale (by omega : 1≤N) hT.le hθ₁
  have hΔQ : (Real.pi*r^2)⁻¹*(volume.real Q*Δ)≤(Real.pi*e)*θ := by
    rw [show (Real.pi*r^2)⁻¹*(volume.real Q*Δ)=volume.real Q*((Real.pi*r^2)⁻¹*Δ) by ring]
    refine (mul_le_mul_of_nonneg_left hΔ measureReal_nonneg).trans ?_
    rw [hVolQ,show Real.pi*R^2*(e*β)=(Real.pi*e)*(R^2*β) by ring]
    exact mul_le_mul_of_nonneg_left hRβ (by positivity)
  let X (A' : BandMatrix (W n) (L n)) := fun j ↦ (s:ℂ)*(orderedEigenvalues A' j-z)
  let Y := (P n).unfoldedRingLeafEigenvalues (W:=W n) s z
  have hX : Measurable X := measurable_unfoldedRingEigenvalues s z
  have hY : Measurable Y := (P n).measurable_unfoldedRingLeafEigenvalues s z
  have hDen (l : (P n).Leaf) (u : ℂ) (hu : u∈U) :
      (finiteOpenDensity (W n) ((P n).leafLength l) (z+u/(s:ℂ))).toReal≤C :=
    ENNReal.toReal_le_of_le_ofReal hC
      (hOpen _ _ hW₀ ((hM₀.trans hMin).trans ((P n).leafLength_ge_of_minimumLength hSize.1 l))
        _ (hBulk u (hUT hu)))
  have hMass := (P n).integral_unfoldedRing_and_leaf_windowCount_le_of_density
    ((P n).minimumLength_mono (Nat.succ_le_iff.mpr hk) hSize.1) hW₀ hL₀ hc hC z hν hU hUT
    (fun u hu ↦ hρ u (hUT hu)) hDen
  have hCmp := abs_windowCountVectorLaw_sub_le_of_diskComparison (matrixLaw (W n) (L n)) hX hY
    hB hQ hU hQFin hBQ hr
    (fun i w hw ↦ mem_window_iff_in_ball_outside_windowFrontierUnion hr hw i)
    (fun w hw ↦ hDisk w r hr.le
      (add_le_add (by simpa only [Q,mem_closedBall,dist_zero_right] using hw) hr₁)) S
  let mid := ((matrixLaw (W n) (L n)).map (fun A' i ↦ finitePointWindowCount (Y A') (B i))).real S
  have hCompare : |(scaledBandWindowCountVectorLaw (matrixLaw (W n) (L n)) s z B).real S-mid|≤
        m*volume.real U+(Real.pi*e)*θ :=
    hCmp.trans (add_le_add (hMass.trans (mul_le_mul_of_nonneg_right
      (by unfold m; linarith only [hηE]) measureReal_nonneg)) hΔQ)
  have hPoisson := (P n).abs_cutPathBorelWindowCountVectorLaw_sub_poisson_le_of_windowConfiguration s z
    hB hQ hQb hBQ (hPos T hT (hSmall.trans (min_le_left _ _)) z hz Q hQ hQb hQT) S
  refine ((abs_sub_le _ mid _).trans (add_le_add hCompare hPoisson)).trans ?_
  change m*volume.real U+(Real.pi*e)*θ+K*θ≤H*(volume.real U+θ)
  have hmH : m≤H := by unfold H; linarith only [mul_nonneg Real.pi_pos.le he,hK.le]
  have hEH : Real.pi*e+K≤H := by unfold H; linarith only [hm]
  have hθ₀ : 0≤θ := poissonObservationErrorScale_nonneg _ _ hT.le
  calc
    _=m*volume.real U+(Real.pi*e+K)*θ := by ring
    _≤H*volume.real U+H*θ :=
      add_le_add (mul_le_mul_of_nonneg_right hmH measureReal_nonneg)
        (mul_le_mul_of_nonneg_right hEH hθ₀)
    _=_ := (mul_add _ _ _).symm

theorem tendsto_growingWindowFamilyPoissonError_of_rate
    {μ : ∀ W L : ℕ,Measure (BandMatrix W L)} (hRate : BulkGrowingWindowFamilyPoissonRate.{u} μ)
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) (W L : ℕ→ℕ)
    (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n) (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (R : ℕ→ℝ) (hR : ∀ n,0<R n)
    (hGrowth : Tendsto (fun n ↦ poissonObservationErrorScale (W n) (W n*L n) (R n+1)) atTop (𝓝 0))
    (I : ℕ→Type u) [∀ n,Fintype (I n)] (B : ∀ n,I n→Set ℂ)
    (hB : ∀ n i,MeasurableSet (B n i)) (hBR : ∀ n i,B n i⊆closedBall (0:ℂ) (R n))
    (hFrontier : Tendsto (fun n ↦ volume.real
      (windowFrontierUnion (((W n*L n:ℕ):ℝ)⁻¹) (B n))) atTop (𝓝 0))
    (z : ℕ→ℂ) (hz : ∀ n,z n∈bulk δ) (S : ∀ n,Set (I n→ℕ)) :
    Tendsto (fun n ↦
      let s := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
      |(scaledBandWindowCountVectorLaw (μ (W n) (L n)) s (z n) (B n)).real (S n)-
        (PlanarPoissonSample.borelWindowCountVectorLaw (B n)).real (S n)|) atTop (𝓝 0) := by
  obtain ⟨H,_,a,ha,hRate⟩ := hRate δ hδ hδ' W L hW hL hN hScale
  have hUpper : Tendsto (fun n ↦ H*(volume.real
      (windowFrontierUnion (((W n*L n:ℕ):ℝ)⁻¹) (B n))+
        poissonObservationErrorScale (W n) (W n*L n) (R n+1))) atTop (𝓝 0) := by
    simpa only [add_zero,mul_zero] using (hFrontier.add hGrowth).const_mul H
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hUpper
  filter_upwards [hRate,(tendsto_order.mp hGrowth).2 a ha] with n hn hSmall
  exact hn (R n) (hR n) hSmall.le (z n) (hz n) (I n) (B n) (hB n) (hBR n) (S n)

end NHBandPoisson
