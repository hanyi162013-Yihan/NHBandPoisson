module

public import NHBandPoisson.RingPartitionWindowBoundaryGap
public import NHBandPoisson.PoissonPartitionFiniteControls
public import NHBandPoisson.PoissonQuarterRootScale

/-! The periodic Poisson count error in disjoint Borel windows.
The finite frontier neighborhoods account for the comparison of
the ring with its coupled ordinary paths. -/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped Topology NNReal ENNReal BigOperators

namespace NHBandPoisson

def BulkDisjointWindowBoundaryPoissonRate
    (μ : ∀ W L : ℕ,Measure (BandMatrix W L)) (I : Type*) [Fintype I] : Prop :=
  ∀ δ R : ℝ,0<δ → δ<1 → 0<R → ∃ C>0,
    ∀ W L : ℕ→ℕ,(∀ n,1≤W n) → (∀ n,4≤L n) →
      Tendsto (fun n ↦ W n*L n) atTop atTop →
      Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
      ∀ᶠ n in atTop,∀ z∈bulk δ,∀ (B : I→Set ℂ),
        (∀ i,MeasurableSet (B i)) → (∀ i,B i⊆closedBall (0:ℂ) R) →
        (Pairwise fun i j ↦ Disjoint (B i) (B j)) → ∀ S : Set (I→ℕ),
        let N := W n*L n
        let s := Real.sqrt ((N:ℝ)*bulkMeanDensityLimit (W n) z)
        |(scaledBandWindowCountVectorLaw (μ (W n) (L n)) s z B).real S-
          (planarPoissonWindowCountVectorLaw B).real S|≤
          C*((∑ i,volume.real (thickening (N:ℝ)⁻¹ (frontier (B i))))+
            poissonBandwidthRatio (W n) N^(1/4:ℝ))

set_option maxHeartbeats 2100000 in
theorem periodicDisjointWindowBoundaryPoissonRate_of_bulkLower {I : Type*} [Fintype I]
    (hLower : ∀ δ : ℝ,0<δ → δ<1 →
      ∃ c>0,∀ W : ℕ,1≤W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z) :
    BulkDisjointWindowBoundaryPoissonRate matrixLaw I := by
  intro δ R hδ hδ' hR
  obtain ⟨c,hc,hLower⟩ := hLower δ hδ hδ'
  obtain ⟨C,hC,B₀,hB₀,D,hD,M₀,hUpper,hOpen,hHits⟩ := exists_poissonDensityAndMultipleHitEstimates hδ hδ'
  obtain ⟨A,hA,α,hα,a,ha,b,hb,hControls⟩ :=
    exists_poissonPartition_finite_controls hδ hδ' hc hC hB₀ hUpper hOpen
  let M := max M₀ 6
  let T := R+1
  let area := Real.pi*T^2/c
  let E := (3*A+(992*Real.exp 24/3)*C*(8/δ)*(T*Real.sqrt (2/c)))/c
  let mb := 1+E+C/c
  let cb := (8*C/c)*(a+2)+b/Real.pi
  let V := (Fintype.card I:ℝ)*volume.real (closedBall (0:ℂ) R)
  let G := 4*(C*area)^2+4*D*area*Real.sqrt (T/Real.sqrt c)
  let J := 1+2*mb+(2*cb+E)*V+G
  have hT : 0<T := by unfold T; positivity
  have hE : 0≤E := by unfold E; positivity
  have hmb : 0≤mb := by unfold mb; positivity
  have hcb : 0≤cb := by unfold cb; positivity
  have hV : 0≤V := mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg
  have hG : 0≤G := by unfold G area; positivity
  have hJ : 0<J := by unfold J; positivity
  refine ⟨J,hJ,?_⟩
  intro W L hW hL hN hScale
  filter_upwards [eventually_poissonQuarterRoot_conditions ha hα hδ (c:=c) T M W L hW hL hN hScale]
  with n hsizes z hz B hB hBR hDis S N s
  obtain ⟨hL₆,hN₄,hLog,hCollar,hMin,hMax,hM,hβ,hαβ,hSmall⟩ := hsizes
  let k := poissonPathBlocks N
  let h := poissonCollarBlocks a (W n) N
  let r := (N:ℝ)⁻¹
  let β := poissonBandwidthRatio (W n) N
  let γ := Real.sqrt (Real.sqrt β)
  let q := (W n:ℝ)*(k:ℝ)/(N:ℝ)
  let χ := Real.sqrt ((T/Real.sqrt c)*(Real.sqrt (2*q)*Real.log (2*(N:ℝ))))
  let η := (A*(W n:ℝ)^636*(Real.exp (-α*(L n:ℝ)/W n)+2*Real.exp (-α*(k:ℝ)/W n))+
    (992*Real.exp 24/3)*C*(8/δ)*(T*Real.sqrt (q/c)))/c
  let Δ := (8*C*Real.pi*r^2/c)*((h:ℝ)/(k:ℝ))+b*(N:ℝ)^(-(3:ℝ))
  let Q (i : I) := (volume (B i)).toNNReal
  let v (i : I) := volume.real (B i)
  let F := ∑ i,volume.real (thickening r (frontier (B i)))
  have hh : 0<h := poissonCollarBlocks_pos a (W n) N
  have hkk : 0<k := (by omega : 0<2*h).trans_le hMin
  have hk₆ : 6≤k := ((le_max_right M₀ 6).trans hM).trans hMin
  have hM₀ : M₀≤2*h := (le_max_left _ _).trans hM
  have hW₀ : 0<W n := Nat.succ_le_iff.mp (hW n)
  have hL₀ : 0<L n := (by decide : 0<6).trans_le hL₆
  have hN₀ : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hN₁ : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hr : 0<r := inv_pos.mpr hN₀
  have hr₁ : r≤1 := inv_le_one_of_one_le₀ hN₁
  have hβ₀ : 0≤β := poissonBandwidthRatio_nonneg _ (by omega)
  have hγ₀ : 0≤γ := Real.sqrt_nonneg _
  have hγ₁ : γ≤1 := (roots_le_quarterRoot hβ₀ hβ).2.2
  have hv (i : I) : 0≤v i := measureReal_nonneg
  have hF : 0≤F := Finset.sum_nonneg (fun _ _ ↦ measureReal_nonneg)
  have hVs : (∑ i,v i)≤V := by
    calc
      _≤∑ _i : I,volume.real (closedBall (0:ℂ) R) := Finset.sum_le_sum fun i _ ↦
        measureReal_mono (hBR i) (isCompact_closedBall (0:ℂ) R).measure_lt_top.ne
      _=_ := by unfold V; rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hν := hLower _ (hW n) z hz
  have hν₀ := hc.trans_le hν
  have hs : 0<s := Real.sqrt_pos_of_pos (mul_pos hN₀ hν₀)
  have hsN : c*(N:ℝ)≤s^2 := by
    have he : s^2=(N:ℝ)*bulkMeanDensityLimit (W n) z := Real.sq_sqrt (mul_nonneg hN₀.le hν₀.le)
    rw [he,mul_comm c]
    exact mul_le_mul_of_nonneg_left hν hN₀.le
  obtain ⟨P,hP,hSizes,_⟩ := OpenPathPartition.exists_lengthControlledPartition hkk hMax
  obtain ⟨hBall,hBulk,hρ,hDisk⟩ := hControls P hW₀ hL₆ hk₆ hh hCollar hMin hP hM₀
    (poissonCollarBlocks_log_le a (W n) N) z hz hν T hT.le hSmall
  obtain ⟨hHK,hq,hχ,hInv,_,hη⟩ := poissonErrors_le_bandwidthQuarterRoot ha.le hα hc hC hA.le
    hδ hT.le hT.le hW₀ hL₀ hN₄ hLog hMax hβ hαβ
  have hηE : η≤E := hη.trans (mul_le_of_le_one_right hE hγ₁)
  have hDelta : (Real.pi*r^2)⁻¹*Δ≤cb*γ := by
    have he : (Real.pi*r^2)⁻¹*Δ=(8*C/c)*((h:ℝ)/(k:ℝ))+(b/Real.pi)*r := by
      unfold Δ r
      rw [Real.rpow_neg hN₀.le,Real.rpow_ofNat]
      field_simp [Real.pi_ne_zero,hc.ne',hN₀.ne']
    rw [he]
    exact (add_le_add (mul_le_mul_of_nonneg_left hHK (by positivity))
      (mul_le_mul_of_nonneg_left hInv (by positivity))).trans_eq (by unfold cb; ring)
  have hGap (i : I) : P.ringLeafWindowCountGap (W n) s z (B i)≤
      mb*volume.real (thickening r (frontier (B i)))+cb*(v i)*γ := by
    let U := thickening r (frontier (B i))
    have hU : MeasurableSet U := isOpen_thickening.measurableSet
    have hUT : U⊆closedBall (0:ℂ) T := frontier_thickening_subset_closedBall_add_one (hBR i) hr₁
    have hFin : (volume : Measure ℂ) (B i)≠∞ :=
      ne_top_of_le_ne_top (isCompact_closedBall (0:ℂ) R).measure_lt_top.ne (measure_mono (hBR i))
    have hDen (l : P.Leaf) (u : ℂ) (hu : u∈U) :
        (finiteOpenDensity (W n) (P.leafLength l) (z+u/(s:ℂ))).toReal≤C :=
      ENNReal.toReal_le_of_le_ofReal hC
        (hOpen _ _ hW₀ ((hM₀.trans hMin).trans (P.leafLength_ge_of_minimumLength hP l))
          _ (hBulk u (hUT hu)))
    have hMass := P.integral_unfoldedRing_and_leaf_windowCount_le_of_density
      (P.minimumLength_mono (Nat.succ_le_iff.mpr hkk) hP) hW₀ hL₀ hc hC z hν hU hUT
      (fun u hu ↦ hρ u (hUT hu)) hDen
    have he := P.ringLeafWindowCountGap_le_boundaryLayer (W:=W n) s z (hB i) hU hFin hr
      (fun _ hw ↦ mem_window_iff_in_ball_outside_frontier_thickening hr hw)
      hMass (fun w hw ↦ hDisk w r hr.le
        (add_le_add (by simpa only [mem_closedBall,dist_zero_right] using hBR i hw) hr₁))
    refine he.trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_right (by unfold mb; linarith only [hηE]) measureReal_nonneg
    · rw [show (Real.pi*r^2)⁻¹*(volume.real (B i)*Δ)=v i*((Real.pi*r^2)⁻¹*Δ) by unfold v; ring]
      exact (mul_le_mul_of_nonneg_left hDelta (hv i)).trans_eq (by ring)
  have hGapSum : (∑ i,P.ringLeafWindowCountGap (W n) s z (B i))≤mb*F+(cb*V)*γ := by
    calc
      _≤∑ i,(mb*volume.real (thickening r (frontier (B i)))+cb*(v i)*γ) :=
        Finset.sum_le_sum fun i _ ↦ hGap i
      _≤_ := by
        rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,← Finset.mul_sum]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hVs hcb) hγ₀)
  have hMean (i : I) : |(∫ A' : BandMatrix (W n) (L n),(scaledBandWindowCount s z (B i) A':ℝ)
      ∂matrixLaw (W n) (L n))-(Q i:ℝ)|≤(E*v i)*γ := by
    have ht : B i⊆closedBall (0:ℂ) T :=
      (hBR i).trans (closedBall_subset_closedBall (by unfold T; linarith))
    exact (abs_integral_unfoldedRingWindowCount_sub_area_le hW₀ hL₀ z hν₀ (hB i) ht
      (fun w hw ↦ hρ w (ht hw))).trans
        ((mul_le_mul_of_nonneg_right hη (hv i)).trans_eq (by ring))
  have hMeanSum : (∑ i,|(∫ A' : BandMatrix (W n) (L n),(scaledBandWindowCount s z (B i) A':ℝ)
      ∂matrixLaw (W n) (L n))-(Q i:ℝ)|)≤(E*V)*γ := by
    calc
      _≤∑ i,(E*v i)*γ := Finset.sum_le_sum fun i _ ↦ hMean i
      _≤_ := by
        rw [← Finset.sum_mul,← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hVs hE) hγ₀
  have hMoments : 2*(C*area)^2*q+2*D*area*χ≤G*γ :=
    (add_le_add (mul_le_mul_of_nonneg_left hq (by positivity))
      (mul_le_mul_of_nonneg_left hχ (by unfold area; positivity))).trans_eq (by unfold G; ring)
  have hErr := P.abs_ringWindowCountLaw_sub_targetPoisson_le hc hC hD hOpen hHits hW₀ hL₀
    (hM₀.trans hMin) hkk hP (fun l ↦ (hSizes l).le) hs hsN hT (ball_subset_closedBall.trans hBall)
    hB (fun i ↦ (hBR i).trans (closedBall_subset_ball (by unfold T; linarith))) hDis Q S
  rw [← sqrt_sqrt_eq_rpow_quarter hβ₀]
  change _≤J*(F+γ)
  refine hErr.trans ?_
  change 2*(∑ i,P.ringLeafWindowCountGap (W n) s z (B i))+2*(C*area)^2*q+2*D*area*χ+
    (∑ i,|(∫ A' : BandMatrix (W n) (L n),(scaledBandWindowCount s z (B i) A':ℝ)
      ∂matrixLaw (W n) (L n))-(Q i:ℝ)|)≤J*(F+γ)
  have hJ₁ : 2*mb≤J := by
    have hArea : 0≤(2*cb+E)*V := by positivity
    unfold J
    linarith only [hArea,hG]
  have hJ₂ : 2*cb*V+E*V+G≤J := by
    unfold J
    nlinarith only [hmb]
  calc
    _≤(2*mb)*F+(2*cb*V+E*V+G)*γ := by
      linarith only [hGapSum,hMeanSum,hMoments,show (2*mb)*F+(2*cb*V+E*V+G)*γ=
        2*(mb*F+(cb*V)*γ)+(E*V)*γ+G*γ by ring]
    _≤J*F+J*γ := add_le_add (mul_le_mul_of_nonneg_right hJ₁ hF) (mul_le_mul_of_nonneg_right hJ₂ hγ₀)
    _=_ := (mul_add _ _ _).symm

end NHBandPoisson
