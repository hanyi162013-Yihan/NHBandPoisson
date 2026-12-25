module

public import NHBandPoisson.GrowingWindowFamilyPoissonRate
public import NHBandPoisson.SingleCutUniformWindowFamilyRate

/-! The single seam comparison for count vectors in growing unfolded
observation regions and the resulting open-chain Poisson bound. -/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal BigOperators

namespace NHBandPoisson

universe u

theorem unfoldedRadius_div_scale_le_observationScale {c v R : ℝ} (hc : 0<c) (hv : c≤v) (hR : 1≤R)
    {W N : ℕ} (hW : 1≤W) (hN : 1≤N) (hLog : 1≤Real.log (N:ℝ))
    (hSmall : poissonObservationErrorScale W N R≤1) :
    R/Real.sqrt ((N:ℝ)*v)≤poissonObservationErrorScale W N R/Real.sqrt c := by
  let a := Real.sqrt (N:ℝ)
  let β := poissonBandwidthRatio W N
  have hNr : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have ha : 0<a := Real.sqrt_pos_of_pos hNr
  have hR₀ : 0≤R := zero_le_one.trans hR
  have hβ : 0≤β := poissonBandwidthRatio_nonneg W hN
  have hInv : a⁻¹≤β := by
    unfold a β poissonBandwidthRatio
    rw [← one_div]
    have hWr : (1:ℝ)≤W := by exact_mod_cast hW
    exact div_le_div_of_nonneg_right
      (one_le_mul_of_one_le_of_one_le hWr (Real.one_le_rpow hLog (by norm_num))) (Real.sqrt_nonneg _)
  have hR₂ : R≤R^2 := (le_mul_of_one_le_right hR₀ hR).trans_eq (by ring)
  have hGeom : R*a⁻¹≤poissonObservationErrorScale W N R :=
    (mul_le_mul_of_nonneg_left hInv hR₀).trans
      ((mul_le_mul_of_nonneg_right hR₂ hβ).trans
        (radiusSq_mul_poissonBandwidthRatio_le_observationScale hN hR₀ hSmall))
  calc
    _≤R/Real.sqrt ((N:ℝ)*c) := div_le_div_of_nonneg_left hR₀
      (Real.sqrt_pos_of_pos (mul_pos hNr hc)) (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hv hNr.le))
    _=(R*a⁻¹)/Real.sqrt c := by unfold a; rw [Real.sqrt_mul hNr.le,div_mul_eq_div_div,div_eq_mul_inv R]
    _≤_ := div_le_div_of_nonneg_right hGeom (Real.sqrt_nonneg _)

def BulkGrowingCutPairWindowFamilyRate (ν : ℕ→ℂ→ℝ) : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 →
    ∀ W L : ℕ→ℕ,(∀ n,1≤W n) → (∀ n,4≤L n) →
      Tendsto (fun n ↦ W n*L n) atTop atTop →
      Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
      ∃ H>0,∃ a>0,∀ᶠ n in atTop,∀ R>0,
        poissonObservationErrorScale (W n) (W n*L n) (R+1)≤a →
        ∀ z∈bulk δ,∀ (I : Type u) [Fintype I],∀ B : I→Set ℂ,
          (∀ i,MeasurableSet (B i)) → (∀ i,B i⊆closedBall (0:ℂ) R) → ∀ S : Set (I→ℕ),
          let N := W n*L n
          let s := Real.sqrt ((N:ℝ)*ν (W n) z)
          |(scaledBandWindowCountVectorLaw (matrixLaw (W n) (L n)) s z B).real S-
            (scaledBandWindowCountVectorLaw (openMatrixLaw (W n) (L n)) s z B).real S|≤
            H*(volume.real (windowFrontierUnion (N:ℝ)⁻¹ B)+poissonObservationErrorScale (W n) N (R+1))

set_option maxHeartbeats 2000000 in
theorem bulkGrowingCutPairWindowFamilyRate_of_bulkLower {ν : ℕ→ℂ→ℝ}
    (hLower : ∀ δ : ℝ,0<δ → δ<1 →
      ∃ c>0,∀ W : ℕ,1≤W → ∀ z∈bulk δ,c≤ν W z) :
    BulkGrowingCutPairWindowFamilyRate.{u} ν := by
  intro δ hδ hδ' W L hW hL hN hScale
  obtain ⟨c,hc,hν⟩ := hLower δ hδ hδ'
  have hWeak := singleCutBandwidthScale_of_poisson hN hScale
  obtain ⟨C,hC,hDensity⟩ := exists_eventually_cutPair_density_upper hδ hδ' W L hW hL hN hWeak
  obtain ⟨A,hA,b,hb,hGap⟩ :=
    exists_cutPair_unfoldedDiskGap_rate_of_small_shifts hδ hδ' (p:=3) (by norm_num) hc hν
  let H := 1+2*C/c+(A+b)
  let a := min 1 (δ*Real.sqrt c/8)
  have hH : 0<H := by unfold H; positivity
  have ha : 0<a := lt_min zero_lt_one (by positivity)
  have hLog : Tendsto (fun n ↦ Real.log ((W n*L n:ℕ):ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)
  refine ⟨H,hH,a,ha,?_⟩
  filter_upwards [hDensity,hGap W L hW hL hN hWeak,hLog.eventually_ge_atTop 1,hN.eventually_ge_atTop 1,
    (tendsto_order.mp hScale).2 1 zero_lt_one] with n hDen hG hLog₁ hNN hβ₁
  intro R hR hSmall z hz I _ B hB hBR S N s
  let μ := matrixLaw (W n) (L n)
  let T := R+1
  let Q := closedBall (0:ℂ) R
  let r := (N:ℝ)⁻¹
  let U := windowFrontierUnion r B
  let θ := poissonObservationErrorScale (W n) N T
  let β := poissonBandwidthRatio (W n) N
  let bCut := singleCutBandwidthRatio (W n) N
  let Δ := A*r^2*bCut+b*(N:ℝ)^(-(3:ℝ))
  let X (A' : BandMatrix (W n) (L n)) := fun j ↦ (s:ℂ)*(orderedEigenvalues A' j-z)
  let Y (A' : BandMatrix (W n) (L n)) := X (cutPeriodicWrap A')
  have hT₁ : 1≤T := by unfold T; linarith
  have hT₀ : 0≤T := zero_le_one.trans hT₁
  have hθ₀ : 0≤θ := poissonObservationErrorScale_nonneg _ _ hT₀
  have hθ₁ : θ≤1 := hSmall.trans (min_le_left _ _)
  have hθδ : θ≤δ*Real.sqrt c/8 := hSmall.trans (min_le_right _ _)
  have hsT : T/s≤δ/8 := by
    have ht := unfoldedRadius_div_scale_le_observationScale hc (hν _ (hW n) z hz) hT₁ (hW n) hNN hLog₁ hθ₁
    exact (ht.trans (div_le_div_of_nonneg_right hθδ (Real.sqrt_nonneg _))).trans_eq (by
      field_simp [show Real.sqrt c≠0 by positivity])
  have hW₀ : 0<W n := Nat.succ_le_iff.mp (hW n)
  have hL₀ : 0<L n := (by decide : 0<4).trans_le (hL n)
  have hN₀ : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hs : 0<s := Real.sqrt_pos_of_pos (mul_pos hN₀ (hc.trans_le (hν _ (hW n) z hz)))
  have hsN : c*(N:ℝ)≤s^2 := by
    rw [show s^2=(N:ℝ)*ν (W n) z from Real.sq_sqrt
      (mul_nonneg hN₀.le (hc.le.trans (hν _ (hW n) z hz))),mul_comm c]
    exact mul_le_mul_of_nonneg_left (hν _ (hW n) z hz) hN₀.le
  have hr : 0<r := inv_pos.mpr hN₀
  have hr₁ : r≤1 := inv_le_one_of_one_le₀ (by exact_mod_cast hNN)
  have hU : MeasurableSet U := (isOpen_windowFrontierUnion r B).measurableSet
  have hUR : U⊆closedBall (0:ℂ) T := windowFrontierUnion_subset_closedBall_add_one hr₁ hBR
  have hQf : volume Q≠∞ := (isCompact_closedBall _ _).measure_lt_top.ne
  have hX : Measurable X := measurable_unfoldedRingEigenvalues s z
  have hWrap := measurePreserving_cutPeriodicWrap (W n) (L n)
  have hY : Measurable Y := hX.comp hWrap.measurable
  have hShift (w : ℂ) (hw : w∈U) : z+w/(s:ℂ)∈bulk (δ/2) := by
    have hw' : ‖w‖≤T := by simpa only [mem_closedBall,dist_zero_right] using hUR hw
    have hSmall' : (‖w‖+0)/s≤δ/8 := by
      rw [add_zero]
      exact (div_le_div_of_nonneg_right hw' hs.le).trans hsT
    exact unfolded_closedBall_subset_bulk hδ hδ'.le hs hz hSmall'
      (mem_closedBall_self (by rw [zero_div]))
  have hMass := integral_cutPair_unfoldedWindowCount_le_density hW₀ hL₀ hc hC hs hsN z hU hUR
    (fun w hw ↦ (hDen _ (hShift w hw)).1) (fun w hw ↦ (hDen _ (hShift w hw)).2)
  have hDiff (u : ℂ) (hu : u∈Q) :
      (∫ A',|configurationDiskCount (X A') u r-configurationDiskCount (Y A') u r| ∂μ)≤Δ := by
    have hu' : ‖u‖≤R := by simpa only [Q,mem_closedBall,dist_zero_right] using hu
    have hRad : (‖u‖+r)/s≤δ/8 :=
      (div_le_div_of_nonneg_right (add_le_add hu' hr₁) hs.le).trans hsT
    have hSm : r/s≤1 :=
      ((div_le_div_of_nonneg_right (le_add_of_nonneg_left (norm_nonneg _)) hs.le).trans hRad).trans
        (by linarith only [hδ'])
    exact hG z hz u r hr.le hSm hRad
  have hCmp := abs_windowCountVectorLaw_sub_le_of_diskComparison μ hX hY hB measurableSet_closedBall
    hU hQf hBR hr (fun i w hw ↦ mem_window_iff_in_ball_outside_windowFrontierUnion hr hw i) hDiff S
  have hOpen : scaledBandWindowCountVectorLaw (openMatrixLaw (W n) (L n)) s z B=
      μ.map (fun A' i ↦ finitePointWindowCount (Y A') (B i)) := by
    unfold scaledBandWindowCountVectorLaw
    rw [← hWrap.map_eq,Measure.map_map (measurable_scaledBandWindowCountVector s z hB) hWrap.measurable]
    rfl
  have hA' (A' : BandMatrix (W n) (L n)) :
      (∑ j,U.indicator (fun _ : ℂ ↦ (1:ℝ)) (X A' j))=(scaledBandWindowCount s z U A':ℝ) :=
    (scaledBandWindowCount_cast_eq_sum s z U A').symm
  have hB' (A' : BandMatrix (W n) (L n)) :
      (∑ j,U.indicator (fun _ : ℂ ↦ (1:ℝ)) (Y A' j))=(scaledBandWindowCount s z U (cutPeriodicWrap A'):ℝ) :=
    hA' (cutPeriodicWrap A')
  simp only [hA',hB'] at hCmp
  have hInv : r≤bCut := inv_size_le_singleCutBandwidthRatio (hW n) hLog₁
  have hNormΔ : (Real.pi*r^2)⁻¹*Δ≤((A+b)/Real.pi)*bCut := by
    have hId : (Real.pi*r^2)⁻¹*Δ=(A/Real.pi)*bCut+(b/Real.pi)*r := by
      unfold Δ r
      rw [Real.rpow_neg hN₀.le,Real.rpow_ofNat]
      field_simp [Real.pi_ne_zero,hN₀.ne']
    rw [hId]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hInv (by positivity))).trans_eq (by ring)
  have hβ₀ : 0≤β := poissonBandwidthRatio_nonneg _ hNN
  have hβCut : bCut≤β := (singleCutBandwidthRatio_le_poissonBandwidthRatio_sq (W n) N hLog₁).trans
    (pow_le_of_le_one hβ₀ hβ₁.le (by decide : 2≠0))
  have hRadius : R^2*bCut≤θ := by
    refine (mul_le_mul_of_nonneg_left hβCut (sq_nonneg _)).trans ?_
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR.le (show R≤T by unfold T; linarith) 2)
      hβ₀).trans (radiusSq_mul_poissonBandwidthRatio_le_observationScale hNN hT₀ hθ₁)
  have hVolQ : volume.real Q=Real.pi*R^2 := by
    unfold Q
    rw [measureReal_def,Complex.volume_closedBall,ENNReal.toReal_mul,ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hR.le,ENNReal.coe_toReal,NNReal.coe_real_pi,mul_comm]
  have hTerm : (Real.pi*r^2)⁻¹*(volume.real Q*Δ)≤(A+b)*θ := by
    rw [show (Real.pi*r^2)⁻¹*(volume.real Q*Δ)=volume.real Q*((Real.pi*r^2)⁻¹*Δ) by ring]
    refine (mul_le_mul_of_nonneg_left hNormΔ measureReal_nonneg).trans ?_
    rw [hVolQ,show (Real.pi*R^2)*((A+b)/Real.pi*bCut)=(A+b)*(R^2*bCut) by
      field_simp [Real.pi_ne_zero]]
    exact mul_le_mul_of_nonneg_left hRadius (by positivity)
  rw [hOpen]
  refine (hCmp.trans (add_le_add hMass hTerm)).trans ?_
  change (2*C/c)*volume.real U+(A+b)*θ≤H*(volume.real U+θ)
  rw [mul_add]
  have hH₁ : 2*C/c≤H := by unfold H; linarith
  have hH₂ : A+b≤H := by unfold H; linarith only [show 0≤2*C/c by positivity]
  exact add_le_add (mul_le_mul_of_nonneg_right hH₁ measureReal_nonneg) (mul_le_mul_of_nonneg_right hH₂ hθ₀)

theorem bulkOpenGrowingWindowFamilyPoissonRate_of_periodic_and_cut
    (hRing : BulkGrowingWindowFamilyPoissonRate.{u} matrixLaw)
    (hCut : BulkGrowingCutPairWindowFamilyRate.{u} bulkMeanDensityLimit) :
    BulkGrowingWindowFamilyPoissonRate.{u} openMatrixLaw := by
  intro δ hδ hδ' W L hW hL hN hScale
  obtain ⟨H,hH,a,ha,hRing⟩ := hRing δ hδ hδ' W L hW hL hN hScale
  obtain ⟨K,hK,b,hb,hCut⟩ := hCut δ hδ hδ' W L hW hL hN hScale
  refine ⟨H+K,add_pos hH hK,min a b,lt_min ha hb,?_⟩
  filter_upwards [hRing,hCut] with n hnRing hnCut
  intro R hR hSmall z hz I _ B hB hBR S N s
  let p := (scaledBandWindowCountVectorLaw (matrixLaw (W n) (L n)) s z B).real S
  let q := (scaledBandWindowCountVectorLaw (openMatrixLaw (W n) (L n)) s z B).real S
  let v := (PlanarPoissonSample.borelWindowCountVectorLaw B).real S
  let U := volume.real (windowFrontierUnion (N:ℝ)⁻¹ B)+poissonObservationErrorScale (W n) N (R+1)
  have hp : |p-v|≤H*U := hnRing R hR (hSmall.trans (min_le_left _ _)) z hz I B hB hBR S
  have hq : |q-p|≤K*U := by
    rw [abs_sub_comm q p]
    exact hnCut R hR (hSmall.trans (min_le_right _ _)) z hz I B hB hBR S
  change |q-v|≤(H+K)*U
  exact ((abs_sub_le q p v).trans (add_le_add hq hp)).trans_eq (by ring)

end NHBandPoisson
