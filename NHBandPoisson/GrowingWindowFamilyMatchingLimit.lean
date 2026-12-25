module

public import NHBandPoisson.GrowingWindowFamilyPoissonMatchingRate
public import NHBandPoisson.GrowingWindowGridScale

/-! A square-root grid gives an explicit displacement bound and a
limit criterion for simultaneous matching in moving windows. -/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal

namespace NHBandPoisson

universe u

theorem one_add_radius_mul_sqrt_size_inv_le_observationScale {W N : ℕ}
    (hW : 1≤W) (hN : 1≤N) (hLog : 1≤Real.log (N:ℝ)) {R : ℝ} (hR : 0≤R)
    (hSmall : poissonObservationErrorScale W N (2*R+1)≤1) :
    (1+R)*(Real.sqrt (N:ℝ))⁻¹≤poissonObservationErrorScale W N (2*R+1) := by
  let T := 2*R+1
  have hT : 0≤T := by unfold T; positivity
  have hT₁ : 1≤1+T := by linarith
  have hR' : 1+R≤(1+T)^4 := by
    have hPow := pow_le_pow_right₀ hT₁ (by decide : (1:ℕ)≤4)
    rw [pow_one] at hPow
    exact (show 1+R≤1+T by unfold T; linarith).trans hPow
  calc
    _≤(1+R)*poissonBandwidthRatio W N :=
      mul_le_mul_of_nonneg_left (sqrt_size_inv_le_poissonBandwidthRatio hW hLog) (by positivity)
    _≤(1+T)^4*poissonBandwidthRatio W N :=
      mul_le_mul_of_nonneg_right hR' (poissonBandwidthRatio_nonneg W hN)
    _≤_ := one_add_radius_pow_four_mul_poissonBandwidthRatio_le_observationScale hN hT hSmall

def BulkGrowingWindowFamilyMatchingSquareRootGrid (μ : ∀ W L : ℕ,Measure (BandMatrix W L)) : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 →
    ∀ W L : ℕ→ℕ,(∀ n,1≤W n) → (∀ n,4≤L n) →
      Tendsto (fun n ↦ W n*L n) atTop atTop →
      Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
      ∃ H>0,∃ a>0,∀ᶠ n in atTop,∀ R>0,
        poissonObservationErrorScale (W n) (W n*L n) (2*R+1)≤a →
        ∀ z∈bulk δ,∀ k : ℕ,2*R<(k:ℝ) →
          ∀ (I : Type u) [Fintype I],∀ U : I→Set ℂ,
            (∀ i,MeasurableSet (U i)) → (∀ i,U i⊆planarRectangle (-R) R (-R) R) →
              let N := W n*L n
              let s := Real.sqrt ((N:ℝ)*bulkMeanDensityLimit (W n) z)
              FullPlanarWindowFamilyPoissonMatching (μ (W n) (L n)) s z U k (4*R/Real.sqrt (N:ℝ))
                (H*(volume.real (windowFrontierUnion (N:ℝ)⁻¹ U)+
                  poissonObservationErrorScale (W n) N (2*R+1)))

theorem bulkGrowingWindowFamilyMatchingSquareRootGrid_of_rate
    {μ : ∀ W L : ℕ,Measure (BandMatrix W L)} [∀ W L,IsProbabilityMeasure (μ W L)]
    (hRate : BulkGrowingWindowFamilyPoissonMatchingRate.{u} μ) :
    BulkGrowingWindowFamilyMatchingSquareRootGrid.{u} μ := by
  intro δ hδ hδ' W L hW hL hN hScale
  obtain ⟨H,hH,a,ha,hRate⟩ := hRate δ hδ hδ' W L hW hL hN hScale
  refine ⟨3*H,by positivity,min a 1,lt_min ha zero_lt_one,?_⟩
  have hLog : Tendsto (fun n ↦ Real.log ((W n*L n:ℕ):ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)
  filter_upwards [hRate,hN.eventually_ge_atTop 1,hLog.eventually_ge_atTop 1] with n hn hnN hLogN
  intro R hR hSmall z hz k hk I _ U hU hUR N s
  obtain ⟨m,hm,hmN,hSize,hMesh⟩ := exists_gridResolution_le_sqrt_size hnN
  have hθ := one_add_radius_mul_sqrt_size_inv_le_observationScale (hW n) hnN hLogN hR.le
    (hSmall.trans (min_le_right _ _))
  have hGrid : (1+R)*((m:ℝ)/(N:ℝ))≤2*poissonObservationErrorScale (W n) N (2*R+1) := by
    calc
      _≤(1+R)*(2*(Real.sqrt (N:ℝ))⁻¹) := mul_le_mul_of_nonneg_left hSize (by positivity)
      _=2*((1+R)*(Real.sqrt (N:ℝ))⁻¹) := by ring
      _≤_ := mul_le_mul_of_nonneg_left hθ (by norm_num)
  refine (hn R hR (hSmall.trans (min_le_left _ _)) z hz m hm hmN k hk I U hU hUR).mono ?_ ?_
  · simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hMesh (show 0≤4*R by positivity)
  · let V := volume.real (windowFrontierUnion (N:ℝ)⁻¹ U)
    let T := poissonObservationErrorScale (W n) N (2*R+1)
    change H*(V+(1+R)*((m:ℝ)/(N:ℝ))+T) ≤ 3*H*(V+T)
    calc
      _≤H*(V+2*T+T) := mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hGrid) le_rfl) hH.le
      _≤_ := by nlinarith only [mul_nonneg hH.le (show 0≤V from measureReal_nonneg)]

theorem eventually_growingWindowFamilyMatching_of_rate
    {μ : ∀ W L : ℕ,Measure (BandMatrix W L)} [∀ W L,IsProbabilityMeasure (μ W L)]
    (hRate : BulkGrowingWindowFamilyMatchingSquareRootGrid.{u} μ)
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1)
    (W L : ℕ→ℕ) (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (R : ℕ→ℝ) (hR : ∀ n,0<R n) (k : ℕ→ℕ) (hk : ∀ n,2*R n<(k n:ℝ))
    {I : ℕ→Type u} [∀ n,Fintype (I n)] (U : ∀ n,I n→Set ℂ)
    (hU : ∀ n i,MeasurableSet (U n i)) (hUR : ∀ n i,U n i⊆planarRectangle (-R n) (R n) (-R n) (R n))
    (hGrowth : Tendsto (fun n ↦ poissonObservationErrorScale (W n) (W n*L n) (2*R n+1)) atTop (𝓝 0))
    (hFrontier : Tendsto (fun n ↦ volume.real (windowFrontierUnion (((W n*L n:ℕ):ℝ)⁻¹) (U n))) atTop (𝓝 0))
    {r ε : ℝ} (hr : 0<r) (hε : 0<ε) :
    ∀ᶠ n in atTop, ∀ z∈bulk δ,
      let s := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) z)
      FullPlanarWindowFamilyPoissonMatching (μ (W n) (L n)) s z (U n) (k n) r ε := by
  obtain ⟨H,_,a,ha,hRate⟩ := hRate δ hδ hδ' W L hW hL hN hScale
  have hErr : Tendsto (fun n ↦ H*(volume.real (windowFrontierUnion (((W n*L n:ℕ):ℝ)⁻¹) (U n))+
    poissonObservationErrorScale (W n) (W n*L n) (2*R n+1))) atTop (𝓝 0) := by
    simpa only [add_zero,mul_zero] using (hFrontier.add hGrowth).const_mul H
  have hDisp : Tendsto (fun n ↦ 4*poissonObservationErrorScale (W n) (W n*L n) (2*R n+1)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hGrowth.const_mul 4
  have hLog : Tendsto (fun n ↦ Real.log ((W n*L n:ℕ):ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)
  filter_upwards [hRate,(tendsto_order.mp hGrowth).2 (min a 1) (lt_min ha zero_lt_one),
    (tendsto_order.mp hErr).2 ε hε,(tendsto_order.mp hDisp).2 r hr,hN.eventually_ge_atTop 1,
    hLog.eventually_ge_atTop 1] with n hn hSmall hErrN hDispN hnN hLogN
  intro z hz s
  refine (hn (R n) (hR n) (hSmall.le.trans (min_le_left _ _)) z hz (k n) (hk n) (I n)
    (U n) (hU n) (hUR n)).mono ?_ hErrN.le
  have hθ := one_add_radius_mul_sqrt_size_inv_le_observationScale (hW n) hnN hLogN (hR n).le
    (hSmall.le.trans (min_le_right _ _))
  calc
    _ = 4*(R n*(Real.sqrt (((W n*L n:ℕ):ℝ)))⁻¹) := by rw [div_eq_mul_inv,mul_assoc]
    _≤4*((1+R n)*(Real.sqrt (((W n*L n:ℕ):ℝ)))⁻¹) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by norm_num)
    _≤_ := (mul_le_mul_of_nonneg_left hθ (by norm_num)).trans hDispN.le

end NHBandPoisson
