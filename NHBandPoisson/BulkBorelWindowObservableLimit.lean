module

public import NHBandPoisson.BulkBorelWindowObservableRate
public import NHBandPoisson.PlanarRegularWindowApproximation
public import NHBandPoisson.WindowObservableSymmDiff

/-! The location-observable limit for all fixed bounded Borel windows,
including those whose frontiers have positive area. -/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal symmDiff

namespace NHBandPoisson

open FinitePlanarPoisson PlanarVagueMeasure

theorem ball_subset_planarSquare (R : ℝ) :
    ball (0:ℂ) R⊆planarRectangle (-R) R (-R) R := by
  intro z hz
  have hZ : ‖z‖<R := by simpa only [mem_ball,dist_zero_right] using hz
  exact mem_planarRectangle.mpr ⟨abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt hZ),
    abs_lt.mp ((Complex.abs_im_le_norm _).trans_lt hZ)⟩

def BulkBorelWindowObservableLimit (μ : ∀ W L : ℕ,Measure (BandMatrix W L)) : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 →
    ∀ W L : ℕ→ℕ,(∀ n,1≤W n) → (∀ n,4≤L n) →
      Tendsto (fun n ↦ W n*L n) atTop atTop →
      Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
      ∀ B : Set ℂ,MeasurableSet B → ∀ hBb : Bornology.IsBounded B,∀ K≥0,∀ ε>0,
        ∀ᶠ n in atTop,∀ z∈bulk δ,∀ (F : PlanarVagueMeasure→ℝ),
          Measurable F → (∀ p,F p∈Icc (0:ℝ) 1) → LocationLipschitz.{0} F K →
            let s := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) z)
            |(∫ A,F (scaledBandWindowConfiguration s z B A) ∂μ (W n) (L n))-
              (∫ p,F p ∂windowLaw B hBb)|<ε

set_option maxHeartbeats 1750000 in
theorem bulkBorelWindowObservableLimit_of_regularWindowRate
    {μ : ∀ W L : ℕ,Measure (BandMatrix W L)} [∀ W L,IsProbabilityMeasure (μ W L)]
    (hRegular : BulkRegularWindowObservableQuarterRootRate μ)
    (hMean : UnfoldedWindowMeanLimit μ bulkMeanDensityLimit) :
    BulkBorelWindowObservableLimit μ := by
  intro δ hδ hδ' W L hW hL hN hScale B hB hBb K hK ε hε
  obtain ⟨R,hR,hBR⟩ := hBb.subset_ball_lt 0 (0:ℂ)
  have hBQ := hBR.trans (ball_subset_planarSquare R)
  obtain ⟨D,hD,hDQ,hArea,P,hP,hPerimeter⟩ :=
    exists_regularPlanarWindowApproximation hB hBQ (show 0<ε/6 by positivity)
  have hDm : MeasurableSet D := hD.measurableSet
  have hDb : Bornology.IsBounded D := (planarSquare_isBounded R).subset hDQ
  have hSymm : B∆D⊆closedBall (0:ℂ) (2*R) :=
    symmDiff_subset_union.trans ((union_subset hBQ hDQ).trans planarSquare_subset_closedBall)
  obtain ⟨H,_,hRegular⟩ := hRegular δ R P hδ hδ' hR hP W L hW hL hN hScale
  have hRoot : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)^(1/4:ℝ)) atTop (𝓝 0) := by
    have h := ((Real.continuous_rpow_const (q:=1/4) (by positivity)).tendsto (0:ℝ)).comp hScale
    simpa only [Function.comp_def,Real.zero_rpow (by norm_num : (1/4:ℝ)≠0)] using h
  have hSmall : Tendsto (fun n ↦ H*(1+K)*poissonBandwidthRatio (W n) (W n*L n)^(1/4:ℝ))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using hRoot.const_mul (H*(1+K))
  filter_upwards [hRegular,(tendsto_order.mp hSmall).2 (ε/2) (by positivity),
    hMean δ hδ hδ' W L hW hL hN hScale (2*R) (ε/6) (by positivity) (by positivity)] with
    n hRate hErr hMeanN
  intro z hz F hF hBounds hLip s
  let μn := μ (W n) (L n)
  let a := ∫ A,F (scaledBandWindowConfiguration s z B A) ∂μn
  let b := ∫ A,F (scaledBandWindowConfiguration s z D A) ∂μn
  let c := ∫ p,F p ∂windowLaw D hDb
  let d := ∫ p,F p ∂windowLaw B hBb
  let m := ∫ A,(scaledBandWindowCount s z (B∆D) A:ℝ) ∂μn
  have hA : |a-b|≤m :=
    abs_integral_scaledBandWindowObservable_sub_le_expectedSymmDiff μn s z hB hDm hF hBounds
  have hM : |m-volume.real (B∆D)|<ε/6 :=
    hMeanN z hz _ (hB.symmDiff hDm) hSymm
  have hB' : |b-c|<ε/2 :=
    (hRate z hz D hDm hDb hDQ hPerimeter F hF hBounds K hK hLip).trans_lt hErr
  have hC : |c-d|≤volume.real (B∆D) := by
    rw [abs_sub_comm c d]
    exact abs_integral_windowLaw_sub_le_symmDiff hB hDm hBb hDb hF hBounds
  have h₁ := abs_sub_le a b d
  have h₂ := abs_sub_le b c d
  change |a-d|<ε
  linarith only [hA,(abs_lt.mp hM).2,hArea,hB',hC,h₁,h₂]

end NHBandPoisson
