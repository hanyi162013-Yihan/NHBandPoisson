module

public import NHBandPoisson.BulkJointNearestPairGapAtSeparation
public import NHBandPoisson.PoissonThirdRadialNear
public import NHBandPoisson.CoupledEventMassUpperBound
public import Mathlib.Order.Interval.Set.Nat

/-! At fixed unfolded separation a third nearby candidate, or a tie
for the closest endpoint eigenvalue, has asymptotically small mass. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

def bandSegmentRadialRank {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℝ) (v b : Bool)
    (k : ℕ) (A : BandMatrix W L) : ℂ :=
  rankedUnfoldedBandSpectrum s (z + (if b then (r : ℂ) else 0)/(s : ℂ)) (cutPairView A v) k

theorem measurable_bandSegmentRadialRank {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℝ) (v b : Bool) (k : ℕ) :
    Measurable (bandSegmentRadialRank (W := W) (L := L) s z r v b k) :=
  ((measurable_pi_apply k).comp (measurable_rankedUnfoldedBandSpectrum s _)).comp (measurable_cutPairView W L v)

def bandSegmentBadEvent {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℝ) : Set (BandMatrix W L) :=
  {A | ∃ v : Bool,
    ‖bandSegmentRadialRank s z r v false 2 A‖ ≤ ‖bandSegmentRadialRank s z r v false 0 A‖+2*r ∨
      ∃ b : Bool, ‖bandSegmentRadialRank s z r v b 1 A‖ ≤ ‖bandSegmentRadialRank s z r v b 0 A‖}

theorem measurableSet_bandSegmentBadEvent {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℝ) :
    MeasurableSet (bandSegmentBadEvent (W := W) (L := L) s z r) := by
  let h v b k := (measurable_bandSegmentRadialRank (W := W) (L := L) s z r v b k).norm
  have hEq : bandSegmentBadEvent (W := W) (L := L) s z r =
      ⋃ v : Bool, {A | ‖bandSegmentRadialRank s z r v false 2 A‖ ≤
        ‖bandSegmentRadialRank s z r v false 0 A‖+2*r} ∪
        ⋃ b : Bool, {A | ‖bandSegmentRadialRank s z r v b 1 A‖ ≤ ‖bandSegmentRadialRank s z r v b 0 A‖} := by
    ext A
    simp only [bandSegmentBadEvent, mem_setOf_eq, mem_iUnion, mem_union]
  rw [hEq]
  exact MeasurableSet.iUnion fun v ↦
    (measurableSet_le (h v false 2) ((h v false 0).add_const (2*r))).union
      (MeasurableSet.iUnion fun b ↦ measurableSet_le (h v b 1) (h v b 0))

private theorem translatedRadialSpectralPoint_zero {x : PlanarPoissonSample.State}
    (hMono : StrictMono (fun k ↦ ‖PlanarPoissonSample.radialSpectralPoint x k‖))
    (hT : Tendsto (fun k ↦ dist (PlanarPoissonSample.radialSpectralPoint x k) 0) atTop atTop)
    (k : ℕ) :
    PlanarPoissonSample.translatedRadialSpectralPoint 0 x k = PlanarPoissonSample.radialSpectralPoint x k := by
  let f (j : ℕ) := dist (PlanarPoissonSample.radialSpectralPoint x j) 0
  have hf : StrictMono f := by
    simpa only [f, dist_zero_right] using hMono
  have hR : escapingSequenceRank f k = k := by
    rw [escapingSequenceRank, show {j | f j < f k} = Iio k by ext j; exact hf.lt_iff_lt,
      ncard_Iio_nat]
  have hEq := (escapingSequenceRank_injective hT hf.injective)
    ((escapingSequenceRank_rankLabel hT hf.injective k).trans hR.symm)
  change PlanarPoissonSample.radialSpectralPoint x (escapingSequenceRankLabel f k) - 0 = _
  rw [hEq, sub_zero]

set_option maxHeartbeats 22000000 in
theorem eventually_real_bandSegmentBadEvent_le
    (hCoupling : BulkMovingClusteredRingOpenRankCoincidenceCoupling.{0})
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ) {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) :
    let s n := Real.sqrt (((W n*L n : ℕ) : ℝ)*bulkMeanDensityLimit (W n) (z n))
    ∀ᶠ n in atTop, (matrixLaw (W n) (L n)).real (bandSegmentBadEvent (s n) (z n) r)
      < (160*Real.pi^2+1)*r^2 := by
  intro s
  let a (_ : ℕ) (_ : Unit) := (0 : ℂ)
  let R (_ : ℕ) := (0 : ℝ)
  let d (_ : Unit) (j : Bool) : ℂ := if j then (r : ℂ) else 0
  let e (_ : ℕ) := d
  have hR (n : ℕ) : 0 ≤ R n := le_rfl
  have hA (n : ℕ) (c : Unit) : ‖a n c‖ ≤ R n := by simp [a, R]
  have hGrowth : Tendsto (fun n ↦ poissonObservationErrorScale (W n) (W n*L n) (2*R n+1)) atTop (𝓝 0) := by
    simpa [poissonObservationErrorScale, R] using hScale.sqrt.sqrt.const_mul (((1+1 : ℝ)^2)*Real.sqrt (1+1))
  have hSep (c c' : Unit) (h : c ≠ c') : Tendsto (fun n ↦ dist (a n c) (a n c')) atTop atTop :=
    (h (Subsingleton.elim _ _)).elim
  have he (c : Unit) (i : Bool) : Tendsto (fun n ↦ e n c i) atTop (𝓝 (d c i)) := tendsto_const_nhds
  obtain ⟨P, hTarget, hSource, _, hAS⟩ := hCoupling δ hδ hδ' W L hW hL hN hScale
    Unit a R hR hA hGrowth hSep z hz Bool d e he (fun _ _ ↦ ∅) (fun _ _ ↦ MeasurableSet.empty)
    (fun _ _ ↦ Bornology.isBounded_empty) (fun _ _ ↦ ∅) (fun _ _ ↦ MeasurableSet.empty)
  let Ω := ((Unit → PlanarPoissonSample.State) × ℝ) × (∀ n, BandMatrix (W n) (L n))
  let π n (p : Ω) := p.2 n
  let τ (p : Ω) := p.1.1 ()
  let μ n := matrixLaw (W n) (L n)
  let ν := PlanarPoissonSample.law
  have hπ n : MeasurePreserving (π n) P (μ n) := ⟨(measurable_pi_apply n).comp measurable_snd, hSource n⟩
  have hτ : MeasurePreserving τ P ν :=
    (MeasurePreserving.mk (measurable_pi_apply () ) (map_independentPlanarPoissonSampleLaw_eval ())).comp
      ⟨measurable_fst.comp measurable_fst, hTarget⟩
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hτ.aemeasurable).mp (hτ.map_eq.symm ▸ inferInstance)
  let E n := bandSegmentBadEvent (W := W n) (L := L n) (s n) (z n) r
  let D := PlanarPoissonSample.thirdRadialNearEvent r
  have hMP := hτ.quasiMeasurePreserving
  have hImp : ∀ᵐ p ∂P, ∀ᶠ n in atTop, π n p ∈ E n → τ p ∈ D := by
    filter_upwards [hAS, hMP.ae PlanarPoissonSample.ae_radialLabel_strictMono_and_range,
      hMP.ae (PlanarPoissonSample.ae_tendsto_radialSpectralPoint_dist_atTop 0),
      hMP.ae (PlanarPoissonSample.ae_translatedRadialSpectralPoint_order_and_atoms (r : ℂ))]
      with p hp hOrd hT₀ hOrder
    by_cases hD : τ p ∈ D
    · exact Eventually.of_forall fun _ _ ↦ hD
    · have hRank (v b : Bool) (k : ℕ) :
          Tendsto (fun n ↦ ‖bandSegmentRadialRank (s n) (z n) r v b k (π n p)‖) atTop
            (𝓝 ‖PlanarPoissonSample.translatedRadialSpectralPoint (d () b) (τ p) k‖) := by
        have h := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (hp v false).2.1 ((), b)) k).norm
        simpa [bandSegmentRadialRank, d, e, a, s, π, τ] using h
      have hRank₀ (v : Bool) (k : ℕ) :
          Tendsto (fun n ↦ ‖bandSegmentRadialRank (s n) (z n) r v false k (π n p)‖) atTop
            (𝓝 ‖PlanarPoissonSample.radialSpectralPoint (τ p) k‖) := by
        simpa only [d, Bool.false_eq_true, ite_false, translatedRadialSpectralPoint_zero hOrd.1 hT₀]
          using hRank v false k
      have hFar : ‖PlanarPoissonSample.radialSpectralPoint (τ p) 0‖+2*r <
          ‖PlanarPoissonSample.radialSpectralPoint (τ p) 2‖ := lt_of_not_ge hD
      have hGood (v : Bool) : ∀ᶠ n in atTop,
          ‖bandSegmentRadialRank (s n) (z n) r v false 0 (π n p)‖+2*r <
            ‖bandSegmentRadialRank (s n) (z n) r v false 2 (π n p)‖ ∧
          ∀ b : Bool, ‖bandSegmentRadialRank (s n) (z n) r v b 0 (π n p)‖ <
            ‖bandSegmentRadialRank (s n) (z n) r v b 1 (π n p)‖ := by
        have hEnd : ∀ᶠ n in atTop, ∀ b : Bool,
            ‖bandSegmentRadialRank (s n) (z n) r v b 0 (π n p)‖ <
              ‖bandSegmentRadialRank (s n) (z n) r v b 1 (π n p)‖ := by
          apply eventually_all.mpr
          intro b
          cases b
          · exact (hRank₀ v 0).eventually_lt (hRank₀ v 1) (hOrd.1 (by decide))
          · exact (hRank v true 0).eventually_lt (hRank v true 1) (hOrder.1 (by decide))
        exact (((hRank₀ v 0).add_const (2*r)).eventually_lt (hRank₀ v 2) hFar).and hEnd
      filter_upwards [eventually_all.mpr hGood] with n hn hBad
      obtain ⟨v, hv | ⟨b,hb⟩⟩ := hBad
      · exact ((hn v).1.not_ge hv).elim
      · exact (((hn v).2 b).not_ge hb).elim
  have hBound : ν.real D < (160*Real.pi^2+1)*r^2 := by
    have h := PlanarPoissonSample.real_thirdRadialNearEvent_le hr.le hr₁
    have hPos : 0 < r^2 := by positivity
    change PlanarPoissonSample.law.real (PlanarPoissonSample.thirdRadialNearEvent r) < _
    nlinarith only [h,hPos]
  exact eventually_measureReal_lt_of_coupled_eventually_mem_imp P μ ν hπ hτ
    (fun _ ↦ measurableSet_bandSegmentBadEvent _ _ _) (PlanarPoissonSample.measurableSet_thirdRadialNearEvent r)
    hImp hBound

end NHBandPoisson
