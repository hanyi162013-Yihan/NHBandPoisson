module

public import NHBandPoisson.PeriodicNearbySampledAnchorLaw
public import NHBandPoisson.PeriodicSampledAnchorAffine
public import NHBandPoisson.ObservationLawFromCoupling

/-! Converging unfolded offsets can use either the common
unfolding or the density evaluated at each moving center. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Metric
open scoped Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

theorem tendsto_sampledAnchorProfileObservation_of_movingUnfolding {W L : ℕ → ℕ}
    [∀ n, NeZero (L n)]
    (s t : ℕ → ℝ) (z a : ℕ → ℂ) (p : ∀ n, FullAnchorInput (W n) (L n))
    (hS : ∀ n, s n ≠ 0) {r : ℕ → ℝ} {a₀ : ℂ} (hA : Tendsto a atTop (𝓝 a₀))
    (hR : Tendsto r atTop (𝓝 1)) (hEq : ∀ n, r n * s n = t n)
    {q : SampledAnchorProfileObservation}
    (hP : Tendsto (fun n ↦ periodicSampledAnchorProfileObservation (s n) (z n) (p n)) atTop (𝓝 q)) :
    Tendsto (fun n ↦ periodicSampledAnchorProfileObservation (t n) (z n + a n / (s n : ℂ)) (p n)) atTop
      (𝓝 (translateSampledAnchorProfileObservation a₀ q)) := by
  let R (n : ℕ) : {x : ℝ // 0 < x} :=
    if h : 0 < r n then ⟨r n, h⟩ else ⟨1, zero_lt_one⟩
  let R₀ : {x : ℝ // 0 < x} := ⟨1, zero_lt_one⟩
  have hPos : ∀ᶠ n in atTop, 0 < r n := (tendsto_order.mp hR).1 0 zero_lt_one
  have hVal : (fun n ↦ (R n).val) =ᶠ[atTop] r := hPos.mono fun n hn ↦ by simp [R, hn]
  have hRT : Tendsto R atTop (𝓝 R₀) :=
    tendsto_subtype_rng.mpr (hR.congr' hVal.symm)
  have h := tendsto_affineSampledAnchorProfileObservation (hRT.prodMk_nhds hA) hP
  rw [show R₀ = ⟨1, zero_lt_one⟩ from rfl, affineSampledAnchorProfileObservation_one] at h
  refine h.congr' ?_
  filter_upwards [hVal] with n hn
  rw [← periodicSampledAnchorProfileObservation_rescale_recenter _ (hS n), show (R n).val = r n from hn, hEq n]

theorem tendsto_bulkUnfoldingRatio_of_convergent_offset
    (hLower : ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ c > 0, ∀ W : ℕ, 1 ≤ W →
      ∀ z ∈ bulk δ, c ≤ bulkMeanDensityLimit W z)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) (W L : ℕ → ℕ)
    (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n) (hN : Tendsto (fun n ↦ W n * L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0))
    (z a : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ) {a₀ : ℂ} (ha : Tendsto a atTop (𝓝 a₀)) :
    let N (n : ℕ) : ℝ := ((W n * L n : ℕ) : ℝ)
    let ν n := bulkMeanDensityLimit (W n) (z n)
    let s n := Real.sqrt (N n * ν n)
    let v n := z n + a n / (s n : ℂ)
    let ν' n := bulkMeanDensityLimit (W n) (v n)
    let r n := Real.sqrt (ν' n / ν n)
    Tendsto r atTop (𝓝 1) ∧ ∀ n, r n * s n = Real.sqrt (N n * ν' n) := by
  obtain ⟨R, hR, hBound⟩ := ha.isCompact_insert_range.isBounded.subset_ball_lt 1 (0 : ℂ)
  have hA n : ‖a n‖ ≤ R := by
    have h : ‖a n‖ < R := by
      simpa only [mem_ball, dist_zero_right] using hBound (mem_insert_of_mem a₀ (mem_range_self n))
    exact h.le
  have hSqrt := (Real.continuous_sqrt.tendsto 0).comp hScale
  rw [Real.sqrt_zero] at hSqrt
  have hRoot := (Real.continuous_sqrt.tendsto 0).comp hSqrt
  rw [Real.sqrt_zero] at hRoot
  have hGrowth : Tendsto (fun n ↦ poissonObservationErrorScale (W n) (W n * L n) R) atTop (𝓝 0) := by
    simpa only [poissonObservationErrorScale, Function.comp_apply, mul_zero] using
      hRoot.const_mul ((1 + R) ^ 2 * Real.sqrt (1 + R))
  exact tendsto_bulkUnfoldingRatio_of_growingWindow hLower hδ hδ' W L hW hL hN
    (fun _ ↦ R) (fun _ ↦ hR.le) hGrowth z a hz hA

universe u

def movingPeriodicSampledAnchorObservation {I : Type u} {W L : ℕ} [NeZero L]
    (s : ℝ) (z : ℂ) (a : I → ℂ) (t : I → ℝ) (p : FullAnchorInput W L) : NearbySampledAnchorObservation I :=
  fun i ↦ periodicSampledAnchorProfileObservation (t i) (z + a i / (s : ℂ)) p

theorem measurable_movingPeriodicSampledAnchorObservation {I : Type u} {W L : ℕ} [NeZero L]
    (s : ℝ) (z : ℂ) (a : I → ℂ) (t : I → ℝ) :
    Measurable (movingPeriodicSampledAnchorObservation (W := W) (L := L) s z a t) :=
  Measurable.of_eval fun i ↦ measurable_periodicSampledAnchorProfileObservation (t i) (z + a i / (s : ℂ))

def BulkPeriodicMovingSampledAnchorCoupling : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ,
    (∀ n, 1 ≤ W n) → ∀ hL : (∀ n, 4 ≤ L n), Tendsto (fun n ↦ W n * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0) →
    ∀ (z : ℕ → ℂ), (∀ n, z n ∈ bulk δ) → ∀ (I : Type u) (a : ℕ → I → ℂ) (a₀ : I → ℂ),
      (∀ i, Tendsto (fun n ↦ a n i) atTop (𝓝 (a₀ i))) →
      let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
      let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
      let t n i := Real.sqrt (((W n * L n : ℕ) : ℝ) *
        bulkMeanDensityLimit (W n) (z n + a n i / (s n : ℂ)))
      ∃ P : Measure (FullAnchorCouplingSpace W L),
        P.map (fun p ↦ p.1.1) = MarkedPoissonSample.law ∧
          (∀ n, P.map (fun p ↦ p.2 n) = fullOrientedLineAnchorLaw (W n) (L n)) ∧
          ∀ᵐ p ∂P, Tendsto (fun n ↦ movingPeriodicSampledAnchorObservation (s n) (z n) (a n) (fun _ ↦ s n) (p.2 n))
            atTop (𝓝 (nearbyPoissonSampledAnchorObservation a₀ p.1.1)) ∧
            Tendsto (fun n ↦ movingPeriodicSampledAnchorObservation (s n) (z n) (a n) (t n) (p.2 n))
              atTop (𝓝 (nearbyPoissonSampledAnchorObservation a₀ p.1.1))

theorem bulkPeriodicMovingSampledAnchorCoupling_of_joint
    (hCoupling : BulkPeriodicSampledAnchorProfileJointCoupling)
    (hLower : ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ c > 0, ∀ W : ℕ, 1 ≤ W →
      ∀ z ∈ bulk δ, c ≤ bulkMeanDensityLimit W z) :
    BulkPeriodicMovingSampledAnchorCoupling.{u} := by
  intro δ hδ hδ' W L hW hL hN hScale z hz I a a₀ ha
  let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
  let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
  let t n i := Real.sqrt (((W n * L n : ℕ) : ℝ) *
    bulkMeanDensityLimit (W n) (z n + a n i / (s n : ℂ)))
  obtain ⟨c, hc, hBound⟩ := hLower δ hδ hδ'
  have hS n : s n ≠ 0 := by
    have hSize : 0 < (((W n * L n : ℕ) : ℝ)) := by
      exact_mod_cast Nat.mul_pos (hW n) ((by decide : 0 < 4).trans_le (hL n))
    exact (Real.sqrt_pos_of_pos (mul_pos hSize (hc.trans_le (hBound (W n) (hW n) (z n) (hz n))))).ne'
  obtain ⟨P, hTarget, hFull, hAS⟩ := hCoupling δ hδ hδ' W L hW hL hN hScale z hz
  refine ⟨P, hTarget, hFull, ?_⟩
  filter_upwards [hAS] with p hp
  constructor
  · apply tendsto_pi_nhds.mpr
    intro i
    exact tendsto_sampledAnchorProfileObservation_of_movingUnfolding s s z (fun n ↦ a n i) p.2 hS (ha i)
      (r := fun _ ↦ 1) tendsto_const_nhds (fun _ ↦ one_mul _) hp.snd_nhds
  · apply tendsto_pi_nhds.mpr
    intro i
    have h := tendsto_bulkUnfoldingRatio_of_convergent_offset hLower hδ hδ' W L hW hL hN hScale z
      (fun n ↦ a n i) hz (ha i)
    exact tendsto_sampledAnchorProfileObservation_of_movingUnfolding s (fun n ↦ t n i) z (fun n ↦ a n i) p.2
      hS (ha i) h.1 h.2 hp.snd_nhds

abbrev NearbySampledAnchorJointObservation (I : Type u) :=
  NearbySampledAnchorObservation I × NearbySampledAnchorObservation I

instance (I : Type u) [Countable I] : BorelSpace (NearbySampledAnchorJointObservation I) := by
  have : SecondCountableTopology (NearbySampledAnchorObservation I) := inferInstance
  infer_instance

def pairedMovingPeriodicSampledAnchorObservation {I : Type u} {W L : ℕ} [NeZero L]
    (s : ℝ) (z : ℂ) (a : I → ℂ) (t : I → ℝ) (p : FullAnchorInput W L) : NearbySampledAnchorJointObservation I :=
  (movingPeriodicSampledAnchorObservation s z a (fun _ ↦ s) p, movingPeriodicSampledAnchorObservation s z a t p)

theorem measurable_pairedMovingPeriodicSampledAnchorObservation {I : Type u} {W L : ℕ} [NeZero L]
    (s : ℝ) (z : ℂ) (a : I → ℂ) (t : I → ℝ) :
    Measurable (pairedMovingPeriodicSampledAnchorObservation (W := W) (L := L) s z a t) :=
  (measurable_movingPeriodicSampledAnchorObservation s z a (fun _ ↦ s)).prodMk
    (measurable_movingPeriodicSampledAnchorObservation s z a t)

def pairedNearbyPoissonSampledAnchorObservation {I : Type u} (a : I → ℂ) (x : MarkedPoissonSample.State) :
    NearbySampledAnchorJointObservation I :=
  (nearbyPoissonSampledAnchorObservation a x, nearbyPoissonSampledAnchorObservation a x)

theorem continuous_pairedNearbyPoissonSampledAnchorObservation {I : Type u} (a : I → ℂ) :
    Continuous (pairedNearbyPoissonSampledAnchorObservation a) :=
  (continuous_nearbyPoissonSampledAnchorObservation a).prodMk (continuous_nearbyPoissonSampledAnchorObservation a)

def BulkPeriodicMovingSampledAnchorLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ,
    (∀ n, 1 ≤ W n) → ∀ hL : (∀ n, 4 ≤ L n), Tendsto (fun n ↦ W n * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0) →
    ∀ (z : ℕ → ℂ), (∀ n, z n ∈ bulk δ) → ∀ (I : Type u) [Countable I] (a : ℕ → I → ℂ) (a₀ : I → ℂ),
      (∀ i, Tendsto (fun n ↦ a n i) atTop (𝓝 (a₀ i))) →
      let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
      let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
      let t n i := Real.sqrt (((W n * L n : ℕ) : ℝ) *
        bulkMeanDensityLimit (W n) (z n + a n i / (s n : ℂ)))
      Tendsto (fun n ↦ observationLaw (fullOrientedLineAnchorLaw (W n) (L n))
        (measurable_pairedMovingPeriodicSampledAnchorObservation (s n) (z n) (a n) (t n))) atTop
        (𝓝 (observationLaw MarkedPoissonSample.law (continuous_pairedNearbyPoissonSampledAnchorObservation a₀).measurable))

theorem bulkPeriodicMovingSampledAnchorLaw_of_coupling (hCoupling : BulkPeriodicMovingSampledAnchorCoupling.{u}) :
    BulkPeriodicMovingSampledAnchorLaw.{u} := by
  intro δ hδ hδ' W L hW hL hN hScale z hz I _ a a₀ ha
  let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
  let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
  let t n i := Real.sqrt (((W n * L n : ℕ) : ℝ) *
    bulkMeanDensityLimit (W n) (z n + a n i / (s n : ℂ)))
  obtain ⟨P, hTarget, hFull, hAS⟩ := hCoupling δ hδ hδ' W L hW hL hN hScale z hz I a a₀ ha
  let τ (p : FullAnchorCouplingSpace W L) := p.1.1
  let π n (p : FullAnchorCouplingSpace W L) := p.2 n
  let μ n := fullOrientedLineAnchorLaw (W n) (L n)
  let ν := MarkedPoissonSample.law
  have hτ : MeasurePreserving τ P ν := ⟨measurable_fst.comp measurable_fst, hTarget⟩
  have hπ n : MeasurePreserving (π n) P (μ n) := ⟨(measurable_pi_apply n).comp measurable_snd, hFull n⟩
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hτ.measurable.aemeasurable).mp (hTarget.symm ▸ inferInstance)
  exact tendsto_observationLaw_of_measurePreserving_coupling P μ ν hπ hτ
    (fun n ↦ measurable_pairedMovingPeriodicSampledAnchorObservation (s n) (z n) (a n) (t n))
    (continuous_pairedNearbyPoissonSampledAnchorObservation a₀).measurable
    (hAS.mono fun _ hp ↦ hp.1.prodMk_nhds hp.2)

end NHBandPoisson
