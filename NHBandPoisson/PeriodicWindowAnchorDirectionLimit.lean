module

public import NHBandPoisson.MonotoneAtTopDiagonal
public import NHBandPoisson.PeriodicWindowAnchorDirectionVariation

/-! Uniform variation convergence for all bounded Borel windows inside
a fixed microscopic disk, using the exact finite base configuration. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

def radialSingletonWithin (R : ℝ) : Set (RadialFamilyMarks 1) :=
  {p | ‖(p 0).1‖ ≤ R}

theorem isClosed_radialSingletonWithin (R : ℝ) : IsClosed (radialSingletonWithin R) :=
  isClosed_le (continuous_norm.comp (continuous_fst.comp (continuous_apply (0 : Fin 1)))) continuous_const

theorem periodicWindowAnchorTailEvent_real_eq_singleton {W L : ℕ}
    [NeZero L] [NeZero (Fintype.card (Site W L))] (left : Bool) (s : ℝ) (z : ℂ) (k : ℕ) (R : ℝ) :
    (fullOrientedLineAnchorLaw W L).real (periodicWindowAnchorTailEvent left s z k R) =
      (periodicSampledRadialFamilyMarkLaw (fun _ : Fin 1 ↦ left) s z
        (fun _ ↦ rankIndexWithFallback (Fintype.card (Site W L)) k) : Measure (RadialFamilyMarks 1)).real
          (radialSingletonWithin R) := by
  let r := rankIndexWithFallback (Fintype.card (Site W L)) k
  let S := {A : BandMatrix W L | ‖(periodicNearestMarkedPoint false left s z A r.val).1‖ ≤ R}
  have hS : MeasurableSet S := measurableSet_le
    ((measurable_fst.comp (measurable_periodicNearestMarkedPoint false left s z r.val)).norm) measurable_const
  let F := periodicSampledRadialFamilyMarks (fun _ : Fin 1 ↦ left) s z (fun _ ↦ r)
  let select (_ : Fin 1) := periodicRadialRankLineIndex left s z r
  have hSelect : ∀ i, Measurable (select i) := fun _ ↦ measurable_periodicRadialRankLineIndex left s z r
  let μ := familyLineAnchorLaw (fun _ : Fin 1 ↦ left) select
  have hF : Measurable F := measurable_periodicSampledRadialFamilyMarks _ _ _ _
  change (fullOrientedLineAnchorLaw W L).real (Prod.fst ⁻¹' S) = (μ.map F).real (radialSingletonWithin R)
  rw [map_measureReal_apply hF (isClosed_radialSingletonWithin R).measurableSet]
  change (fullOrientedLineAnchorLaw W L).real (Prod.fst ⁻¹' S) = μ.real (Prod.fst ⁻¹' S)
  rw [← map_measureReal_apply measurable_fst hS, ← map_measureReal_apply measurable_fst hS,
    map_fst_fullOrientedLineAnchorLaw, map_fst_familyLineAnchorLaw _ hSelect]

theorem tendsto_zero_poissonRadialSingletonWithin (R : ℝ) :
    Tendsto (fun k : ℕ ↦ (poissonRadialFamilyMarkLaw (fun _ : Fin 1 ↦ k) : Measure (RadialFamilyMarks 1)).real
      (radialSingletonWithin R)) atTop (𝓝 0) := by
  let S k := (poissonRadialFamilyMarks (fun _ : Fin 1 ↦ k)) ⁻¹' radialSingletonWithin R
  have hM k : MeasurableSet (S k) :=
    (measurable_poissonRadialFamilyMarks _) (isClosed_radialSingletonWithin R).measurableSet
  have hMap k : (poissonRadialFamilyMarkLaw (fun _ : Fin 1 ↦ k) : Measure (RadialFamilyMarks 1)).real
      (radialSingletonWithin R) = MarkedPoissonSample.law.real (S k) := by
    change (MarkedPoissonSample.law.map (poissonRadialFamilyMarks (fun _ : Fin 1 ↦ k))).real _ = _
    exact map_measureReal_apply (measurable_poissonRadialFamilyMarks _) (isClosed_radialSingletonWithin R).measurableSet
  simp_rw [hMap]
  apply tendsto_measureReal_zero_of_ae_eventually_notMem MarkedPoissonSample.law hM
  obtain ⟨r, hr⟩ := exists_nat_gt R
  filter_upwards [ae_escapes_nearestMarkedSpectra] with x hx
  obtain ⟨N, hN⟩ := hx r
  filter_upwards [eventually_ge_atTop N] with k hk
  exact not_le.mpr (hr.trans (hN k hk))

def BulkPeriodicWindowAnchorDirectionVariation : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ, ∀ hW : (∀ n, 1 ≤ W n), ∀ hL : (∀ n, 4 ≤ L n),
    Tendsto (fun n ↦ W n * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0) →
    ∀ z : ℕ → ℂ, (∀ n, z n ∈ bulk δ) → ∀ (left : Bool) (R : ℝ),
      let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
      let : ∀ n, NeZero (Fintype.card (Site (W n) (L n))) :=
        fun n ↦ ⟨by rw [card_site]; exact (Nat.mul_pos (hW n) (NeZero.pos (L n))).ne'⟩
      let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
      ∀ ε > 0, ∀ᶠ n in atTop,
        ∀ B : Set ℂ, MeasurableSet B → B ⊆ closedBall (0 : ℂ) R →
          ∀ C : Set (RawAnchorDirectionProcess (W := W n)), MeasurableSet C →
            |(periodicWindowAnchorDirectionLaw (W := W n) (L := L n) left (s n) (z n) B).toMeasure.real C -
              (periodicIndependentWindowAnchorDirectionLaw (W := W n) (L := L n) left (s n) (z n) B).toMeasure.real C| < ε

set_option maxHeartbeats 1100000 in
theorem bulkPeriodicWindowAnchorDirectionVariation_of_markLaw
    (hWeak : BulkPeriodicSampledRadialFamilyMarkLaw) :
    BulkPeriodicWindowAnchorDirectionVariation := by
  intro δ hδ hδ' W L hW hL hN hScale z hz left R
  intro _ _ s ε hε
  obtain ⟨k, hk⟩ := ((tendsto_zero_poissonRadialSingletonWithin R).eventually
    (gt_mem_nhds (show 0 < ε / 4 by positivity))).exists
  have hK : ∀ᶠ n in atTop, k < Fintype.card (Site (W n) (L n)) := by
    simpa only [card_site, Nat.succ_le_iff] using hN.eventually_ge_atTop (k + 1)
  let r (m : ℕ) n (i : Fin m) := rankIndexWithFallback (Fintype.card (Site (W n) (L n))) i.val
  let r₁ n (_ : Fin 1) := rankIndexWithFallback (Fintype.card (Site (W n) (L n))) k
  have hr : ∀ᶠ n in atTop, ∀ i : Fin k, (r k n i).val = i.val :=
    hK.mono fun _ hn i ↦ rankIndexWithFallback_val_eq (i.isLt.trans hn)
  have hr₁ : ∀ᶠ n in atTop, ∀ i : Fin 1, (r₁ n i).val = k :=
    hK.mono fun _ hn _ ↦ rankIndexWithFallback_val_eq hn
  have hSingleton := hWeak δ hδ hδ' W L hW hL hN hScale z hz 1 (fun _ ↦ k) r₁ hr₁ (fun _ ↦ left)
  have hPrefix := hWeak δ hδ hδ' W L hW hL hN hScale z hz k Fin.val (r k) hr (fun _ ↦ left)
  let E := radialSingletonWithin R
  have hClosed : IsClosed E := isClosed_radialSingletonWithin R
  let Q := poissonRadialFamilyMarkLaw (fun _ : Fin 1 ↦ k)
  have hLimsup := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hSingleton hClosed
  have hNano : 0 < ε / 4 := by positivity
  have hEval : (Q : Measure (RadialFamilyMarks 1)) E < ENNReal.ofReal (ε / 4) := by
    rw [← ofReal_measureReal (measure_ne_top (Q : Measure (RadialFamilyMarks 1)) E)]
    exact (ENNReal.ofReal_lt_ofReal_iff hNano).mpr hk
  have hTail : ∀ᶠ n in atTop, (fullOrientedLineAnchorLaw (W n) (L n)).real
      (periodicWindowAnchorTailEvent left (s n) (z n) k R) < ε / 4 := by
    filter_upwards [eventually_lt_of_limsup_lt (hLimsup.trans_lt hEval)] with n hn
    rw [periodicWindowAnchorTailEvent_real_eq_singleton]
    exact ((ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hn).trans_eq
      (ENNReal.toReal_ofReal hNano.le)
  have hCollision := tendsto_zero_radialFamilyLocationCollision_of_weak Fin.val_injective hPrefix
  filter_upwards [hK, hTail, hCollision.eventually (gt_mem_nhds (show 0 < ε / 2 by positivity))]
    with n hn hT hC
  intro B hB hBR C hCM
  exact (abs_periodicWindowAnchorDirectionLaw_sub_independent_le (hW n) (hL n)
    left (s n) (z n) hB hBR hn hCM).trans_lt (by linarith)


def BulkPeriodicGrowingWindowAnchorDirectionVariation : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ, ∀ hW : (∀ n, 1 ≤ W n), ∀ hL : (∀ n, 4 ≤ L n),
    Tendsto (fun n ↦ W n * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0) →
    ∀ z : ℕ → ℂ, (∀ n, z n ∈ bulk δ) → ∀ left : Bool,
      let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
      let : ∀ n, NeZero (Fintype.card (Site (W n) (L n))) :=
        fun n ↦ ⟨by rw [card_site]; exact (Nat.mul_pos (hW n) (NeZero.pos (L n))).ne'⟩
      let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
      ∃ d : ℕ → ℕ, Monotone d ∧ Tendsto d atTop atTop ∧ ∀ ε > 0, ∀ᶠ n in atTop,
        ∀ B : Set ℂ, MeasurableSet B → B ⊆ closedBall (0 : ℂ) (d n : ℝ) →
          ∀ C : Set (RawAnchorDirectionProcess (W := W n)), MeasurableSet C →
            |(periodicWindowAnchorDirectionLaw (W := W n) (L := L n) left (s n) (z n) B).toMeasure.real C -
              (periodicIndependentWindowAnchorDirectionLaw (W := W n) (L := L n) left (s n) (z n) B).toMeasure.real C| < ε

theorem bulkPeriodicGrowingWindowAnchorDirectionVariation_of_fixed
    (hFixed : BulkPeriodicWindowAnchorDirectionVariation) : BulkPeriodicGrowingWindowAnchorDirectionVariation := by
  intro δ hδ hδ' W L hW hL hN hScale z hz left
  intro _ _ s
  let e (k : ℕ) := (1 / 2 : ℝ) ^ k
  let P (k n : ℕ) := ∀ B : Set ℂ, MeasurableSet B → B ⊆ closedBall (0 : ℂ) (k : ℝ) →
    ∀ C : Set (RawAnchorDirectionProcess (W := W n)), MeasurableSet C →
      |(periodicWindowAnchorDirectionLaw (W := W n) (L := L n) left (s n) (z n) B).toMeasure.real C -
        (periodicIndependentWindowAnchorDirectionLaw (W := W n) (L := L n) left (s n) (z n) B).toMeasure.real C| < e k
  have hP k : ∀ᶠ n in atTop, P k n :=
    hFixed δ hδ hδ' W L hW hL hN hScale z hz left (k : ℝ) (e k) (by dsimp [e]; positivity)
  obtain ⟨d, hMono, hD, hGood⟩ := exists_monotone_atTop_diagonal hP
  refine ⟨d, hMono, hD, fun ε hε ↦ ?_⟩
  have he : Tendsto (e ∘ d) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num)).comp hD
  filter_upwards [hGood, he.eventually (gt_mem_nhds hε)] with n hn hSmall
  intro B hB hBR C hC
  exact (hn B hB hBR C hC).trans hSmall

end NHBandPoisson
