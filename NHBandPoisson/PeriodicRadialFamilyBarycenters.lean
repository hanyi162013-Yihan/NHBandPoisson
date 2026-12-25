module

public import NHBandPoisson.PeriodicRadialRankAnchor
public import NHBandPoisson.PeriodicNearestMarkedCoupling
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! A finite list of radial ranks gives a joint array of eigenvalues
and barycenters, and the eigenvalues are tight in the unfolded plane. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson

abbrev RadialFamilyMarks (k : ℕ) := Fin k → ℂ × ℝ

instance (k : ℕ) : BorelSpace (RadialFamilyMarks k) := by infer_instance

def periodicRadialFamilyBarycenters {W L k : ℕ} (left : Fin k → Bool) (s : ℝ) (z : ℂ)
    (r : Fin k → Fin (Fintype.card (Site W L))) (A : BandMatrix W L) : RadialFamilyMarks k :=
  fun i ↦ periodicNearestMarkedPoint false (left i) s z A (r i).val

theorem measurable_periodicRadialFamilyBarycenters {W L k : ℕ} (left : Fin k → Bool) (s : ℝ) (z : ℂ)
    (r : Fin k → Fin (Fintype.card (Site W L))) : Measurable (periodicRadialFamilyBarycenters left s z r) :=
  Measurable.of_eval fun i ↦ measurable_periodicNearestMarkedPoint false (left i) s z (r i).val

theorem periodicNearestBarycenterPoint_eq_selectedIndex {W L : ℕ} (left : Bool) (s : ℝ) (z : ℂ)
    (r : Fin (Fintype.card (Site W L))) (A : BandMatrix W L) :
    periodicNearestMarkedPoint false left s z A r.val =
      periodicLocationPoints false left s z A (periodicRadialRankLineIndex left s z r A) := by
  rw [periodicNearestMarkedPoint, nearestFiniteMarkedPoint,
    finiteRankedReadout_eq _ _ (finiteTieRank_periodicRadialRankLineIndex left s z r A)]

def poissonRadialFamilyMarks {k : ℕ} (q : Fin k → ℕ) (x : MarkedPoissonSample.State) : RadialFamilyMarks k :=
  fun i ↦ MarkedPoissonSample.nearestMarkedPoint x (q i)

theorem measurable_poissonRadialFamilyMarks {k : ℕ} (q : Fin k → ℕ) : Measurable (poissonRadialFamilyMarks q) :=
  Measurable.of_eval fun i ↦ MarkedPoissonSample.measurable_nearestMarkedPoint (q i)

def poissonRadialFamilyMarkLaw {k : ℕ} (q : Fin k → ℕ) : ProbabilityMeasure (RadialFamilyMarks k) :=
  observationLaw MarkedPoissonSample.law (measurable_poissonRadialFamilyMarks q)

theorem tendsto_periodicRadialFamilyBarycenterLaw (hWeak : BulkPeriodicNearestMarkedLaw)
    (δ : ℝ) (hδ : 0 < δ) (hδ' : δ < 1) (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n * L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ) {k : ℕ} (q : Fin k → ℕ)
    (r : ∀ n, Fin k → Fin (Fintype.card (Site (W n) (L n))))
    (hr : ∀ᶠ n in atTop, ∀ i, (r n i).val = q i) (left : Fin k → Bool) :
    let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
    Tendsto (fun n ↦ observationLaw (matrixLaw (W n) (L n))
      (measurable_periodicRadialFamilyBarycenters left (s n) (z n) (r n))) atTop
      (𝓝 (poissonRadialFamilyMarkLaw q)) := by
  intro s
  let G (f : OrderedMarkedPoints) : RadialFamilyMarks k := fun i ↦ f (q i) false (left i)
  have hG : Continuous G := continuous_pi fun i ↦
    (continuous_apply (left i)).comp ((continuous_apply false).comp (continuous_apply (q i)))
  let F n := periodicOrderedMarkedPoints (W := W n) (L := L n) (s n) (z n)
  have hF n : Measurable (F n) := measurable_periodicOrderedMarkedPoints (s n) (z n)
  have hT := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (hWeak δ hδ hδ' W L hW hL hN hScale z hz) hG
  have hTarget : (observationLaw MarkedPoissonSample.law measurable_poissonOrderedMarkedPoints).map G =
      poissonRadialFamilyMarkLaw q := by
    apply ProbabilityMeasure.toMeasure_injective
    change (MarkedPoissonSample.law.map poissonOrderedMarkedPoints).map G = _
    rw [Measure.map_map hG.measurable measurable_poissonOrderedMarkedPoints]
    rfl
  rw [hTarget] at hT
  apply hT.congr'
  filter_upwards [hr] with n hn
  apply ProbabilityMeasure.toMeasure_injective
  change (((matrixLaw (W n) (L n)).map (F n)).map G) = _
  rw [Measure.map_map hG.measurable (hF n)]
  congr 1
  funext A i
  change periodicNearestMarkedPoint false (left i) (s n) (z n) A (q i) =
    periodicNearestMarkedPoint false (left i) (s n) (z n) A (r n i).val
  rw [hn]

def radialFamilyOutside {k : ℕ} (R : ℕ) : Set (RadialFamilyMarks k) :=
  {x | ∃ i, (R : ℝ) ≤ ‖(x i).1‖}

theorem isClosed_radialFamilyOutside {k : ℕ} (R : ℕ) : IsClosed (radialFamilyOutside (k := k) R) := by
  rw [show radialFamilyOutside (k := k) R = ⋃ i, {x : RadialFamilyMarks k | (R : ℝ) ≤ ‖(x i).1‖} by
    ext x; simp [radialFamilyOutside]]
  exact isClosed_iUnion_of_finite fun i ↦ isClosed_le continuous_const (continuous_norm.comp
    (continuous_fst.comp (continuous_apply i)))

theorem eventually_real_radialFamilyOutside_lt {k : ℕ} (P : ℕ → ProbabilityMeasure (RadialFamilyMarks k))
    (Q : ProbabilityMeasure (RadialFamilyMarks k)) (hP : Tendsto P atTop (𝓝 Q)) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℕ, ∀ᶠ n in atTop, (P n : Measure (RadialFamilyMarks k)).real (radialFamilyOutside R) < ε := by
  have hZero : Tendsto (fun R : ℕ ↦ (Q : Measure (RadialFamilyMarks k)).real (radialFamilyOutside R)) atTop
      (𝓝 0) := by
    apply tendsto_measureReal_zero_of_ae_eventually_notMem (Q : Measure (RadialFamilyMarks k))
      (fun R ↦ (isClosed_radialFamilyOutside R).measurableSet)
    apply ae_of_all
    intro x
    have hEach (i : Fin k) : ∀ᶠ R : ℕ in atTop, ‖(x i).1‖ < (R : ℝ) := by
      obtain ⟨r, hr⟩ := exists_nat_gt ‖(x i).1‖
      exact (eventually_ge_atTop r).mono fun R hR ↦ hr.trans_le (by exact_mod_cast hR)
    filter_upwards [eventually_all.mpr hEach] with R hR
    exact fun ⟨i, hi⟩ ↦ (not_le_of_gt (hR i)) hi
  obtain ⟨R, hR⟩ := ((tendsto_order.mp hZero).2 ε hε).exists
  let S := radialFamilyOutside (k := k) R
  have hLimsup := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hP (isClosed_radialFamilyOutside R)
  have hMeasure : (Q : Measure (RadialFamilyMarks k)) S < ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top (Q : Measure (RadialFamilyMarks k)) S)]
    exact (ENNReal.ofReal_lt_ofReal_iff hε).mpr hR
  have hV := eventually_lt_of_limsup_lt (hLimsup.trans_lt hMeasure)
  refine ⟨R, hV.mono ?_⟩
  intro n hn
  exact (ENNReal.toReal_lt_toReal (measure_ne_top (P n : Measure (RadialFamilyMarks k)) S)
    ENNReal.ofReal_ne_top).mpr hn |>.trans_eq (ENNReal.toReal_ofReal hε.le)

end NHBandPoisson
