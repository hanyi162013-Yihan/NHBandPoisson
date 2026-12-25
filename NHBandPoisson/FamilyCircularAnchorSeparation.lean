module

public import NHBandPoisson.CyclicBlockBallIndex
public import NHBandPoisson.PeriodicAnchorCollisionLimit
public import NHBandPoisson.UniformRingBlockGrid

/-! Distinct sampled ranks have disjoint growing anchor neighborhoods
as soon as the neighborhood radius is a vanishing fraction of the ring. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

def circleLocationDistance (x y : ℝ) : ℝ :=
  min |x - y| (1 - |x - y|)

theorem continuous_circleLocationDistance : Continuous (fun p : ℝ × ℝ ↦ circleLocationDistance p.1 p.2) :=
  (continuous_fst.sub continuous_snd).abs.min (continuous_const.sub (continuous_fst.sub continuous_snd).abs)

theorem circleLocationDistance_blockCoordinate {L : ℕ} [NeZero L] (a b : Fin L) :
    circleLocationDistance (blockCoordinate a) (blockCoordinate b) =
      (cyclicBlockDistance a b : ℝ) / (L : ℝ) := by
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hO : openBlockDistance a b ≤ L := by
    unfold openBlockDistance
    have ha := a.isLt
    have hb := b.isLt
    omega
  have hAbs : ((openBlockDistance a b : ℕ) : ℝ) = |(a.val : ℝ) - b.val| := by
    unfold openBlockDistance
    by_cases h : a.val ≤ b.val
    · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h,
        abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]
      ring
    · have hh := (lt_of_not_ge h).le
      rw [Nat.sub_eq_zero_of_le hh, add_zero, Nat.cast_sub hh,
        abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hh))]
  rw [circleLocationDistance, blockCoordinate, blockCoordinate, ← sub_div, abs_div,
    abs_of_pos hL, ← hAbs, cyclicBlockDistance_eq_min_open, Nat.cast_min, Nat.cast_sub hO,
    ← min_div_div_right hL.le, sub_div, div_self hL.ne']

theorem circleLocationDistance_pos_of_ne {x y : ℝ} (hx : x ∈ Ico (0 : ℝ) 1)
    (hy : y ∈ Ico (0 : ℝ) 1) (h : x ≠ y) : 0 < circleLocationDistance x y := by
  have hU : |x - y| < 1 := abs_lt.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  exact lt_min (abs_pos.mpr (sub_ne_zero.mpr h)) (sub_pos.mpr hU)

variable {k : ℕ}

def radialFamilyCircleNear (k : ℕ) (t : ℝ) : Set (RadialFamilyMarks k) :=
  ⋃ ij : {p : Fin k × Fin k // p.1 ≠ p.2},
    {p | circleLocationDistance (p ij.val.1).2 (p ij.val.2).2 ≤ t}

theorem isClosed_radialFamilyCircleNear (k : ℕ) (t : ℝ) : IsClosed (radialFamilyCircleNear k t) :=
  isClosed_iUnion_of_finite fun ij ↦ isClosed_le
    (continuous_circleLocationDistance.comp ((continuous_snd.comp (continuous_apply ij.val.1)).prodMk
      (continuous_snd.comp (continuous_apply ij.val.2)))) continuous_const

theorem ae_poissonRadialFamilyMarkLaw_location_Ico (q : Fin k → ℕ) (hq : Injective q) :
    ∀ᵐ p ∂(poissonRadialFamilyMarkLaw q : Measure (RadialFamilyMarks k)),
      ∀ i, (p i).2 ∈ Ico (0 : ℝ) 1 := by
  let S (p : RadialFamilyMarks k) := (separateRadialFamilyMarks p).2
  let μ : Measure (RadialFamilyMarks k) := poissonRadialFamilyMarkLaw q
  have hS : Measurable S := measurable_snd.comp measurable_separateRadialFamilyMarks
  have hMap : μ.map S = Measure.pi (fun _ : Fin k ↦ uniformBlockLocationLaw) := by
    change μ.map (Prod.snd ∘ separateRadialFamilyMarks) = _
    rw [← Measure.map_map measurable_snd measurable_separateRadialFamilyMarks,
      show μ.map separateRadialFamilyMarks = _ from map_poissonRadialFamilyMarkLaw_separate q hq,
      Measure.map_snd_prod, Measure.map_apply _ MeasurableSet.univ, preimage_univ, measure_univ, one_smul]
    exact Measurable.of_eval fun i ↦ PlanarPoissonSample.measurable_radialSpectralPoint (q i)
  have hMP : MeasurePreserving S μ (Measure.pi (fun _ : Fin k ↦ uniformBlockLocationLaw)) := ⟨hS, hMap⟩
  have hLoc : ∀ᵐ y ∂Measure.pi (fun _ : Fin k ↦ uniformBlockLocationLaw), ∀ i, y i ∈ Ico (0 : ℝ) 1 := by
    rw [ae_all_iff]
    intro i
    exact (measurePreserving_eval (fun _ : Fin k ↦ uniformBlockLocationLaw) i).quasiMeasurePreserving.ae
      ae_mem_Ico_uniformBlockLocationLaw
  exact hMP.quasiMeasurePreserving.ae hLoc

theorem poissonRadialFamilyMarkLaw_circleNear_zero (q : Fin k → ℕ) (hq : Injective q) :
    (poissonRadialFamilyMarkLaw q : Measure (RadialFamilyMarks k)) (radialFamilyCircleNear k 0) = 0 := by
  have hSub : ∀ᵐ p ∂(poissonRadialFamilyMarkLaw q : Measure (RadialFamilyMarks k)),
      p ∈ radialFamilyCircleNear k 0 → p ∈ radialFamilyLocationCollision k := by
    filter_upwards [ae_poissonRadialFamilyMarkLaw_location_Ico q hq] with p hp hNear
    obtain ⟨ij, hij⟩ := mem_iUnion.mp hNear
    intro hInj
    have hLe : circleLocationDistance (p ij.val.1).2 (p ij.val.2).2 ≤ 0 := hij
    exact hLe.not_gt (circleLocationDistance_pos_of_ne (hp ij.val.1) (hp ij.val.2)
      (fun he ↦ ij.property (hInj he)))
  exact le_antisymm ((measure_mono_ae hSub).trans_eq
    (poissonRadialFamilyMarkLaw_locationCollision_zero q hq)) zero_le

set_option maxHeartbeats 1300000 in
theorem tendsto_real_radialFamilyCircleNear_of_weak {P : ℕ → ProbabilityMeasure (RadialFamilyMarks k)}
    {q : Fin k → ℕ} (hq : Injective q) (hP : Tendsto P atTop (𝓝 (poissonRadialFamilyMarkLaw q)))
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun n ↦ (P n : Measure (RadialFamilyMarks k)).real (radialFamilyCircleNear k (t n)))
      atTop (𝓝 0) := by
  let Q := (poissonRadialFamilyMarkLaw q : Measure (RadialFamilyMarks k))
  let d (m : ℕ) := ((m : ℝ) + 1)⁻¹
  have hd₀ (m : ℕ) : 0 < d m := by unfold d; positivity
  have hD : Tendsto d atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hDMono : Antitone d := fun i j hij ↦ inv_anti₀ (by positivity : 0 < (i : ℝ) + 1)
    (by exact_mod_cast Nat.add_le_add_right hij 1)
  have hMono : Monotone (radialFamilyCircleNear k) := by
    intro a b hab p hp
    obtain ⟨ij, hij⟩ := mem_iUnion.mp hp
    exact mem_iUnion.mpr ⟨ij, (show circleLocationDistance (p ij.val.1).2 (p ij.val.2).2 ≤ a from hij).trans hab⟩
  have hEq : (⋂ m, radialFamilyCircleNear k (d m)) = radialFamilyCircleNear k 0 := by
    ext p
    refine ⟨?_, fun hp ↦ mem_iInter.mpr fun m ↦ hMono (hd₀ m).le hp⟩
    intro hp
    by_contra hn
    have hPairs : ∀ ij : {p : Fin k × Fin k // p.1 ≠ p.2},
        ∀ᶠ m in atTop, d m < circleLocationDistance (p ij.val.1).2 (p ij.val.2).2 := by
      intro ij
      apply hD.eventually (gt_mem_nhds ?_)
      exact lt_of_not_ge (fun he ↦ hn (mem_iUnion.mpr ⟨ij, he⟩))
    have hAll := eventually_all.mpr hPairs
    obtain ⟨m, hm⟩ := hAll.exists
    obtain ⟨ij, hij⟩ := mem_iUnion.mp (mem_iInter.mp hp m)
    exact (hm ij).not_ge hij
  have hQLimit := tendsto_measure_iInter_atTop (μ := Q) (s := fun m ↦ radialFamilyCircleNear k (d m))
    (fun m ↦ (isClosed_radialFamilyCircleNear k _).measurableSet.nullMeasurableSet)
    (hMono.comp_antitone hDMono) ⟨0, measure_ne_top _ _⟩
  rw [hEq, show Q (radialFamilyCircleNear k 0) = 0 from poissonRadialFamilyMarkLaw_circleNear_zero q hq] at hQLimit
  apply tendsto_order.mpr
  refine ⟨fun a ha ↦ Eventually.of_forall fun _ ↦ ha.trans_le measureReal_nonneg, ?_⟩
  intro a ha
  obtain ⟨m, hm⟩ := (hQLimit.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr ha))).exists
  have hLim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hP
    (isClosed_radialFamilyCircleNear k (d m))
  have hBound := eventually_lt_of_limsup_lt (hLim.trans_lt hm)
  filter_upwards [ht.eventually (gt_mem_nhds (hd₀ m)), hBound] with n hn hb
  have hMass := (measure_mono (hMono hn.le) : (P n : Measure (RadialFamilyMarks k))
    (radialFamilyCircleNear k (t n)) ≤ (P n : Measure (RadialFamilyMarks k)) (radialFamilyCircleNear k (d m)))
  have hh := (ENNReal.toReal_lt_toReal (measure_ne_top (P n : Measure (RadialFamilyMarks k))
    (radialFamilyCircleNear k (t n))) (show ENNReal.ofReal a ≠ ⊤ from ENNReal.ofReal_ne_top)).mpr
      (hMass.trans_lt hb)
  exact hh.trans_eq (ENNReal.toReal_ofReal ha.le)

end NHBandPoisson
