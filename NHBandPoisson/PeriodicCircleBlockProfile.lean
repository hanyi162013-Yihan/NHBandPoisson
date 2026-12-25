module

public import NHBandPoisson.PeriodicSelectedEigenlineLocalization
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Topology.Instances.AddCircle.Real

/-! Full block profiles can be viewed on the unit circle. Their
distance from a point mass at the center is controlled by the
mass in a short cyclic block ball. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal Matrix Classical Fin.CommRing Fin.NatCast

namespace NHBandPoisson

variable {W L : ℕ} [NeZero L]

def ringCircleCoordinate (b : Fin L) : UnitAddCircle :=
  ZMod.toAddCircle ((ZMod.finEquiv L) b)

theorem ringCircleCoordinate_eq (b : Fin L) :
    ringCircleCoordinate b = (blockCoordinate b : UnitAddCircle) := by
  have hb : (b.val : Fin L) = b := by
    apply Fin.ext
    exact Fin.val_cast_of_lt b.isLt
  unfold ringCircleCoordinate
  have he : (ZMod.finEquiv L) b = (b.val : ZMod L) :=
    (congrArg (ZMod.finEquiv L) hb.symm).trans (map_natCast _ _)
  rw [he, ZMod.toAddCircle_natCast]
  rfl

theorem norm_ringCircleCoordinate_eq (b : Fin L) :
    ‖ringCircleCoordinate b‖ = (cyclicBlockDistance 0 b : ℝ) / (L : ℝ) := by
  let u := (ZMod.finEquiv L) b
  let t := u.valMinAbs
  have ht : (t : ZMod L) = u := ZMod.coe_valMinAbs u
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hAbs : |(t : ℝ)| = (t.natAbs : ℝ) := by
    rw [← Int.cast_abs]
    simpa only [Int.cast_natCast] using (congrArg (fun z : ℤ ↦ (z : ℝ)) (Int.natCast_natAbs t)).symm
  have hB : |(t : ℝ) / (L : ℝ)| ≤ |(1 : ℝ)| / 2 := by
    rw [abs_div, hAbs, abs_of_nonneg hL.le, abs_one, div_le_div_iff₀ hL (by norm_num)]
    simp only [one_mul]
    have h := ZMod.natAbs_valMinAbs_le u
    exact_mod_cast (show t.natAbs * 2 ≤ L by dsimp [t]; omega)
  change ‖ZMod.toAddCircle u‖ = _
  rw [← ht, ZMod.toAddCircle_intCast, (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr hB,
    abs_div, hAbs, abs_of_nonneg hL.le]
  rw [cyclicBlockDistance, sub_zero]

def wrapBlockLocation (u : BlockLocation) : UnitAddCircle :=
  (u.val : UnitAddCircle)

theorem continuous_wrapBlockLocation : Continuous wrapBlockLocation :=
  (AddCircle.continuous_mk' (1 : ℝ)).comp continuous_subtype_val

abbrev CircleBlockProfileMark := LevyProkhorov (ProbabilityMeasure UnitAddCircle)

instance : MeasurableSpace CircleBlockProfileMark := borel _

instance : BorelSpace CircleBlockProfileMark := ⟨rfl⟩

def wrapBlockProfileMark (p : BlockProfileMark) : CircleBlockProfileMark :=
  LevyProkhorov.ofMeasure (p.toMeasure.map wrapBlockLocation)

theorem continuous_wrapBlockProfileMark : Continuous wrapBlockProfileMark :=
  (LevyProkhorov.probabilityMeasureHomeomorph (Ω := UnitAddCircle)).continuous.comp
    ((ProbabilityMeasure.continuous_map continuous_wrapBlockLocation).comp
      (LevyProkhorov.probabilityMeasureHomeomorph (Ω := BlockLocation)).symm.continuous)

def circleZeroProfileMark : CircleBlockProfileMark :=
  LevyProkhorov.ofMeasure ⟨Measure.dirac (0 : UnitAddCircle), inferInstance⟩

def periodicSelectedCircleProfileMark (left : Bool)
    (select : BandMatrix W L → Fin (Fintype.card (Site W L))) (A : BandMatrix W L) : CircleBlockProfileMark :=
  wrapBlockProfileMark (periodicProfileMark left A (select A))

set_option maxHeartbeats 800000 in
omit [NeZero L] in
theorem measurable_periodicSelectedCircleProfileMark (left : Bool)
    {select : BandMatrix W L → Fin (Fintype.card (Site W L))} (hSelect : Measurable select) :
    Measurable (periodicSelectedCircleProfileMark left select) := by
  have hWrap : Measurable wrapBlockProfileMark := continuous_wrapBlockProfileMark.measurable
  intro U hU
  have he : (periodicSelectedCircleProfileMark left select) ⁻¹' U =
      ⋃ j, (select ⁻¹' {j}) ∩ (fun A ↦ wrapBlockProfileMark (periodicProfileMark left A j)) ⁻¹' U := by
    ext A
    constructor
    · intro h
      exact mem_iUnion.mpr ⟨select A, rfl, h⟩
    · intro h
      obtain ⟨j, hj, hx⟩ := mem_iUnion.mp h
      have hJ : select A = j := hj
      change wrapBlockProfileMark (periodicProfileMark left A (select A)) ∈ U
      rwa [hJ]
  rw [he]
  exact MeasurableSet.iUnion fun j ↦ (hSelect (measurableSet_singleton j)).inter
    ((hWrap.comp (measurable_periodicProfileMark left j)) hU)

def circleBlockProfile (v : BandVector W L) (hv : totalMass v = 1) : ProbabilityMeasure UnitAddCircle :=
  finiteLocationProfile ringCircleCoordinate (blockMass v) (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hv

theorem map_blockProfile_wrapBlockLocation (v : BandVector W L) (hv : totalMass v = 1) :
    (blockProfile v hv).map wrapBlockLocation = circleBlockProfile v hv := by
  apply ProbabilityMeasure.toMeasure_injective
  ext B hB
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply continuous_wrapBlockLocation.measurable hB]
  let f (b : Fin L) : BlockLocation := ⟨blockCoordinate b, blockCoordinate_mem_unitInterval b⟩
  change (∑ b, ENNReal.ofReal (blockMass v b) • Measure.dirac (f b)) (wrapBlockLocation ⁻¹' B) =
    (∑ b, ENNReal.ofReal (blockMass v b) • Measure.dirac (ringCircleCoordinate b)) B
  simp only [Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  rw [Measure.dirac_apply' _ (continuous_wrapBlockLocation.measurable hB), Measure.dirac_apply' _ hB]
  rw [ringCircleCoordinate_eq]
  rfl

omit [NeZero L] in
theorem charpoly_separable_of_orderedRightLine_eq_lineProjector {A : BandMatrix W L}
    (j : Fin (Fintype.card (Site W L))) {v : BandVector W L} (hv : totalMass v = 1)
    (hP : orderedRightLine A j = lineProjector v) : A.charpoly.Separable := by
  by_contra h
  have hZero : orderedRightLine A j = 0 := by simp [orderedRightLine, h]
  have hMass : (∑ b, markedBlockMass (orderedRightLine A j) b) = 1 := by
    simp only [hP, markedBlockMass_lineProjector]
    exact hv
  simp [hZero, markedBlockMass] at hMass

theorem periodicSelectedCircleProfileMark_eq_of_projector (left : Bool)
    (select : BandMatrix W L → Fin (Fintype.card (Site W L))) (A : BandMatrix W L) {v : BandVector W L}
    (hv : totalMass v = 1) (hP : orderedRightLine (if left then Aᴴ else A) (select A) = lineProjector v) :
    periodicSelectedCircleProfileMark left select A = LevyProkhorov.ofMeasure (circleBlockProfile v hv) := by
  let B := if left then Aᴴ else A
  have hB : B.charpoly.Separable := charpoly_separable_of_orderedRightLine_eq_lineProjector (select A) hv hP
  change LevyProkhorov.ofMeasure
    ((orderedRightLineBlockProfile B (select A)).map wrapBlockLocation) = _
  rw [orderedRightLineBlockProfile_eq_blockProfile hB hv hP, map_blockProfile_wrapBlockLocation]

theorem sum_ringCircleDistance_mul_blockMass_le_of_ballMass (v : BandVector W L) (hv : totalMass v = 1)
    (r : ℕ) {e : ℝ} (hBall : 1 - e ≤ ∑ b ∈ cyclicBlockBall 0 r, blockMass v b) :
    ∑ b, dist (ringCircleCoordinate b) (0 : UnitAddCircle) * blockMass v b ≤ (r : ℝ) / (L : ℝ) + e := by
  let S := cyclicBlockBall (0 : Fin L) r
  let U := Finset.univ \ S
  let d (b : Fin L) := dist (ringCircleCoordinate b) (0 : UnitAddCircle)
  let R := (r : ℝ) / L
  have hNonneg (b : Fin L) : 0 ≤ blockMass v b := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hS : (∑ b ∈ S, blockMass v b) ≤ 1 := by
    rw [← hv]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun b _ _ ↦ hNonneg b)
  have hU : (∑ b ∈ U, blockMass v b) ≤ e := by
    have he : (∑ b ∈ U, blockMass v b) + (∑ b ∈ S, blockMass v b) = 1 := by
      rw [Finset.sum_sdiff (Finset.subset_univ S)]
      exact hv
    linarith only [he, hBall]
  have hdS (b : Fin L) (hb : b ∈ S) : d b ≤ R := by
    change dist _ 0 ≤ _
    rw [dist_zero_right, norm_ringCircleCoordinate_eq]
    exact div_le_div_of_nonneg_right (by exact_mod_cast mem_cyclicBlockBall.mp hb) (Nat.cast_nonneg _)
  have hdU (b : Fin L) : d b ≤ 1 := by
    change dist _ 0 ≤ _
    rw [dist_zero_right]
    exact (AddCircle.norm_le_half_period 1 one_ne_zero).trans (by norm_num)
  calc
    _ = (∑ b ∈ U, d b * blockMass v b) + ∑ b ∈ S, d b * blockMass v b :=
      (Finset.sum_sdiff (Finset.subset_univ S)).symm
    _ ≤ (∑ b ∈ U, blockMass v b) + ∑ b ∈ S, R * blockMass v b :=
      add_le_add (Finset.sum_le_sum fun b _ ↦ mul_le_of_le_one_left (hNonneg b) (hdU b))
        (Finset.sum_le_sum fun b hb ↦ mul_le_mul_of_nonneg_right (hdS b hb) (hNonneg b))
    _ ≤ e + R := by
      rw [← Finset.mul_sum]
      exact add_le_add hU (mul_le_of_le_one_right (by dsimp [R]; positivity) hS)
    _ = _ := add_comm _ _

theorem dist_circleBlockProfileMark_zero_le_of_ballMass (v : BandVector W L) (hv : totalMass v = 1)
    (r : ℕ) {e d : ℝ} (hd : 0 ≤ d) (hBall : 1 - e ≤ ∑ b ∈ cyclicBlockBall 0 r, blockMass v b)
    (hRad : (r : ℝ) / (L : ℝ) + e ≤ d ^ 2) :
    dist (LevyProkhorov.ofMeasure (circleBlockProfile v hv) : CircleBlockProfileMark) circleZeroProfileMark ≤ d := by
  change levyProkhorovDist (circleBlockProfile v hv).toMeasure (Measure.dirac (0 : UnitAddCircle)) ≤ d
  apply levyProkhorovDist_finiteLocationProfile_le _ _ _ _ _ hd
  exact (sum_ringCircleDistance_mul_blockMass_le_of_ballMass v hv r hBall).trans hRad

end NHBandPoisson
