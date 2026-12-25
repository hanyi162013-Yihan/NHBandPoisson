module

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import NHBandPoisson.FiniteLocationProfile
public import NHBandPoisson.PeriodicBlockMassConcentration
public import NHBandPoisson.PeriodicEigenlineBlockMass
public import NHBandPoisson.MarkedLocationWindowLabels

/-! The normalized block masses of an eigenline form a probability
measure on the unit interval. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Metric
open scoped Matrix ENNReal ComplexConjugate Classical

namespace NHBandPoisson

abbrev BlockLocation := Icc (0 : ℝ) 1

abbrev BlockProfile := ProbabilityMeasure BlockLocation

def unitBlockLocation (x : ℝ) : BlockLocation :=
  ⟨max 0 (min 1 x), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem unitBlockLocation_val_of_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (unitBlockLocation x : ℝ) = x := by
  show max 0 (min 1 x) = x
  rw [min_eq_right hx.2, max_eq_right hx.1]

theorem continuous_unitBlockLocation : Continuous unitBlockLocation :=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

theorem dist_unitBlockLocation_le (x y : ℝ) :
    dist (unitBlockLocation x) (unitBlockLocation y) ≤ dist x y := by
  have hMin : LipschitzWith 1 (min (1 : ℝ)) := LipschitzWith.id.const_min 1
  have hMax : LipschitzWith 1 (max (0 : ℝ)) := LipschitzWith.id.const_max 0
  change dist (max 0 (min 1 x)) (max 0 (min 1 y)) ≤ _
  simpa using (hMax.comp hMin).dist_le_mul x y

variable {W L : ℕ}

def blockProfile (v : BandVector W L) (hv : totalMass v = 1) : BlockProfile :=
  finiteLocationProfile (fun b ↦ ⟨blockCoordinate b, blockCoordinate_mem_unitInterval b⟩)
    (blockMass v) (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hv

theorem levyProkhorovDist_blockProfile_le (v : BandVector W L) (hv : totalMass v = 1)
    {d : ℝ} (hd : 0 ≤ d) (hMoment : blockBarycenterDeviation v ≤ d ^ 2) :
    levyProkhorovDist (blockProfile v hv).toMeasure (Measure.dirac (unitBlockLocation (blockBarycenter v))) ≤ d := by
  apply levyProkhorovDist_finiteLocationProfile_le _ _ _ _ _ hd
  change (∑ b : Fin L, dist (blockCoordinate b) (unitBlockLocation (blockBarycenter v) : ℝ) * blockMass v b) ≤ _
  rw [unitBlockLocation_val_of_mem (blockBarycenter_mem_unitInterval hv)]
  simp only [Real.dist_eq]
  exact hMoment

def orderedRightLineBlockProfile (A : BandMatrix W L)
    (j : Fin (Fintype.card (Site W L))) : BlockProfile :=
  if h : A.charpoly.Separable then
    finiteLocationProfile (fun b ↦ ⟨blockCoordinate b, blockCoordinate_mem_unitInterval b⟩)
      (markedBlockMass (orderedRightLine A j))
      (fun b ↦ (markedBlockMass_orderedRightLine_nonneg_le_one A j b).1)
      (sum_markedBlockMass_orderedRightLine_eq_one h j)
  else locationDirac (unitBlockLocation 0)

theorem measurable_orderedRightLineBlockProfile (j : Fin (Fintype.card (Site W L))) :
    Measurable (fun A : BandMatrix W L ↦ orderedRightLineBlockProfile A j) := by
  classical
  apply Measurable.subtype_mk
  apply Measure.measurable_of_measurable_coe
  intro B _hB
  let x (b : Fin L) : BlockLocation := ⟨blockCoordinate b, blockCoordinate_mem_unitInterval b⟩
  let f (A : BandMatrix W L) :=
    ∑ b, ENNReal.ofReal (markedBlockMass (orderedRightLine A j) b) * Measure.dirac (x b) B
  have hF : Measurable f := Finset.measurable_fun_sum _ fun b _ ↦
    (((continuous_markedBlockMass b).measurable.comp (measurable_orderedRightLine j)).ennreal_ofReal).mul_const _
  have he : (fun A : BandMatrix W L ↦ (orderedRightLineBlockProfile A j).toMeasure B) =
      fun A ↦ if A.charpoly.Separable then f A else Measure.dirac (unitBlockLocation 0) B := by
    funext A
    by_cases h : A.charpoly.Separable
    · rw [orderedRightLineBlockProfile, dite_eq_left h, ite_eq_left h, finiteLocationProfile_apply]
    · rw [orderedRightLineBlockProfile, dite_eq_right h, ite_eq_right h]
      rfl
  change Measurable (fun A ↦ (orderedRightLineBlockProfile A j).toMeasure B)
  rw [he]
  exact Measurable.ite measurableSet_charpoly_separable hF measurable_const

theorem orderedRightLineBlockProfile_eq_blockProfile {A : BandMatrix W L}
    {j : Fin (Fintype.card (Site W L))} (hA : A.charpoly.Separable) {v : BandVector W L}
    (hv : totalMass v = 1) (h : orderedRightLine A j = lineProjector v) :
    orderedRightLineBlockProfile A j = blockProfile v hv := by
  rw [orderedRightLineBlockProfile, dite_eq_left hA]
  apply ProbabilityMeasure.toMeasure_injective
  let x (b : Fin L) : BlockLocation := ⟨blockCoordinate b, blockCoordinate_mem_unitInterval b⟩
  change (∑ b : Fin L, ENNReal.ofReal (markedBlockMass (orderedRightLine A j) b) • Measure.dirac (x b)) =
    ∑ b : Fin L, ENNReal.ofReal (blockMass v b) • Measure.dirac (x b)
  simp only [h, markedBlockMass_lineProjector]

def periodicLocationBlockProfile (b : Bool) (A : BandMatrix W L)
    (j : Fin (Fintype.card (Site W L))) : BlockProfile :=
  orderedRightLineBlockProfile (if b then Aᴴ else A) j

theorem measurable_periodicLocationBlockProfile (b : Bool)
    (j : Fin (Fintype.card (Site W L))) :
    Measurable (fun A : BandMatrix W L ↦ periodicLocationBlockProfile b A j) := by
  cases b
  · exact measurable_orderedRightLineBlockProfile j
  · exact (measurable_orderedRightLineBlockProfile j).comp (continuous_adjoint W L).measurable

theorem levyProkhorovDist_periodicLocationBlockProfile_le (s : ℝ) (z : ℂ) {A : BandMatrix W L}
    (hA : A.charpoly.Separable) (hAdj : Aᴴ.charpoly.Separable) {B : Set ℂ} {d : ℝ} (hd : 0 ≤ d)
    (hMass : periodicBlockMassConcentrates ((fun w : ℂ ↦ (s : ℂ) * (w - z)) ⁻¹' B) (d ^ 2) A)
    (b : Bool) (j : Fin (Fintype.card (Site W L))) (hj : (periodicLocationPoints false b s z A j).1 ∈ B) :
    levyProkhorovDist (periodicLocationBlockProfile b A j).toMeasure
      (Measure.dirac (unitBlockLocation (periodicLocationPoints false b s z A j).2)) ≤ d := by
  cases b
  · obtain ⟨v, hv, hE, hP⟩ := orderedRightLine_spec hA j
    change levyProkhorovDist (orderedRightLineBlockProfile A j).toMeasure
      (Measure.dirac (unitBlockLocation (orderedRightLineBlockBarycenter A j))) ≤ d
    rw [orderedRightLineBlockProfile_eq_blockProfile hA hv hP, orderedRightLineBlockBarycenter_lineProjector hP]
    exact levyProkhorovDist_blockProfile_le v hv hd
      (hMass (orderedEigenvalues A j) hj v hv (Or.inl hE))
  · obtain ⟨v, hv, hE, hP⟩ := orderedRightLine_spec hAdj j
    change levyProkhorovDist (orderedRightLineBlockProfile Aᴴ j).toMeasure
      (Measure.dirac (unitBlockLocation (orderedRightLineBlockBarycenter Aᴴ j))) ≤ d
    rw [orderedRightLineBlockProfile_eq_blockProfile hAdj hv hP, orderedRightLineBlockBarycenter_lineProjector hP]
    have hLeft : LeftEigenpair A (conj (orderedEigenvalues Aᴴ j)) v := by
      simpa only [LeftEigenpair, Complex.conjCLE_apply, starRingEnd_apply, star_star] using hE
    exact levyProkhorovDist_blockProfile_le v hv hd
      (hMass (conj (orderedEigenvalues Aᴴ j)) hj v hv (Or.inr hLeft))

end NHBandPoisson
