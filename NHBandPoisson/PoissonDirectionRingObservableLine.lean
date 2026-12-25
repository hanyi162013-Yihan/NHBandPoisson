module

public import NHBandPoisson.PoissonDirectionRingObservable

/-! Reading a profile event on the normalized right eigenline. The
ordinary counting measure gives positive mass on every block almost
surely, so the two descriptions of the event agree there. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson.DirectionRing

open MeasureTheory.Measure

variable {ℓ : ℕ}

namespace OpenProfileEvent

variable {W k : ℕ}

def rowTest (i : Site W ℓ) (E : OpenProfileEvent W ℓ) (f : ℂ → ℝ≥0∞) : ℂ × BandVector W ℓ → ℝ≥0∞ :=
  (E.vector).indicator fun p ↦ ENNReal.ofReal (Real.exp (correction i p.1 p.2)) * f p.1

theorem measurable_rowTest (i : Site W ℓ) (E : OpenProfileEvent W ℓ) {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    Measurable (rowTest i E f) :=
  ((ENNReal.measurable_ofReal.comp ((measurable_fst.norm.pow_const 2).div
    (((continuous_neighbor i.1).measurable.comp measurable_snd).div_const (3*(W:ℝ)))).exp).mul
    (hf.comp measurable_fst)).indicator (E.open_vector).measurableSet

def lineTest (i : Site W ℓ) (E : OpenProfileEvent W ℓ) (f : ℂ → ℝ≥0∞) (x : BandVector W ℓ) :=
  rowTest i E f (x i,pinnedVector i x)

theorem measurable_lineTest (i : Site W ℓ) (E : OpenProfileEvent W ℓ) {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    Measurable (lineTest i E f) := (measurable_rowTest i E hf).comp
  ((measurable_pi_apply i).prodMk (continuous_pinnedVector i).measurable)

def markedLineTest (i : Site W ℓ) (E : OpenProfileEvent W ℓ) (f : ℂ → ℝ≥0∞) (p : EigenpairMark W ℓ) :=
  ENNReal.ofReal (Real.exp (maxRingLogMassIncrement (pinnedVector i (pinnedCoordinates i p)))) *
    lineTest i E f (pinnedCoordinates i p)

theorem measurable_markedLineTest (i : Site W ℓ) (E : OpenProfileEvent W ℓ) {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    Measurable (markedLineTest i E f) :=
  (ENNReal.measurable_ofReal.comp ((measurable_maxRingLogMassIncrement.comp
    ((continuous_pinnedVector i).measurable.comp (measurable_pinnedCoordinates i))).exp)).mul
      ((measurable_lineTest i E hf).comp (measurable_pinnedCoordinates i))

private theorem share_smul (i : Site W (k+1)) (v : BandVector W (k+1)) {a : ℂ} (ha : a≠0) :
    ‖(a • v) i‖^2 / blockMass (a • v) i.1 = eigenlineCoordinateShares (lineProjector v) i.1 i.2 := by
  rw [Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,blockMass_smul,
    mul_div_mul_left _ _ (by positivity : ‖a‖^2≠0),eigenlineCoordinateShares,
    lineProjector_apply_diag,markedBlockMass_lineProjector]

private theorem lineTest_eq (i : Site W (k+1)) {E : OpenProfileEvent W (k+1)} (hE : E.Compatible) (f : ℂ → ℝ≥0∞)
    (p : EigenpairMark W (k+1)) (v : BandVector W (k+1)) (hP : p.2 = lineProjector v)
    (hcoords : ∀ j, v j≠0) :
    markedLineTest i E f p =
      test i E f (eigenlineCoordinateShares p.2 i.1 i.2,p.1,
        pinnedIncrementEquiv k (markedLogMassProfile p.2)) := by
  let u := pinnedVector i (pinnedCoordinates i p)
  have hW : 0 < W := lt_of_le_of_lt (Nat.zero_le _) i.2.isLt
  have he : u = (v i)⁻¹ • v := by
    unfold u
    rw [show p=(p.1,lineProjector v) by rw [← hP]]
    exact pinnedVector_of_coordinates i p.1 (hcoords i)
  have hm := blockMass_pos_of_coords_ne_zero hW v hcoords
  have hn : 0 < ‖(v i)⁻¹‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (inv_ne_zero (hcoords i)))
  have hall (b) : 0 < blockMass u b := by
    rw [he,blockMass_smul]
    exact mul_pos hn (hm b)
  have hv : u i = 1 := pinnedVector_at_pin i _
  have hlog : markedLogMassProfile p.2 = logMassProfile u := by
    rw [hP,he]
    funext j
    simp only [markedLogMassProfile,logMassProfile,markedBlockMass_lineProjector,blockMass_smul,
      Real.log_mul hn.ne' (hm _).ne']
    ring
  have hshare : ‖u i‖^2 / blockMass u i.1 = eigenlineCoordinateShares p.2 i.1 i.2 := by
    rw [he,hP]
    exact share_smul i v (inv_ne_zero (hcoords i))
  have hmax : maxRingLogMassIncrement u = ‖(pinnedIncrementEquiv k (logMassProfile u)).val‖ := by
    rw [maxRingLogMassIncrement,pinnedIncrementEquiv_val,pinnedRealProfile,
      logMassIncrements_eq_pinnedProfile]
  have hcorr := correction_eq i p.1 u hall hv
  rw [hshare] at hcorr
  unfold markedLineTest lineTest test
  rw [pinnedCoordinates_at_pin]
  change ENNReal.ofReal (Real.exp (maxRingLogMassIncrement u))*rowTest i E f (p.1,u) = _
  dsimp only
  rw [hlog,hmax]
  unfold rowTest
  by_cases h : (p.1,u) ∈ E.vector
  · rw [indicator_of_mem h,indicator_of_mem ((hE p.1 u hall).mpr h)]
    dsimp only
    rw [hcorr]
  · rw [indicator_of_notMem h,indicator_of_notMem (mt (hE p.1 u hall).mp h),mul_zero]

theorem ae_lineTest (hW : 0<W) (hℓ : 4≤k+1) (i : Site W (k+1)) {E : OpenProfileEvent W (k+1)} (hE : E.Compatible)
    {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    ∀ᵐ p ∂rightEigenpairCountingMeasure W (k+1), markedLineTest i E f p =
      test i E f (eigenlineCoordinateShares p.2 i.1 i.2,p.1,
        pinnedIncrementEquiv k (markedLogMassProfile p.2)) := by
  unfold rightEigenpairCountingMeasure
  rw [ae_finsetSum_measure_iff]
  intro j _
  have hF : Measurable (fun p : EigenpairMark W (k+1) ↦
      test i E f (eigenlineCoordinateShares p.2 i.1 i.2,p.1,
        pinnedIncrementEquiv k (markedLogMassProfile p.2))) :=
    (measurable_test i E hf).comp
      (((measurable_pi_apply i.2).comp ((measurable_pi_apply i.1).comp
        (measurable_eigenlineCoordinateShares.comp measurable_snd))).prodMk
          (measurable_fst.prodMk ((pinnedIncrementEquiv k).continuous.measurable.comp
            (measurable_markedLogMassProfile.comp measurable_snd))))
  have hp := measurableSet_eq_fun (measurable_markedLineTest i E hf) hF
  apply (ae_map_iff (measurable_indexedRightEigenpair j).aemeasurable hp).2
  filter_upwards [ae_charpoly_separable (ℓ := k + 1) hW, ae_unit_rightEigenpair_coords_ne_zero hW hℓ] with A hA hg
  obtain ⟨v, hv, he, hP⟩ := orderedRightLine_spec hA j
  have hcoords : ∀ j, v j ≠ 0 := hg _ _ hv he
  exact lineTest_eq i hE f (indexedRightEigenpair j A) v hP hcoords


end OpenProfileEvent


end NHBandPoisson.DirectionRing

