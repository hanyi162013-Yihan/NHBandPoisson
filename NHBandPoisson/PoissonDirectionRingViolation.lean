module

public import NHBandPoisson.PoissonDirectionRingCountTest
public import NHBandPoisson.Delocalization

/-! A strict inequality in the three neighboring masses describes the
exceptional set even before taking logarithms. It is homogeneous in
the vector and open in the spectral parameter. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson.DirectionRing

open MeasureTheory.Measure

variable {ℓ : ℕ}


variable {W k : ℕ}

def violation (c : ℝ) : Set (ℂ × BandVector W ℓ) :=
  {p | ∃ j, (1-c) * neighborhoodMass p.2 j < 3*‖p.1‖^2*blockMass p.2 j}

theorem continuous_neighbor (j : Fin ℓ) :
    Continuous (fun v : BandVector W ℓ ↦ neighborhoodMass v j) :=
  ((continuous_blockMass _).add (continuous_blockMass _)).add (continuous_blockMass _)

theorem isOpen_violation (c : ℝ) : IsOpen (violation (W:=W) (ℓ:=ℓ) c) := by
  unfold violation
  rw [ofPred_exists]
  exact isOpen_iUnion fun j ↦ isOpen_lt (continuous_const.mul ((continuous_neighbor _).comp
    continuous_snd)) ((continuous_const.mul (continuous_fst.norm.pow 2)).mul
      ((continuous_blockMass j).comp continuous_snd))

theorem violation_smul (c : ℝ) (z : ℂ) (v : BandVector W (k+1)) {a : ℂ} (ha : a ≠ 0) :
    (z,a • v) ∈ violation c ↔ (z,v) ∈ violation c := by
  apply exists_congr
  intro j
  have h : neighborhoodMass (a • v) j = ‖a‖^2 * neighborhoodMass v j := by
    simp only [neighborhoodMass,blockMass_smul,mul_add]
  dsimp
  rw [h,blockMass_smul,mul_left_comm (1-c),mul_left_comm (3*‖z‖^2),
    mul_lt_mul_iff_right₀ (by positivity : 0 < ‖a‖^2)]

def correction (i : Site W ℓ) (z : ℂ) (v : BandVector W ℓ) :=
  ‖z‖^2 / (neighborhoodMass v i.1 / (3*(W:ℝ)))

def rowTest (i : Site W ℓ) (c : ℝ) (f : ℂ → ℝ≥0∞) : ℂ × BandVector W ℓ → ℝ≥0∞ :=
  (violation c).indicator fun p ↦ ENNReal.ofReal (Real.exp (correction i p.1 p.2)) * f p.1

theorem measurable_rowTest (i : Site W ℓ) (c : ℝ) {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    Measurable (rowTest i c f) :=
  ((ENNReal.measurable_ofReal.comp ((measurable_fst.norm.pow_const 2).div
    (((continuous_neighbor i.1).measurable.comp measurable_snd).div_const (3*(W:ℝ)))).exp).mul
    (hf.comp measurable_fst)).indicator (isOpen_violation _).measurableSet

theorem tilt_mass (q : ℝ) (v : BandVector W (k+1)) (hv : ∀ j,0 < blockMass v j)
    (j : Fin (k+1)) :
    tilt j q (pinnedIncrementEquiv k (logMassProfile v)) =
      3*q * blockMass v j / neighborhoodMass v j := by
  have h : neighborhoodMass v j / blockMass v j =
      neighborhoodRatio
        (logMassIncrements (fun i ↦ Real.log (blockMass v i)) ((finRotate (k+1)).symm j))
        (logMassIncrements (fun i ↦ Real.log (blockMass v i)) j) := by
    unfold neighborhoodMass neighborhoodRatio logMassIncrements
    rw [Equiv.apply_symm_apply, neg_sub, Real.exp_sub, Real.exp_sub,
      Real.exp_log (hv _), Real.exp_log (hv _), Real.exp_log (hv _), add_div, add_div,
      div_self (hv j).ne']
    ring
  unfold tilt ratio
  rw [pinnedIncrementEquiv_val,pinnedRealProfile,← logMassIncrements_eq_pinnedProfile,← h,div_div_eq_mul_div]

theorem bad_iff (c : ℝ) (z : ℂ) (v : BandVector W (k+1)) (hv : ∀ j,0 < blockMass v j) :
    pinnedIncrementEquiv k (logMassProfile v) ∈ bad (k+1) (‖z‖^2) c ↔ (z,v) ∈ violation c := by
  apply exists_congr
  intro j
  have hp : 0 < neighborhoodMass v j :=
    add_pos (add_pos (hv _) (hv _)) (hv _)
  rw [tilt_mass _ v hv,lt_div_iff₀ hp]

theorem correction_eq (i : Site W (k+1)) (z : ℂ) (v : BandVector W (k+1))
    (hv : ∀ j, 0 < blockMass v j) (hi : v i = 1) :
    correction i z v = (‖v i‖^2 / blockMass v i.1) * W *
      tilt i.1 (‖z‖^2) (pinnedIncrementEquiv k (logMassProfile v)) := by
  rw [tilt_mass _ v hv,hi,norm_one,one_pow,correction,div_div_eq_mul_div]
  have h : 0 < neighborhoodMass v i.1 := add_pos (add_pos (hv _) (hv _)) (hv _)
  field_simp [(hv i.1).ne']

end NHBandPoisson.DirectionRing

