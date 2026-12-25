module

public import NHBandPoisson.CrossoverArcCenterCanonicalMeasurable

/-! The centered determinant stays measurable when the radial field
depends measurably on the sampled positive and angular coordinates. -/

@[expose] public noncomputable section

open Matrix MeasureTheory

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "Ω" => RingIncrements (l+1)×(Fin (l+1)→ℝ)

set_option maxHeartbeats 3500000 in
theorem measurable_crossoverArcCenterCanonicalReferenceValue_radialField (hl : 3≤l+1)
    (W : ℝ) (w : ℂ) (d : ℝ) (m : ℤ) (a : J→ℂ)
    (R : Ω→J→ℂ) (hR : Measurable R) :
    Measurable (fun x ↦ crossoverArcCenterCanonicalReferenceValue W w d m a (R x) x) := by
  let b (x : Ω) := x.1.val
  let y (x : Ω) (i : J) := crossoverRankOneScalarReference 0 W x.2 i+crossoverRankOneWindingMean (l+1) m
  let g (i : J) := crossoverArcIntervalMark d (quadraticRingSiteTime i)
  let ε : ℂ := ((Real.sqrt ((l+1:ℝ)*W))⁻¹:ℝ)
  let D (x : Ω) := crossoverRankOneRegularSiteEdge (b x) (y x) (R x) 0
  let Z (x : Ω) := crossoverArcActualCanonicalSource (b x) (fun i ↦ ε*a i) (fun i ↦ (ε*w)*g i)
  have hb : Measurable b := measurable_subtype_coe.comp measurable_fst
  have hy : Measurable y := measurable_pi_iff.mpr fun i ↦
    (((continuous_apply i).comp (continuous_crossoverRankOneScalarReference 0 W)).measurable.comp
      measurable_snd).add_const _
  have hD : Measurable D := measurable_crossoverRankOneRegularSiteEdge hl 0 hb hy hR
  have hZ : Measurable Z := measurable_crossoverArcActualCanonicalSource hb _ _
  have hB := measurable_crossoverArcCanonicalWeightedBorder hb hy g hD hZ
  have hJ := Complex.continuous_ofReal.measurable.comp
    (continuous_crossoverRankOnePhysicalReciprocalJacobian.measurable.comp hb)
  exact (hJ.mul ((continuous_id.matrix_det.measurable.comp hB).div
    (continuous_id.matrix_det.measurable.comp hD))).div_const _

end NHBandPoisson
