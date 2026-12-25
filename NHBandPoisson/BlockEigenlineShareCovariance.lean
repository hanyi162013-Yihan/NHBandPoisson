module

public import NHBandPoisson.BlockProjectorDirectionOverlap

/-! The Haar covariance formula applies to the actual coordinate share
readout of a pair of rank-one line projectors conjugated together. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory
open scoped Matrix

namespace NHBandPoisson

variable {L : ℕ}

theorem unitaryBlockMark_lineProjector_coordinateShare_eq (n : ℕ)
    (z : ℂ) (v : BandVector (n + 2) L) (hv : ∀ b, 0 < blockMass v b)
    (b : Fin L) (i : Fin (n + 2)) (U : ∀ b : Fin L, ComplexUnitary (Fin (n + 2))) :
    eigenlineCoordinateShares (unitaryBlockMark U (z, lineProjector v)).2 b i =
      unitaryRotatedCoordinateShare (normalizedGaussianDirection (fun j ↦ v (b, j))) i (U b) :=
  congrFun (eigenlineCoordinateShares_unitaryBlockMark_lineProjector U z v hv b) i

theorem integral_unitaryBlockMark_lineProjector_coordinateShare (n : ℕ)
    (z : ℂ) (v : BandVector (n + 2) L) (hv : ∀ b, 0 < blockMass v b)
    (b : Fin L) (i : Fin (n + 2)) :
    (∫ U, eigenlineCoordinateShares (unitaryBlockMark U (z, lineProjector v)).2 b i
      ∂blockUnitaryHaar (n + 2) L) = 1 / (n + 2 : ℝ) := by
  let a := normalizedGaussianDirection (fun j ↦ v (b, j))
  have ha : directionLengthSq a = 1 := directionLengthSq_normalizedGaussianDirection fun h ↦
    (hv b).ne' ((directionLengthSq_eq_zero_iff _).mpr h)
  let F := unitaryRotatedCoordinateShare a i
  have hF : Measurable F := (continuous_unitaryRotatedCoordinateShare a i).measurable
  change (∫ U, eigenlineCoordinateShares (unitaryBlockMark U (z, lineProjector v)).2 b i
    ∂blockUnitaryHaar (n + 2) L) = _
  simp_rw [unitaryBlockMark_lineProjector_coordinateShare_eq n z v hv b i]
  have hEval := measurePreserving_eval (fun _ : Fin L ↦ complexUnitaryHaar (Fin (n + 2))) b
  change (∫ U, F (U b) ∂Measure.pi (fun _ : Fin L ↦ complexUnitaryHaar (Fin (n + 2)))) = _
  rw [← integral_map hEval.aemeasurable hF.aestronglyMeasurable, hEval.map_eq]
  convert integral_unitaryRotatedCoordinateShare (n + 1) ha i using 1 <;> push_cast <;> ring

set_option maxHeartbeats 1800000 in
theorem covariance_unitaryBlockMark_lineProjector_coordinateShare (n : ℕ)
    (z z' : ℂ) (v w : BandVector (n + 2) L)
    (hv : ∀ b, 0 < blockMass v b) (hw : ∀ b, 0 < blockMass w b)
    (b : Fin L) (i j : Fin (n + 2)) :
    let W : ℝ := n + 2
    let r := blockProjectorDirectionOverlap (lineProjector v) (lineProjector w) b
    covariance (fun U ↦ eigenlineCoordinateShares (unitaryBlockMark U (z, lineProjector v)).2 b i)
      (fun U ↦ eigenlineCoordinateShares (unitaryBlockMark U (z', lineProjector w)).2 b j)
      (blockUnitaryHaar (n + 2) L) =
      if i = j then (W * r - 1) / (W ^ 2 * (W + 1))
        else (1 - W * r) / (W ^ 2 * (W - 1) * (W + 1)) := by
  intro W r
  let a := normalizedGaussianDirection (fun k ↦ v (b, k))
  let a' := normalizedGaussianDirection (fun k ↦ w (b, k))
  have ha : directionLengthSq a = 1 := directionLengthSq_normalizedGaussianDirection fun h ↦
    (hv b).ne' ((directionLengthSq_eq_zero_iff _).mpr h)
  have ha' : directionLengthSq a' = 1 := directionLengthSq_normalizedGaussianDirection fun h ↦
    (hw b).ne' ((directionLengthSq_eq_zero_iff _).mpr h)
  let F := unitaryRotatedCoordinateShare a i
  let G := unitaryRotatedCoordinateShare a' j
  have hF : Measurable F := (continuous_unitaryRotatedCoordinateShare a i).measurable
  have hG : Measurable G := (continuous_unitaryRotatedCoordinateShare a' j).measurable
  simp_rw [unitaryBlockMark_lineProjector_coordinateShare_eq n z v hv b i,
    unitaryBlockMark_lineProjector_coordinateShare_eq n z' w hw b j]
  have hEval := measurePreserving_eval (fun _ : Fin L ↦ complexUnitaryHaar (Fin (n + 2))) b
  have hCov := covariance_map_fun hF.aestronglyMeasurable hG.aestronglyMeasurable hEval.aemeasurable
  rw [hEval.map_eq] at hCov
  change covariance (fun U ↦ F (U b)) (fun U ↦ G (U b))
    (Measure.pi (fun _ : Fin L ↦ complexUnitaryHaar (Fin (n + 2)))) = _
  rw [← hCov, covariance_unitaryRotatedCoordinateShare n ha ha' i j]
  rw [show r = ‖∑ k, star (a k) * a' k‖ ^ 2 from blockProjectorDirectionOverlap_lineProjector v w b]
  rfl

end NHBandPoisson
