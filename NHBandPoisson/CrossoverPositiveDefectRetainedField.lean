module

public import NHBandPoisson.CrossoverPositiveDefectGaussianProjection
public import NHBandPoisson.CrossoverPositiveDefectRetainedVolume
public import NHBandPoisson.CrossoverOpenFrameGaussianLaw
public import NHBandPoisson.CrossoverPositiveClippedTrace

/-! Retained physical coordinates are the completed Gaussian field
with the deleted coordinates erased, including the closing site. -/

@[expose] public noncomputable section

open MeasureTheory Matrix

namespace NHBandPoisson

variable {k n : ℕ}
local notation "Sites" => Fin (n+1)
local notation "K" => GinibreHermitianComponent (k+1)
local notation "X" => HermitianMatrixCoordinates (k+1)
local notation "Good[" E "]" => {i : Sites // i ∉ E}

def crossoverPositiveRetainedField (E : Finset Sites) (y : Good[E] → X) (i : Sites) : X :=
  if h : i ∈ E then 0 else y ⟨i,h⟩

theorem measurable_crossoverPositiveRetainedField (E : Finset Sites) :
    Measurable (crossoverPositiveRetainedField (k:=k) E) := by
  apply measurable_pi_iff.mpr
  intro i
  by_cases hi : i ∈ E
  · simpa only [crossoverPositiveRetainedField,dite_eq_left hi] using
      (measurable_const : Measurable (fun _ : Good[E] → X => (0:X)))
  · simpa only [crossoverPositiveRetainedField,dite_eq_right hi] using
      (measurable_pi_apply (⟨i,hi⟩ : Good[E]))

theorem crossoverPositiveRetainedField_split (D : Finset Sites) (x : Fin n → X) :
    crossoverPositiveRetainedField (insert (Fin.last n) D) (crossoverPinnedPositiveDefectSplit D x).2 =
      crossoverPositiveClippedCoordinates (ginibreFrameCloseCoordinates x) (insert (Fin.last n) D) := by
  funext i
  by_cases h : i ∈ insert (Fin.last n) D
  · simp only [crossoverPositiveRetainedField,crossoverPositiveClippedCoordinates,dite_eq_left h,ite_eq_left h]
  · simp only [crossoverPositiveRetainedField,crossoverPositiveClippedCoordinates,dite_eq_right h,ite_eq_right h]
    exact crossoverPinnedPositiveDefectSplit_closed_good D x ⟨i,h⟩

theorem crossoverOpenFrameGaussianField_retainedSiteProjection (E : Finset Sites)
    (x : EuclideanSpace ℝ (Sites × K)) :
    crossoverOpenFrameGaussianField (crossoverRetainedSiteProjection E x) =
      crossoverPositiveRetainedField E (fun i =>
        ginibreHermitianTangentOfComponents (fun p => x (i.val,p))) := by
  funext i
  unfold crossoverOpenFrameGaussianField
  simp_rw [crossoverRetainedSiteProjection_apply]
  by_cases h : i ∈ E
  · rw [crossoverPositiveRetainedField,dite_eq_left h]
    simp only [ite_eq_left h]
    apply Prod.ext
    · rfl
    · funext p
      exact Complex.ext (zero_div _) (zero_div _)
  · rw [crossoverPositiveRetainedField,dite_eq_right h]
    simp only [ite_eq_right h]

theorem crossoverPositiveClippedTransfer_eq_triangularUnit {x : Sites → X} (E : Finset Sites) :
    crossoverPositiveClippedTransfer x E =
      fun i => ginibreFrameTriangularUnit (crossoverPositiveClippedCoordinates x E i) := by
  funext i
  apply Units.ext
  exact (ginibreFrameTriangular_crossoverPositiveClippedCoordinates x E i).symm

end NHBandPoisson
