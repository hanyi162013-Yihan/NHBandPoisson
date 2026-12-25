module

public import PeriodicBands.ProjectionRangeCoisometry
public import PeriodicBands.OriginalAffineSubspaceSmallBall

/-! # Original independent row laws and an arbitrary orthogonal quotient -/

@[expose] public section
noncomputable section
open MeasureTheory Matrix ContinuousLinearMap
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

def originalAffineRow {k : ℕ} (θ : Fin k → ℝ) (b : Fin k → ℂ) (x : Fin k → ℝ) :
    EuclideanSpace ℂ (Fin k) := WithLp.toLp 2 (fun j => ((θ j * x j : ℝ) : ℂ) + b j)

theorem originalAffineRow_continuous {k : ℕ} (θ : Fin k → ℝ) (b : Fin k → ℂ) :
    Continuous (originalAffineRow θ b) := by
  unfold originalAffineRow
  fun_prop

theorem FixedEntryConcentration.orthogonal_projection_smallBall {F : Type*} {laws : F → RealEntryLaw}
    {ell δ p : ℝ} (hSmall : FixedEntryConcentration laws ell δ p)
    {k : ℕ} (hk : 0 < k) (tags : Fin k → F) (θ : Fin k → ℝ) (hθ : ∀ j, ell ≤ θ j)
    (b : Fin k → ℂ) (R : EuclideanSpace ℂ (Fin k) →L[ℂ] EuclideanSpace ℂ (Fin k))
    (hR : IsStarProjection R) :
    (Measure.pi (fun j => (laws (tags j)).law)).real
      {x : Fin k → ℝ | ‖R (originalAffineRow θ b x)‖ < δ / k} ≤
        p ^ Module.finrank ℂ R.range := by
  obtain ⟨P, hP, hNorm⟩ := starProjection_coisometry_representation R hR
  have h := hSmall.coisometry_smallBall hk tags θ hθ P hP (P *ᵥ b)
  have hEq (x : Fin k → ℝ) :
      ‖complexAffineVector P (P *ᵥ b) (fun j => θ j * x j)‖ =
        ‖R (originalAffineRow θ b x)‖ := by
    rw [← hNorm]
    congr 1
    ext i
    change (P *ᵥ (fun j => ((θ j * x j : ℝ) : ℂ))) i + (P *ᵥ b) i = _
    exact (congrFun (Matrix.mulVec_add P (fun j => ((θ j * x j : ℝ) : ℂ)) b) i).symm
  simpa only [hEq] using h

end PeriodicBands
