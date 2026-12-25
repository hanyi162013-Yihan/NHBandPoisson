module

public import NHBandPoisson.GinibreExponentialHaarDensity

/-! Local change of variables for the unitary exponential chart. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set Filter
open scoped ENNReal Topology

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "U" => ComplexUnitary F
local notation "V" => (F × F → ℝ)

theorem exists_ginibreExponentialChart_haar (k₀ : ℕ) :
    ∃ r : ℝ, 0<r ∧ InjOn (@ginibreHermitianCoordinateExp k₀) (Metric.ball 0 r) ∧
      ∀ s : Set (Fin k₀ × Fin k₀ → ℝ), MeasurableSet s → s ⊆ Metric.ball 0 r →
        MeasurableSet (ginibreHermitianCoordinateExp '' s) ∧
        complexUnitaryHaar (Fin k₀) (ginibreHermitianCoordinateExp '' s) =
          (ginibreCayleyUnitaryMeasure k₀ univ)⁻¹ *
            ∫⁻ x in s, ENNReal.ofReal (ginibreExponentialChartDensity x) := by
  let E := @ginibreHermitianCoordinateExp k₀
  let θ := @ginibreExponentialCayley k₀
  let C := @ginibreCayleyCoordinateUnitary k₀
  let R (u : ComplexUnitary (Fin k₀)) := ginibreHermitianCoordinateReadout k₀
    ((-Complex.I) • ginibreMatrixLogNear u.val)
  have hD : ∀ᶠ x in 𝓝 0, DifferentiableAt ℝ θ x :=
    ((contDiffAt_ginibreExponentialCayley (k:=k₀) 1).eventually (by norm_num)).mono
      (fun _ h ↦ h.differentiableAt (by norm_num))
  have hR : ∀ᶠ x in 𝓝 0, R (E x)=x := eventually_ginibreHermitianCoordinateExp_leftInverse
  have hC : ∀ᶠ x in 𝓝 0, C (θ x)=E x := eventually_ginibreCayleyCoordinateUnitary_exponential
  obtain ⟨r,hr,hBall⟩ := Metric.eventually_nhds_iff_ball.mp (hD.and (hR.and hC))
  have hE : InjOn E (Metric.ball 0 r) := by
    intro x hx y hy he
    rw [← (hBall x hx).2.1,← (hBall y hy).2.1,he]
  have hθ : InjOn θ (Metric.ball 0 r) := by
    intro x hx y hy ht
    apply hE hx hy
    rw [← (hBall x hx).2.2,← (hBall y hy).2.2,ht]
  refine ⟨r,hr,hE,fun s hs hSub ↦ ?_⟩
  have hDeriv (x : Fin k₀ × Fin k₀ → ℝ) (hx : x ∈ s) :
      HasFDerivWithinAt θ (fderiv ℝ θ x) s x :=
    (hBall x (hSub hx)).1.hasFDerivAt.hasFDerivWithinAt
  have hθIm := measurable_image_of_fderivWithin hs hDeriv (hθ.mono hSub)
  have hImage : E '' s=C '' (θ '' s) := by
    rw [Set.image_image]
    exact Set.image_congr (fun x hx ↦ (hBall x (hSub hx)).2.2.symm)
  have hMeasure := measure_ginibreCayleyImage_haar k₀ (θ '' s) hθIm
  change MeasurableSet (E '' s) ∧ _
  rw [hImage]
  refine ⟨measurableEmbedding_ginibreCayleyCoordinateUnitary.measurableSet_image.mpr hθIm,?_⟩
  rw [hMeasure,ginibreCayleyCoordinateMeasure,withDensity_apply _ hθIm,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume : Measure (Fin k₀ × Fin k₀ → ℝ))
      hs hDeriv (hθ.mono hSub)]
  congr 1
  apply setLIntegral_congr_fun hs
  intro x _
  change ENNReal.ofReal |(fderiv ℝ θ x).det| * ginibreCayleyCoordinateDensity (θ x) =
    ENNReal.ofReal (ginibreExponentialChartDensity x)
  unfold ginibreExponentialChartDensity ginibreCayleyCoordinateDensity
  rw [ENNReal.ofReal_mul]
  · exact mul_comm _ _
  · unfold ginibreCayleyDensity
    positivity

end NHBandPoisson
