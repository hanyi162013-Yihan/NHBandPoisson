module

public import NHBandPoisson.OpenPathTwoFifthsBoundaryWindowLimit
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-! The two ends of the limiting Gaussian window are independent. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace NHBandPoisson

def openPathBoundaryWindowSide (d : ℕ) (s : Fin 2) :
    EuclideanSpace ℝ (Fin 2 × Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  gaussianCoordinateMap (fun j ↦ (s, j))

def openPathTwoFifthsBoundarySideCovariance (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j ↦ openPathTwoFifthsHalfLineGreen i j

def openPathTwoFifthsBoundarySideMean (d : ℕ) (a : ℝ) : EuclideanSpace ℝ (Fin d) :=
  openPathBoundaryWindowSide d 0 (openPathTwoFifthsBoundaryWindowMean d a)

theorem indepFun_openPathTwoFifthsBoundaryWindowSide (d : ℕ) (a : ℝ) :
    IndepFun (openPathBoundaryWindowSide d 0) (openPathBoundaryWindowSide d 1)
      (multivariateGaussian (openPathTwoFifthsBoundaryWindowMean d a)
        (openPathTwoFifthsBoundaryWindowCovariance d)) := by
  let μ := multivariateGaussian (openPathTwoFifthsBoundaryWindowMean d a)
    (openPathTwoFifthsBoundaryWindowCovariance d)
  let L := (openPathBoundaryWindowSide d 0).prod (openPathBoundaryWindowSide d 1)
  let C := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)
  have hLaw : HasGaussianLaw (fun x ↦ (fun j : Fin d ↦ x (0, j), fun j : Fin d ↦ x (1, j))) μ := by
    let : IsGaussian μ := by unfold μ; infer_instance
    exact (IsGaussian.hasGaussianLaw_id.map_fun L).map_equiv (C.prodCongr C)
  have hI := hLaw.indepFun_of_covariance_eval fun i j ↦ by
    rw [covariance_eval_multivariateGaussian (posSemidef_openPathTwoFifthsBoundaryWindowCovariance d)]
    simp [openPathTwoFifthsBoundaryWindowCovariance]
  exact hI.comp (by fun_prop : Measurable (WithLp.toLp 2 : (Fin d → ℝ) → _))
    (by fun_prop : Measurable (WithLp.toLp 2 : (Fin d → ℝ) → _))

theorem map_openPathTwoFifthsBoundaryWindowLaw_side (d : ℕ) (s : Fin 2) (a : ℝ) :
    (multivariateGaussian (openPathTwoFifthsBoundaryWindowMean d a)
      (openPathTwoFifthsBoundaryWindowCovariance d)).map (openPathBoundaryWindowSide d s) =
      multivariateGaussian (openPathTwoFifthsBoundarySideMean d (if s = 0 then a else -a))
        (openPathTwoFifthsBoundarySideCovariance d) := by
  rw [openPathBoundaryWindowSide, multivariateGaussian_map_gaussianCoordinateMap _
    (posSemidef_openPathTwoFifthsBoundaryWindowCovariance d)]
  congr 1
  · ext i
    fin_cases s <;>
      simp [openPathTwoFifthsBoundarySideMean, openPathBoundaryWindowSide,
        gaussianCoordinateMap_apply, openPathTwoFifthsBoundaryWindowMean]
  · ext i j
    simp [openPathTwoFifthsBoundarySideCovariance, openPathTwoFifthsBoundaryWindowCovariance]

theorem map_openPathTwoFifthsBoundaryWindowLaw_sides (d : ℕ) (a : ℝ) :
    (multivariateGaussian (openPathTwoFifthsBoundaryWindowMean d a)
      (openPathTwoFifthsBoundaryWindowCovariance d)).map
        (fun x ↦ (openPathBoundaryWindowSide d 0 x, openPathBoundaryWindowSide d 1 x)) =
      (multivariateGaussian (openPathTwoFifthsBoundarySideMean d a)
        (openPathTwoFifthsBoundarySideCovariance d)).prod
      (multivariateGaussian (openPathTwoFifthsBoundarySideMean d (-a))
        (openPathTwoFifthsBoundarySideCovariance d)) := by
  rw [(indepFun_openPathTwoFifthsBoundaryWindowSide d a).map_prod_eq_prod_map_map
    (openPathBoundaryWindowSide d 0).continuous.measurable.aemeasurable
    (openPathBoundaryWindowSide d 1).continuous.measurable.aemeasurable,
    map_openPathTwoFifthsBoundaryWindowLaw_side, map_openPathTwoFifthsBoundaryWindowLaw_side]
  simp

end NHBandPoisson
