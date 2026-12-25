module

public import NHBandPoisson.CrossoverConeSpectralEulerSmooth
public import NHBandPoisson.CrossoverCholeskyFrameCoordinates
public import NHBandPoisson.CrossoverFreeConeTerminalTransition
public import NHBandPoisson.CrossoverFreeCholeskyEndpointSemigroup

/-! The actual free cone step in the same Euclidean Cholesky
coordinates used for the Gaussian Euler approximation. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.Elementwise ProbabilityTheory

namespace NHBandPoisson

local notation "K[" k "]" => GinibreHermitianComponent k
local notation "E[" k "]" => EuclideanSpace ℝ K[k]
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "V[" k "]" => Fin k → ℝ
local notation "Y[" k "]" => crossoverCholeskyEndpointSpace k

def crossoverCholeskyEulerCoordinates (k : ℕ) (p : Y[k]) : E[k+1] :=
  WithLp.toLp 2 (ginibreHermitianTangentComponent (crossoverCholeskyFrameCoordinates k p))

theorem measurable_crossoverCholeskyEulerCoordinates (k : ℕ) :
    Measurable (crossoverCholeskyEulerCoordinates k) := by
  unfold crossoverCholeskyEulerCoordinates
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : K[k+1] ↦ ℝ)).symm.continuous.measurable.comp
  apply measurable_pi_iff.mpr
  intro d
  exact (ginibreHermitianTangentComponentLinear d).toContinuousLinearMap.continuous.measurable.comp
    (measurable_crossoverCholeskyFrameCoordinates k)

theorem crossoverCholeskyGaussianIncrement_crossoverCholeskyEulerCoordinates (k : ℕ) (p : Y[k]) :
    crossoverCholeskyGaussianIncrement (WithLp.ofLp (crossoverCholeskyEulerCoordinates k p)) =
      (crossoverCholeskyStateFromEndpoints k p).2 := by
  unfold crossoverCholeskyEulerCoordinates crossoverCholeskyGaussianIncrement
  rw [WithLp.ofLp_toLp,ginibreHermitianTangentOfComponents_component,
    ginibreFrameTriangular_crossoverCholeskyFrameCoordinates]

/-- The actual free Cholesky increment law in orthonormal coordinates,
with the Weyl diagonal drift. -/
def crossoverFreeWeylEulerCoordinateLaw (T : ℝ) (k : ℕ) : ProbabilityMeasure E[k+1] :=
  let v (i : ℕ) := ((k : ℝ) - 2 * i) / 4
  (crossoverFreeCholeskyCoordinateLaw T v k).map (crossoverCholeskyEulerCoordinates k)

theorem crossoverFreeWeylEulerCoordinateLaw_map_increment {T : ℝ} (hT : 0 < T) (k : ℕ) :
    let v (i : ℕ) := ((k : ℝ) - 2 * i) / 4
    (crossoverFreeWeylEulerCoordinateLaw T k).map
      (fun u ↦ crossoverCholeskyGaussianIncrement (WithLp.ofLp u)) =
      crossoverFreeCholeskyTerminalLaw hT v k := by
  intro v
  let F (u : E[k+1]) := crossoverCholeskyGaussianIncrement (WithLp.ofLp u)
  have hF : Measurable F := by
    have hA : Continuous (ginibreFrameTriangular (k := k+1)) :=
      continuous_ginibreFrameTriangular_allRanks
    have hTangent : Measurable (ginibreHermitianTangentOfComponents (k := k+1)) :=
      measurable_ginibreHermitianTangentOfComponents
    exact hA.measurable.comp (hTangent.comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : K[k+1] ↦ ℝ)).continuous.measurable)
  have hMap := crossoverFreeCholeskyCoordinateLaw_map_matrix hT v k
  rw [← hMap]
  apply ProbabilityMeasure.toMeasure_injective
  simp only [crossoverFreeWeylEulerCoordinateLaw,ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map hF (measurable_crossoverCholeskyEulerCoordinates k)]
  congr 1
  funext p
  exact crossoverCholeskyGaussianIncrement_crossoverCholeskyEulerCoordinates k p

theorem crossoverFreeWeylEulerCoordinateLaw_map_diagonal_gram {T : ℝ} (hT : 0 < T) (k : ℕ)
    (x : V[k+1]) :
    let A := Matrix.diagonal (fun i ↦ (Real.exp (x i / 2) : ℂ))
    (crossoverFreeWeylEulerCoordinateLaw T k).map (fun u ↦ crossoverConeDiagonalIncrementGram x (WithLp.ofLp u)) =
      (crossoverFreeWeylConeTerminalLaw hT k).map (fun P ↦ (A * P) * Aᴴ) := by
  intro A
  let F (u : E[k+1]) := crossoverCholeskyGaussianIncrement (WithLp.ofLp u)
  let G (B : M[k+1]) := B * Bᴴ
  let C (P : M[k+1]) := (A * P) * Aᴴ
  have hF : Measurable F := by
    exact continuous_ginibreFrameTriangular_allRanks.measurable.comp
      (measurable_ginibreHermitianTangentOfComponents.comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : K[k+1] ↦ ℝ)).continuous.measurable)
  have hG : Measurable G := (continuous_id.matrix_mul continuous_id.matrix_conjTranspose).measurable
  have hC : Measurable C := ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).measurable
  rw [crossoverFreeWeylConeTerminalLaw_eq_gram_map,← crossoverFreeWeylEulerCoordinateLaw_map_increment hT k]
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  change (crossoverFreeWeylEulerCoordinateLaw T k : Measure E[k+1]).map _ =
    ((((crossoverFreeWeylEulerCoordinateLaw T k : Measure E[k+1]).map F).map G).map C)
  rw [Measure.map_map hC hG,Measure.map_map (hC.comp hG) hF]
  congr 1
  funext u
  change (A * F u) * (A * F u)ᴴ = (A * (F u * (F u)ᴴ)) * Aᴴ
  simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]

end NHBandPoisson
