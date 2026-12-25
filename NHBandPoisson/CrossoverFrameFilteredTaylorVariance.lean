module

public import NHBandPoisson.CrossoverFrameCubicQuarticReduction
public import NHBandPoisson.CrossoverCoordinateFilteredPolynomial

/-! For the unconditioned filtered Gaussian frame, the centered cubic
and quartic sums have variance bounded by a constant times cycle length. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory

namespace NHBandPoisson

local notation "K[" k "]" => GinibreHermitianComponent (k + 1)
local notation "R[" k "," j "]" => Fin j → Fin 2 × K[k]
local notation "U[" k "," L "]" => Fin L × K[k] → ℝ

def crossoverFilteredFrameField {k L : ℕ} (T : Finset ℕ) (w : ℕ → ℝ)
    (u : U[k,L]) (i : Fin L) : HermitianMatrixCoordinates (k + 1) :=
  ginibreHermitianTangentOfComponents (crossoverFilteredCoordinate (finRotate L).symm T w u i)

def crossoverFilteredFrameTaylorMean (k L j : ℕ) (q : ℝ) (T : Finset ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ r : R[k,j], crossoverFrameTaylorCoordinateCoefficient k j q r *
    ∑ i, crossoverFilteredCoordinateMonomialMean (finRotate L).symm T w
      (fun d ↦ (r d).1.val) (fun d ↦ (r d).2) i

theorem integral_sq_crossoverFilteredFrameTaylor_sub_mean_le
    {k L j : ℕ} (hj : j < 5) (q : ℝ) (T : Finset ℕ) (w : ℕ → ℝ) :
    (∫ u : U[k,L], (crossoverCyclicFrameTaylorCoefficient q j (crossoverFilteredFrameField T w u) -
        crossoverFilteredFrameTaylorMean k L j q T w) ^ 2
      ∂Measure.pi (fun _ : Fin L × K[k] ↦ gaussianReal 0 1)) ≤
      (L : ℝ) * crossoverCyclicMonomialVarianceBound j *
        ((∑ r : R[k,j], |crossoverFrameTaylorCoordinateCoefficient k j q r|) *
          (∑ d ∈ T, |w d|) ^ j) ^ 2 := by
  let e := (finRotate L).symm
  let a (r : R[k,j]) (d : Fin j) := (r d).1.val
  let b (r : R[k,j]) (d : Fin j) := (r d).2
  let c := crossoverFrameTaylorCoordinateCoefficient k j q
  have h (u : U[k,L]) :
      crossoverCyclicFrameTaylorCoefficient q j (crossoverFilteredFrameField T w u) -
        crossoverFilteredFrameTaylorMean k L j q T w =
      ∑ r : R[k,j], c r *
        ∑ i, crossoverCenteredFilteredCoordinateMonomial e T w (a r) (b r) i u := by
    simp only [crossoverCyclicFrameTaylorCoefficient, crossoverFilteredFrameTaylorMean]
    simp_rw [crossoverFrameChartTaylorCoefficient_eq_adjacent_monomials q hj,
      crossoverFilteredFrameField, ginibreHermitianTangentComponent_ofComponents]
    rw [Finset.sum_comm]
    simp only [c, e, a, b, crossoverCenteredFilteredCoordinateMonomial_eq_product_sub_mean,
      Finset.sum_sub_distrib, mul_sub, Finset.mul_sum]
  simp_rw [h]
  have hVar := integral_sq_crossoverCenteredFilteredCoordinatePolynomialSum_le
    Finset.univ e T w a b c Finset.univ
  simpa only [Finset.card_univ, Fintype.card_fin] using hVar

end NHBandPoisson
