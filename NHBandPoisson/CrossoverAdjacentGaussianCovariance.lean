module

public import NHBandPoisson.CrossoverCyclicShearRegressionBound
public import NHBandPoisson.CrossoverCyclicComplexDriverLimit
public import NHBandPoisson.CrossoverScalarUnpinnedCovarianceLimit

/-! The stationary two-site covariance has the same variance at
both sites and the adjacent cyclic covariance off the diagonal. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory

namespace NHBandPoisson

def crossoverFrameAdjacentSite {L : ℕ} (i : Fin L) (a : Fin 2) : Fin L :=
  if a = 0 then i else (finRotate L).symm i

def crossoverAdjacentCovarianceMatrix (v c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun a b ↦ if a = b then v else c

theorem crossoverFlatScorePrecision_inv_eq_filter_covariance
    {q δ : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hBulk : q ≤ 1 - δ)
    {n : ℕ} (hn : 1 ≤ n) (i j : Fin (n + 1)) :
    (flatScorePrecision q (n + 1))⁻¹ i j =
      covariance (crossoverScalarFilterDual (crossoverScalarARWeight q (n + 1)) i)
        (crossoverScalarFilterDual (crossoverScalarARWeight q (n + 1)) j)
        (stdGaussian (EuclideanSpace ℝ (Fin (n + 1)))) := by
  have h := ginibreCyclicComplexRowCovariance_one_apply_filter hq hδ hδ' hBulk hn i j
  rw [ginibreCyclicComplexRowCovariance_eq_map_real n hq hδ hBulk, inv_one, one_smul] at h
  exact Complex.ofReal_injective h

theorem crossoverFlatScorePrecision_inv_adjacent_submatrix
    {q δ : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hBulk : q ≤ 1 - δ)
    {n : ℕ} (hn : 1 ≤ n) (i : Fin (n + 1)) :
    let L := n + 1
    let w := crossoverScalarARWeight q L
    ((flatScorePrecision q L)⁻¹).submatrix (crossoverFrameAdjacentSite i)
      (crossoverFrameAdjacentSite i) =
      crossoverAdjacentCovarianceMatrix (crossoverScalarFilterVariance L w)
        (crossoverScalarFilterAdjacentCovariance L w) := by
  intro L w
  have hDiag (j : Fin L) :
      (flatScorePrecision q L)⁻¹ j j = crossoverScalarFilterVariance L w := by
    rw [crossoverFlatScorePrecision_inv_eq_filter_covariance hq hδ hδ' hBulk hn,
      covariance_self (crossoverScalarFilterDual w j).continuous.measurable.aemeasurable,
      variance_crossoverScalarFilterDual]
  have hPrev : (flatScorePrecision q L)⁻¹ ((finRotate L).symm i) i =
      crossoverScalarFilterAdjacentCovariance L w := by
    rw [crossoverFlatScorePrecision_inv_eq_filter_covariance hq hδ hδ' hBulk hn,
      covariance_crossoverScalarFilterDual_adjacent]
  have hNext : (flatScorePrecision q L)⁻¹ i ((finRotate L).symm i) =
      crossoverScalarFilterAdjacentCovariance L w := by
    rw [crossoverFlatScorePrecision_inv_eq_filter_covariance hq hδ hδ' hBulk hn,
      covariance_comm, covariance_crossoverScalarFilterDual_adjacent]
  rw [finRotate_symm_apply] at hPrev hNext
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [crossoverFrameAdjacentSite, crossoverAdjacentCovarianceMatrix, hDiag, hPrev, hNext]

end NHBandPoisson
