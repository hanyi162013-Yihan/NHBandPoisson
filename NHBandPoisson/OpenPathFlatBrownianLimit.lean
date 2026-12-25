module

public import NHBandPoisson.OpenPathBoundaryInverseControl
public import NHBandPoisson.OpenPathFlatEndpointVariance
public import NHBandPoisson.QuadraticOpenBulkPrefixPath
public import NHBandPoisson.QuadraticOpenBulkBrownianScaling

/-! The two exact endpoint corrections do not affect the Brownian scaling
limit of the Gaussian cumulative path. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators Matrix

namespace NHBandPoisson

open PlanarPoissonSample

def openPathQuadraticInterpolatedLaw {n : ℕ} (W : ℝ) (H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    ProbabilityMeasure C(unitInterval, ℝ) :=
  let μ := multivariateGaussian 0 (W⁻¹ • H⁻¹)
  let T := quadraticOpenInterpolatedPath n (Real.sqrt (W / ((n + 1 : ℕ) : ℝ)))
  let _ : IsProbabilityMeasure μ := by unfold μ; infer_instance
  observationLaw μ T.continuous.measurable

theorem tendsto_openPathQuadraticInterpolatedLaw_of_rank_one
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (W : ℕ → ℝ) (hW : ∀ n, 0 < W n)
    (A B : ∀ n, Matrix (Fin (k n + 1)) (Fin (k n + 1)) ℝ)
    (hA : ∀ n, (A n).PosDef) (hB : ∀ n, (B n).PosDef) (R S : ℝ)
    (hRank : ∀ n, ∃ (v : Fin (k n + 1) → ℝ) (t : ℝ),
      (B n)⁻¹ - (A n)⁻¹ = t • Matrix.vecMulVec v v ∧ (∑ i, |v i|) ≤ R ∧ |t| ≤ S)
    (P : ProbabilityMeasure C(unitInterval, ℝ))
    (hP : Tendsto (fun n ↦ openPathQuadraticInterpolatedLaw (W n) (A n)) atTop (𝓝 P)) :
    Tendsto (fun n ↦ openPathQuadraticInterpolatedLaw (W n) (B n)) atTop (𝓝 P) := by
  choose v t he hv ht using hRank
  choose μ F G hμ hF hG hLeft hRight hNear using fun n ↦
    exists_gaussianPathCoupling_of_rank_one (hW n)
      (hA n).inv.posSemidef (hB n).inv.posSemidef (v n) (he n) (hv n) (ht n)
      (quadraticOpenInterpolatedPath (k n) (Real.sqrt (W n / ((k n + 1 : ℕ) : ℝ))))
      (norm_quadraticOpenInterpolatedPath_le_sum_abs (Real.sqrt_nonneg _))
  let : ∀ n, IsProbabilityMeasure (μ n) := hμ
  have hFirst : Tendsto (fun n ↦ observationLaw (μ n) (hF n)) atTop (𝓝 P) :=
    hP.congr fun n ↦ by
      apply ProbabilityMeasure.toMeasure_injective
      exact (hLeft n).symm
  have hClose (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n ↦ (μ n).real {p | ε < dist (F n p) (G n p)}) atTop (𝓝 0) := by
    have hL : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n ↦ Nat.le_succ (k n)) hk)
    let D := R ^ 2 * S / ε ^ 2
    have hD : Tendsto (fun n ↦ D / ((k n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using (tendsto_inv_atTop_zero.comp hL).const_mul D
    exact squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ hNear n ε hε) hD
  exact (tendsto_observationLaw_of_dist_tendsto_zero μ hF hG hFirst hClose).congr fun n ↦
    by
      apply ProbabilityMeasure.toMeasure_injective
      exact hRight n

def openPathFlatQuadraticPathLaw (q W : ℝ) (n : ℕ) : ProbabilityMeasure C(unitInterval, ℝ) :=
  openPathQuadraticInterpolatedLaw W (openPathFlatPrecision q n)

/-- Under the exact flat Hessian, the square-root-width over length scaling
gives the Brownian path with covariance coefficient three over twice the
bulk gap, for every positive width schedule. -/
theorem tendsto_openPathFlatQuadraticPathLaw_scaledBrownian {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (W : ℕ → ℝ) (hW : ∀ n, 0 < W n) :
    Tendsto (fun n ↦ openPathFlatQuadraticPathLaw q (W n) (k n)) atTop
      (𝓝 (poissonSwitchBrownianPathLaw.map (fun f ↦ quadraticRingBridgeScale q • f))) := by
  let A (n : ℕ) := quadraticOpenBulkPrecision q (k n)
  let B (n : ℕ) := openPathBoundaryInterpolatedPrecision q (k n) 1 0
  let C (n : ℕ) := openPathFlatPrecision q (k n)
  let P := poissonSwitchBrownianPathLaw.map (fun f ↦ quadraticRingBridgeScale q • f)
  have hA (n : ℕ) : (A n).PosDef := posDef_quadraticOpenBulkPrecision hq hq' (k n)
  have hB (n : ℕ) : (B n).PosDef :=
    posDef_openPathBoundaryInterpolatedPrecision hq hq' (by norm_num) le_rfl le_rfl (by norm_num) (k n)
  have hC (n : ℕ) : (C n).PosDef := posDef_openPathFlatPrecision hq hq' (k n)
  have hBase : Tendsto (fun n ↦ openPathQuadraticInterpolatedLaw (W n) (A n)) atTop (𝓝 P) := by
    refine (tendsto_quadraticOpenBulkDriftRemovedPathLaw_scaledBrownian hq hq' k hk W hW).congr fun n ↦ ?_
    apply ProbabilityMeasure.toMeasure_injective
    exact (quadraticOpenBulkIncrementLaw_map_interpolatedPath hq hq' (hW n) (k n)).symm
  choose u v s t hAB hBC hu hv hs ht using fun n ↦ exists_openFlatInverseBoundaryUpdates hq hq' (k n)
  have hMid := tendsto_openPathQuadraticInterpolatedLaw_of_rank_one k hk W hW A B hA hB
    (openBulkInverseL1Bound q) (exactBoundaryInverseCoefficientBound q)
    (fun n ↦ ⟨u n, s n, hAB n, hu n, hs n⟩) P hBase
  exact tendsto_openPathQuadraticInterpolatedLaw_of_rank_one k hk W hW B C hB hC
    (openFirstBoundaryInverseL1Bound q) (exactBoundaryInverseCoefficientBound q)
    (fun n ↦ ⟨v n, t n, hBC n, hv n, ht n⟩) P hMid

end NHBandPoisson
