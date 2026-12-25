module

public import NHBandPoisson.CrossoverFrameSiteNormMoments
public import NHBandPoisson.CrossoverHierarchicalFrameCoupling

/-! The squared error splits into the leading frame error, the
removed diagonal constant mode, and the last-row Gaussian residual. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ComplexOrder

namespace NHBandPoisson

variable {k n : ℕ}
local notation "X" => HermitianMatrixCoordinates k
local notation "U" => (Fin n → X) × (Fin (n + 1) → X)
local notation "Z" => EuclideanSpace ℝ (((Fin n × Fin k) ⊕ Fin k) × Fin 2)

theorem hermitianLastCoordinateSplitEquiv_sub {k : ℕ}
    (x y : HermitianMatrixCoordinates (k + 1)) :
    hermitianLastCoordinateSplitEquiv k (x - y) =
      hermitianLastCoordinateSplitEquiv k x - hermitianLastCoordinateSplitEquiv k y := by
  simp only [hermitianLastCoordinateSplitEquiv_apply, Prod.sub_def, Pi.sub_apply]
  rfl

def crossoverFrameCouplingSiteError (s : ℝ) (x : U) (i : Fin (n + 1)) : ℝ :=
  crossoverFrameSitePowerSum s 2 (ginibreFrameCloseCoordinates x.1 i - x.2 i)

theorem measurable_crossoverFrameCouplingSiteError (s : ℝ) (i : Fin (n + 1)) :
    Measurable (fun x : U ↦ crossoverFrameCouplingSiteError s x i) :=
  (measurable_crossoverFrameSitePowerSum s 2).comp
    ((((measurable_pi_apply i).comp measurable_ginibreFrameCloseCoordinates).comp measurable_fst).sub
      ((measurable_pi_apply i).comp measurable_snd))

theorem crossoverFrameCouplingSiteError_coupledStep
    {K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hK : K.PosDef)
    (s : ℝ) (x : U) (v : EuclideanSpace ℝ (Fin (n + 1))) (z : Z) (i : Fin (n + 1)) :
    let a := crossoverCoupledFreeDiagonal v
    let S := ginibreFrameReindexedRowCovariance (k := k) K
    let A := ginibreFrameClosingGaussianConstraint a x.1
    let P := gaussianConstraintResidual S A
    let R := gaussianMatrixReadout (gaussianComplexMatrixRealification P)
    let e := ginibreFrameFullConditionedRowSiteIndex n k
    crossoverFrameCouplingSiteError s (crossoverHierarchicalFrameCoupledStep K (x, (v, z))) i =
      s ^ 2 * (v i - crossoverScalarFullIncrements a i) ^ 2 +
        s ^ 2 * (∑ b : Fin k × Fin 2, (z (e (i, b)) - R z (e (i, b))) ^ 2) +
        crossoverFrameCouplingSiteError s x i := by
  intro a S A P R e
  let w := ginibreFrameCoupledFreeRow K ((a, x.1), z)
  unfold crossoverFrameCouplingSiteError crossoverHierarchicalFrameCoupledStep
  change crossoverFrameSitePowerSum s 2
      (ginibreFrameCloseCoordinates (ginibreFrameRankAssemble x.1 a w) i -
        ginibreFrameRankAssemble x.2 v.ofLp (crossoverUnrestrictedShear z) i) = _
  rw [crossoverFrameSitePowerSum_split, hermitianLastCoordinateSplitEquiv_sub,
    hermitianLastCoordinateSplitEquiv_ginibreFrameCloseCoordinates_assemble,
    ginibreFrameRankAssemble, MeasurableEquiv.apply_symm_apply]
  change |s * (crossoverScalarFullIncrements a i - v i)| ^ 2 +
    (∑ b : Fin k × Fin 2, |s * ginibreComplexVectorRealification
      ((fun d ↦ ginibreFrameClosedShearRow a x.1 w (i, d)) - crossoverUnrestrictedShear z i) b| ^ 2) +
    crossoverFrameCouplingSiteError s x i = _
  have hRow (b : Fin k × Fin 2) : ginibreComplexVectorRealification
      ((fun d ↦ ginibreFrameClosedShearRow a x.1 w (i, d)) - crossoverUnrestrictedShear z i) b =
      R z (e (i, b)) - z (e (i, b)) := by
    have hc := congrArg (fun u : Z ↦ u (e (i, b)))
      (ginibreFrameFullConditionedRowReadout_coupledFreeRow K hK a x.1 z)
    have hSite : ginibreFrameFullConditionedRowSiteReadout a x.1 w (i, b) = R z (e (i, b)) := hc
    rw [ginibreFrameFullConditionedRowSiteReadout_closedShearRow] at hSite
    rcases b with ⟨b, d⟩
    fin_cases d
    · change (ginibreFrameClosedShearRow a x.1 w (i, b)).re = R z (e (i, b, 0)) at hSite
      change (ginibreFrameClosedShearRow a x.1 w (i, b)).re - z (e (i, b, 0)) = _
      exact congrArg (fun u : ℝ ↦ u - z (e (i, b, 0))) hSite
    · change (ginibreFrameClosedShearRow a x.1 w (i, b)).im = R z (e (i, b, 1)) at hSite
      change (ginibreFrameClosedShearRow a x.1 w (i, b)).im - z (e (i, b, 1)) = _
      exact congrArg (fun u : ℝ ↦ u - z (e (i, b, 1))) hSite
  have hDiag : (crossoverScalarFullIncrements a i - v i) ^ 2 =
      (v i - crossoverScalarFullIncrements a i) ^ 2 := by ring
  have hSquare (b : Fin k × Fin 2) : (R z (e (i, b)) - z (e (i, b))) ^ 2 =
      (z (e (i, b)) - R z (e (i, b))) ^ 2 := by ring
  simp only [hRow, sq_abs, mul_pow, ← Finset.mul_sum, hDiag, hSquare]
  rfl


def crossoverFrameCouplingError (s : ℝ) (x : U) : ℝ :=
  ∑ i, crossoverFrameCouplingSiteError s x i

theorem crossoverFrameCouplingError_nonneg (s : ℝ) (x : U) :
    0 ≤ crossoverFrameCouplingError s x :=
  Finset.sum_nonneg fun _ _ ↦ crossoverFrameSitePowerSum_nonneg _ _ _

theorem measurable_crossoverFrameCouplingError (s : ℝ) :
    Measurable (crossoverFrameCouplingError (k := k) (n := n) s) :=
  Finset.measurable_fun_sum _ fun i _ ↦ measurable_crossoverFrameCouplingSiteError s i

theorem crossoverFrameCouplingError_coupledStep
    {K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hK : K.PosDef)
    (s : ℝ) (x : U) (v : EuclideanSpace ℝ (Fin (n + 1))) (z : Z) :
    let a := crossoverCoupledFreeDiagonal v
    let S := ginibreFrameReindexedRowCovariance (k := k) K
    let A := ginibreFrameClosingGaussianConstraint a x.1
    let P := gaussianConstraintResidual S A
    let R := gaussianMatrixReadout (gaussianComplexMatrixRealification P)
    crossoverFrameCouplingError s (crossoverHierarchicalFrameCoupledStep K (x, (v, z))) =
      s ^ 2 * (∑ i, (v i - crossoverScalarFullIncrements a i) ^ 2) +
        s ^ 2 * (∑ j, (z j - R z j) ^ 2) + crossoverFrameCouplingError s x := by
  intro a S A P R
  unfold crossoverFrameCouplingError
  simp_rw [crossoverFrameCouplingSiteError_coupledStep hK s x v z, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  let e := ginibreFrameFullConditionedRowSiteIndex n k
  have hSum : (∑ i, ∑ b, (z (e (i, b)) - R z (e (i, b))) ^ 2) = ∑ j, (z j - R z j) ^ 2 := by
    calc
      _ = ∑ p : Fin (n + 1) × (Fin k × Fin 2), (z (e p) - R z (e p)) ^ 2 :=
        (Fintype.sum_prod_type (fun p ↦ (z (e p) - R z (e p)) ^ 2)).symm
      _ = _ := e.sum_comp (fun j ↦ (z j - R z j) ^ 2)
  rw [hSum]


theorem sum_adjacent_norm_sq_crossoverFrameCoupling_le
    (s : ℝ) (x : U) (e : Equiv.Perm (Fin (n + 1))) :
    (∑ i, ‖s • (ginibreFrameCloseCoordinates x.1 i - x.2 i,
      ginibreFrameCloseCoordinates x.1 (e i) - x.2 (e i))‖ ^ 2) ≤
      8 * crossoverFrameCouplingError s x := by
  calc
    _ ≤ ∑ i, 2 ^ (2 : ℕ) *
        (crossoverFrameCouplingSiteError s x i + crossoverFrameCouplingSiteError s x (e i)) :=
      Finset.sum_le_sum fun i _ ↦ norm_crossoverFramePair_pow_le
        (ginibreFrameCloseCoordinates x.1 i - x.2 i)
        (ginibreFrameCloseCoordinates x.1 (e i) - x.2 (e i)) s (by decide : 0 < 2)
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib,
        Equiv.sum_comp e (crossoverFrameCouplingSiteError s x)]
      unfold crossoverFrameCouplingError
      ring

end NHBandPoisson
