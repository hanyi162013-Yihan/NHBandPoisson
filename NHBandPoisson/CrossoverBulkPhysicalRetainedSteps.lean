module

public import NHBandPoisson.CrossoverBulkNormalizedReference
public import NHBandPoisson.CrossoverBulkPhysicalSampledComparison
public import NHBandPoisson.CrossoverBulkAngularDecodedMean

/-! The scalar determinant cutoff supplies the shrinking physical
steps used by the sampled border comparison. -/

@[expose] public noncomputable section

open Matrix Set
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin (k+1)
local notation "J" => Fin (l+1)
local notation "G" => ComplexUnitary F
local notation "M" => Matrix F F ℂ
local notation "V" => J×(F×F)→ℝ
local notation "X" => HermitianMatrixCoordinates (k+1)

theorem crossoverBulkRetainedNormalizedChart_physical_steps {Ω : Type*}
    (anchor : Ω→G) (Z : Ω→V) {b : ℝ} (hb : b≤1)
    {z : (J→M)×(Ω×(Fin l→X))}
    (hz : z∈crossoverBulkRetainedNormalizedChart (k:=k) anchor Z b) :
    let γ := crossoverCompactDecodedChartIncrements (Z z.2.1)
    let x := (ginibreFrameQuadraticReadoutEquiv (k+1) l).symm z.2.2
    ginibreOrderedFinProduct γ=1 ∧
    ∀ i,ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i)≤b ∧
      ‖z.1 i-1‖≤b ∧ ‖(γ i).val-1‖≤(Real.exp 1+2)*b := by
  intro γ x
  let e := ginibreFrameQuadraticReadoutEquiv (k+1) l
  have hx : ginibreFrameClosedTangentField x=ginibreFrameCloseCoordinates z.2.2 :=
    congrArg ginibreFrameCloseCoordinates (e.apply_symm_apply z.2.2)
  refine ⟨hz.1,fun i ↦ ?_⟩
  let A := crossoverCenterPhysicalAngularLog (anchor z.2.1) (Z z.2.1)
  have h := crossoverBulkPhysicalChartSize_bounds
    (ginibreFrameCloseCoordinates (k:=k+1) z.2.2) z.1 A i
  have hY : ‖ginibreCyclicCoordinateMatrix (Z z.2.1) i‖≤b := by
    rw [← norm_crossoverCenterPhysicalAngularLog_eq (anchor z.2.1)]
    exact h.2.2.1.1.trans (hz.2 i)
  refine ⟨hx ▸ h.2.2.2.2.1.trans (hz.2 i),h.2.1.trans (hz.2 i),?_⟩
  let Y := ginibreCyclicCoordinateMatrix (Z z.2.1) i
  change ‖ginibreMatrixExponential (Complex.I • Y)-1‖≤(Real.exp 1+2)*b
  have hI : ‖Complex.I • Y‖=‖Y‖ := by rw [norm_smul,Complex.norm_I,one_mul]
  exact (norm_ginibreMatrixExponential_sub_one_le_l2 (Complex.I • Y) (hI.trans_le (hY.trans hb))).trans
    (mul_le_mul_of_nonneg_left (hI.trans_le hY) (by positivity))

end NHBandPoisson
