module

public import NHBandPoisson.CrossoverCenterPhysicalDeterminantMeasurable

/-! On a regular chart the normalized determinant is exponentially
bounded in the total quadratic increment energy. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "F[" k "]" => Fin (k+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "P[" k "]" => Matrix (F[k]×F[k]) (F[k]×F[k]) ℂ
local notation "X[" k "]" => HermitianMatrixCoordinates (k+1)

set_option maxHeartbeats 7000000 in
theorem exists_norm_crossoverCenterPhysicalEdgeRatioPhaseRemoved_le_energy (k : ℕ) :
    ∃ C δ : ℝ,0≤C ∧ 0<δ ∧ ∀ (l : ℕ), 3≤l+1 →
      ∀ (x : J[l]→X[k]) (Y : J[l]→M[k]),
      ginibreOrderedFinProduct (ginibreFrameTriangularUnit ∘ x)=1 →
      ∀ (r : J[l]→ℝ), (∀ i,0≤r i ∧ r i≤δ) → (∀ i,‖Y i‖≤r i) →
      (∀ i,ginibreFrameCoordinateSize (x ((finRotate (l+1)).symm i))≤r i) →
      (∀ i,ginibreFrameCoordinateSize (x i)≤r i) →
      (∀ i,ginibreFrameCoordinateSize (x (finRotate (l+1) i))≤r i) →
      ‖crossoverCenterPhysicalEdgeRatioPhaseRemoved x Y‖≤Real.exp (C*∑ i,(r i)^2) := by
  obtain ⟨_,C,δ,_,hC,hδ,H⟩ := exists_crossoverCenterPhysicalDeterminant_quadratic_error_withEnergyBound k
  refine ⟨C,δ,hC,hδ,?_⟩
  intro l hl x Y hClosed r hr hY hxPrev hxHere hxNext
  obtain ⟨_,_,_,u,hu,hSize⟩ := H l hl x Y r hδ.le le_rfl hr hY hxPrev hxHere hxNext
  let G := ginibreFlatAugmentedSiteEdge (l+1) 0
  let A := G ⊗ₖ (1:P[k])
  let B := ∑ j,(crossoverCenterPhysicalTensorTerms x Y j).linear
  let p := (A⁻¹*B).trace
  have hP : p=(((k+1:ℕ):ℂ)/2)*(-Complex.I)*(∑ i,(Y i).trace) := by
    unfold p B
    rw [sum_linear_crossoverCenterPhysicalTensorTerms,Matrix.mul_add,Matrix.trace_add,
      trace_ginibreCenterInverse_mul_positiveMatrixLinear_of_closed_triangular x hClosed,zero_add]
    exact trace_ginibreCenterInverse_mul_angularLinear Y
  have hG : IsUnit G.det := (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le l 0
    (by norm_num : (0:ℝ)<1) (by simp)).1
  have hA : A.det≠0 := (ginibreKronecker_one_det_inv G hG).1.ne_zero
  have hRatio : crossoverCenterPhysicalEdgeRatio x Y=Complex.exp u := by
    unfold crossoverCenterPhysicalEdgeRatio
    change _/A.det=_
    change _=A.det*Complex.exp u at hu
    rw [hu,mul_div_cancel_left₀ _ hA]
  have hExact : crossoverCenterPhysicalEdgeRatioPhaseRemoved x Y=Complex.exp (u-p) := by
    rw [crossoverCenterPhysicalEdgeRatioPhaseRemoved,hRatio,← hP,Complex.exp_sub]
  rw [hExact,Complex.norm_exp]
  exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans hSize)

end NHBandPoisson
