module

public import NHBandPoisson.GinibrePositiveFrameLocalExpansion
public import NHBandPoisson.GinibreDeterminantTraceBound

/-! The linear traces cancel on the cycle before imposing product closure. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace NHBandPoisson

variable {k L : ℕ}
local notation "M" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ
local notation "U" => Mˣ
local notation "X" => HermitianMatrixCoordinates (k+1)

def ginibrePositiveLeftGramDeviation (g : U) : M := frameMassGram g-1

def ginibrePositiveRightGramDeviation (g : U) : M := (g:M)ᴴ*(g:M)-1

theorem trace_ginibrePositiveGramDeviations (g : U) :
    (ginibrePositiveLeftGramDeviation g).trace = (ginibrePositiveRightGramDeviation g).trace := by
  simp only [ginibrePositiveLeftGramDeviation,ginibrePositiveRightGramDeviation,frameMassGram,Matrix.trace_sub]
  rw [Matrix.trace_mul_comm (g:M) (g:M)ᴴ]

private theorem ginibreInverseFrameGram_eq (g : U) :
    frameMassGram g⁻¹ = ((1:M)+ginibrePositiveRightGramDeviation g)⁻¹ := by
  have h : IsUnit ((g:M).det) := (Matrix.isUnit_iff_isUnit_det _).mp g.isUnit
  have h' : IsUnit ((g:M)ᴴ.det) := by rw [Matrix.det_conjTranspose]; exact h.star
  rw [ginibrePositiveRightGramDeviation,add_sub,add_comm (1:M),add_sub_cancel_right,
    Matrix.mul_inv_rev,frameMassGram,Matrix.coe_units_inv,Matrix.conjTranspose_nonsing_inv]

theorem frameMassIncrementAverage_eq_one_add_ginibrePositiveGramDeviation
    (e : Equiv.Perm (Fin L)) (H : Fin L → U) (i : Fin L) :
    frameMassIncrementAverage e H i =
      (1:M)+ginibrePositiveGramDeviation
        (ginibrePositiveLeftGramDeviation (frameMassIncrement e H i))
        (ginibrePositiveRightGramDeviation (frameMassIncrement e H (e.symm i))) := by
  have hOne : (1/3:ℂ) • (1+1+1:M)=1 := by
    rw [← two_smul ℂ (1:M),show (2:ℂ) • (1:M) + 1 =
      (2:ℂ) • (1:M) + (1:ℂ) • (1:M) by simp,← add_smul,smul_smul]
    norm_num
  unfold frameMassIncrementAverage ginibrePositiveGramDeviation ginibrePositiveLeftGramDeviation
  rw [ginibreInverseFrameGram_eq]
  let P := ((1:M)+ginibrePositiveRightGramDeviation (frameMassIncrement e H (e.symm i)))⁻¹
  let A := frameMassGram (frameMassIncrement e H i)
  change (1/3:ℂ) • (P+1+A) = 1+(1/3:ℂ) • ((P-1)+(A-1))
  calc
    _ = (1/3:ℂ) • ((1+1+1)+((P-1)+(A-1))) := by congr 1; abel
    _ = _ := by rw [smul_add,hOne]

theorem ginibrePositiveLocalAction_eq_frameMassTerm
    (e : Equiv.Perm (Fin L)) (H : Fin L → U) (i : Fin L) (q : ℝ) :
    ginibrePositiveLocalAction q (ginibrePositiveGramDeviation
      (ginibrePositiveLeftGramDeviation (frameMassIncrement e H i))
      (ginibrePositiveRightGramDeviation (frameMassIncrement e H (e.symm i)))) =
      Real.log (frameMassIncrementAverage e H i).det.re +
        q*((frameMassIncrementAverage e H i)⁻¹.trace.re-Fintype.card (Fin (k+1))) := by
  rw [ginibrePositiveLocalAction,← frameMassIncrementAverage_eq_one_add_ginibrePositiveGramDeviation,
    Matrix.trace_sub,Complex.sub_re,Matrix.trace_one]
  simp

theorem abs_frameMassMarkedAction_sub_gramQuadratic
    (e : Equiv.Perm (Fin L)) (H : Fin L → U)
    {q : ℝ} (hq : 0≤q) (hq' : q≤1)
    (hSmall : ∀ i, ‖ginibrePositiveLeftGramDeviation (frameMassIncrement e H i)‖ +
        ‖ginibrePositiveRightGramDeviation (frameMassIncrement e H (e.symm i))‖ ≤ 1/4) :
    let A := fun i ↦ ginibrePositiveLeftGramDeviation (frameMassIncrement e H i)
    let B := fun i ↦ ginibrePositiveRightGramDeviation (frameMassIncrement e H (e.symm i))
    |frameMassMarkedAction (frameMassGram ∘ H) (frameMassThreePointAverage e (frameMassGram ∘ H)) q -
      (((1-q)/3)*(∑ i, ginibreComplexFrobeniusSq (B i)) +
        ((2*q-1)/18)*(∑ i, ginibreComplexFrobeniusSq (A i-B i)))| ≤
      6*(k+1:ℝ)*∑ i, (‖A i‖+‖B i‖)^3 := by
  let A := fun i ↦ ginibrePositiveLeftGramDeviation (frameMassIncrement e H i)
  let B := fun i ↦ ginibrePositiveRightGramDeviation (frameMassIncrement e H (e.symm i))
  have hA (i : Fin L) : (A i).IsHermitian :=
    (frameMassGram_posDef _).isHermitian.sub Matrix.PosDef.one.isHermitian
  have hB (i : Fin L) : (B i).IsHermitian :=
    (Matrix.isHermitian_conjTranspose_mul_self _).sub Matrix.PosDef.one.isHermitian
  have hTrace : (∑ i, (A i).trace.re)=(∑ i, (B i).trace.re) := by
    conv_lhs =>
      rw [← Equiv.sum_comp e.symm (fun i ↦ (A i).trace.re)]
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg Complex.re (trace_ginibrePositiveGramDeviations _)
  have hSq {C : M} (hc : C.IsHermitian) : (C*C).trace.re=ginibreComplexFrobeniusSq C := by
    rw [ginibreComplexFrobeniusSq_eq_trace_re,hc.eq]
  have hQuad :
      (∑ i, ginibrePositiveGramQuadratic q (A i) (B i)) =
        ((1-q)/3)*(∑ i, ginibreComplexFrobeniusSq (B i)) +
        ((2*q-1)/18)*(∑ i, ginibreComplexFrobeniusSq (A i-B i)) := by
    simp_rw [ginibrePositiveGramQuadratic,hSq (hB _),hSq ((hA _).sub (hB _))]
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
      Finset.sum_add_distrib,Finset.sum_sub_distrib,hTrace,sub_self,zero_add]
  dsimp only
  change |frameMassMarkedAction _ _ q -
    (((1-q)/3)*(∑ i, ginibreComplexFrobeniusSq (B i)) +
     ((2*q-1)/18)*(∑ i, ginibreComplexFrobeniusSq (A i-B i)))| ≤
     6*(k+1:ℝ)*∑ i, (‖A i‖+‖B i‖)^3
  rw [← hQuad,frameMassMarkedAction_eq_increments]
  simp_rw [← ginibrePositiveLocalAction_eq_frameMassTerm e H]
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  exact abs_ginibrePositiveLocalAction_sub_gramQuadratic _ _ (hA i) (hB i) hq hq' (hSmall i)

end NHBandPoisson
