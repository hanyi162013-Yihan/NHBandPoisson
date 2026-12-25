module

public import NHBandPoisson.GinibreFrameClosingRow
public import NHBandPoisson.GinibreFrameClosingMeasurable
public import NHBandPoisson.GinibreFrameRankArray

/-! The successive upper-row shifts and their exact product Jacobian. -/

@[expose] public noncomputable section

open MeasureTheory Matrix
open scoped ENNReal

namespace NHBandPoisson

variable {n : ℕ}

def ginibreFrameClosingRowJacobian {k : ℕ}
    (a : Fin n → ℝ) (x : Fin n → HermitianMatrixCoordinates k) : ℝ≥0∞ :=
  ENNReal.ofReal ((Complex.normSq (ginibreFrameMeanWeight (ginibreFrameClosingRowWeight a x)).det)⁻¹)

theorem measurable_ginibreFrameClosingRowJacobian {k : ℕ} :
    Measurable (fun p : (Fin n → ℝ) × (Fin n → HermitianMatrixCoordinates k) ↦
      ginibreFrameClosingRowJacobian p.1 p.2) := by
  let E := (Fin n → ℝ) × (Fin n → HermitianMatrixCoordinates k)
  have hS : Measurable (fun p : E ↦ ∑ i, ginibreFrameClosingRowWeight p.1 p.2 i) := by
    apply Measurable.of_eval_matrix
    intro i j
    simp only [Matrix.sum_apply]
    exact Finset.measurable_fun_sum _ (fun t _ ↦ (measurable_ginibreFrameClosingRowWeight t).eval_matrix)
  have hB : Measurable (fun p : E ↦ ginibreFrameMeanWeight (ginibreFrameClosingRowWeight p.1 p.2)) := by
    unfold ginibreFrameMeanWeight
    exact (measurable_const_smul (Complex.ofReal ((n+1:ℝ)⁻¹))).comp hS
  have hD := (continuous_id.matrix_det.measurable : Measurable
    (fun A : Matrix (Fin k) (Fin k) ℂ ↦ A.det)).comp hB
  exact ((Complex.continuous_normSq.measurable.comp hD).inv).ennreal_ofReal

def ginibreFrameSuccessiveClosure (n : ℕ) : (k : ℕ) → (Fin n → HermitianMatrixCoordinates k) →
    (Fin n → HermitianMatrixCoordinates k) × ℝ≥0∞
  | 0, x => (x,1)
  | k+1, y =>
    let p := ginibreFrameRankReadout y
    let c := ginibreFrameSuccessiveClosure n k p.1
    let a := p.2.1
    let z := ginibreFrameClosingUpperRowShift a c.1 p.2.2
    (ginibreFrameRankAssemble c.1 a z,c.2*ginibreFrameClosingRowJacobian a c.1)

theorem ginibreFrameSuccessiveClosure_assemble {k : ℕ}
    (x : Fin n → HermitianMatrixCoordinates k) (a : Fin n → ℝ) (z : Fin n → Fin k → ℂ) :
    ginibreFrameSuccessiveClosure n (k+1) (ginibreFrameRankAssemble x a z) =
      let c := ginibreFrameSuccessiveClosure n k x
      (ginibreFrameRankAssemble c.1 a (ginibreFrameClosingUpperRowShift a c.1 z),
        c.2*ginibreFrameClosingRowJacobian a c.1) := by
  rw [ginibreFrameSuccessiveClosure,ginibreFrameRankReadout_assemble]

theorem measurable_ginibreFrameSuccessiveClosure (n k : ℕ) :
    Measurable (ginibreFrameSuccessiveClosure n k) := by
  induction k with
  | zero => exact measurable_id.prodMk measurable_const
  | succ k ih =>
    let P := Fin n → HermitianMatrixCoordinates (k+1)
    let r := ginibreFrameRankReadout (k:=k) (n:=n)
    let c (y : P) := ginibreFrameSuccessiveClosure n k (r y).1
    let a (y : P) := (r y).2.1
    let z (y : P) := (r y).2.2
    have hr : Measurable r := measurable_ginibreFrameRankReadout
    have hc : Measurable c := ih.comp hr.fst
    have ha : Measurable a := hr.snd.fst
    have hz : Measurable z := hr.snd.snd
    let I (y : P) : (Fin n → ℝ) × ((Fin n → HermitianMatrixCoordinates k) × (Fin n → Fin k → ℂ)) :=
      (a y,((c y).1,z y))
    let shift (p : (Fin n → ℝ) × ((Fin n → HermitianMatrixCoordinates k) × (Fin n → Fin k → ℂ))) :=
      ginibreFrameClosingUpperRowShift p.1 p.2.1 p.2.2
    let J (y : P) : (Fin n → ℝ) × (Fin n → HermitianMatrixCoordinates k) := (a y,(c y).1)
    let jac (p : (Fin n → ℝ) × (Fin n → HermitianMatrixCoordinates k)) :=
      ginibreFrameClosingRowJacobian p.1 p.2
    have hI : Measurable I := ha.prodMk (hc.fst.prodMk hz)
    have hShift : Measurable shift := measurable_ginibreFrameClosingUpperRowShift
    have hZ : Measurable (shift ∘ I) := hShift.comp hI
    have hJ' : Measurable J := ha.prodMk hc.fst
    have hJac : Measurable jac := measurable_ginibreFrameClosingRowJacobian
    have hJ : Measurable (jac ∘ J) := hJac.comp hJ'
    have hAssemble := measurePreserving_ginibreFrameRankAssemble (k:=k) (n:=n) |>.measurable
    change Measurable (fun y : P ↦ ginibreFrameSuccessiveClosure n (k+1) y)
    simp only [ginibreFrameSuccessiveClosure]
    exact (hAssemble.comp (hc.fst.prodMk (ha.prodMk hZ))).prodMk (hc.snd.mul hJ)

theorem ginibreFrameSuccessiveClosure_diag (n k : ℕ) (x : Fin n → HermitianMatrixCoordinates k)
    (i : Fin n) :
    ((ginibreFrameSuccessiveClosure n k x).1 i).1=(x i).1 := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    let r := ginibreFrameRankReadout x
    let c := ginibreFrameSuccessiveClosure n k r.1
    have hY : (ginibreFrameSuccessiveClosure n (k+1) x).1 i =
        (hermitianLastCoordinateSplitEquiv k).symm
          (r.2.1 i,(ginibreFrameClosingUpperRowShift r.2.1 c.1 r.2.2 i,c.1 i)) := by
      unfold ginibreFrameSuccessiveClosure
      rfl
    have hr := (hermitianLastCoordinateSplitEquiv k).apply_symm_apply
      (r.2.1 i,(ginibreFrameClosingUpperRowShift r.2.1 c.1 r.2.2 i,c.1 i))
    rw [← hY,hermitianLastCoordinateSplitEquiv_apply] at hr
    funext j
    refine Fin.lastCases ?_ (fun b ↦ ?_) j
    · exact congrArg Prod.fst hr
    · have hR : (r.1 i).1 b=(x i).1 b.castSucc := by
        change ((hermitianLastCoordinateSplitEquiv k (x i)).2.2).1 b=(x i).1 b.castSucc
        rw [hermitianLastCoordinateSplitEquiv_apply]
      exact (congrArg (fun p : ℝ × ((Fin k → ℂ) × HermitianMatrixCoordinates k) ↦ p.2.2.1 b) hr).trans
        ((congrFun (ih r.1 i) b).trans hR)

theorem ginibreFrameSuccessiveClosure_jacobian_ne_top (n k : ℕ)
    (x : Fin n → HermitianMatrixCoordinates k) :
    (ginibreFrameSuccessiveClosure n k x).2≠⊤ := by
  induction k with
  | zero => exact ENNReal.one_ne_top
  | succ k ih =>
    unfold ginibreFrameSuccessiveClosure
    exact ENNReal.mul_ne_top (ih _) ENNReal.ofReal_ne_top

end NHBandPoisson
