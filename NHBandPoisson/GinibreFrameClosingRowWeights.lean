module

public import NHBandPoisson.GinibreFrameClosedCoordinates
public import NHBandPoisson.GinibreFrameRankHaarStep

/-! The next closing row uses the prefixes of the already closed leading block. -/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Matrix
open scoped ENNReal ComplexConjugate

namespace NHBandPoisson

variable {k n : ℕ}
local notation "I" => Fin k
local notation "J" => Fin (n+1)
local notation "M" => Matrix I I ℂ
local notation "X" => HermitianMatrixCoordinates k
local notation "V" => (Fin n → I → ℂ)

def ginibreFrameClosingRowLogDiagonal (a : Fin n → ℝ) : J → ℝ :=
  Fin.snoc (fun j ↦ a j/2) (-∑ j, a j/2)

def ginibreFrameClosingRowWeight (a : Fin n → ℝ) (x : Fin n → X) (i : J) : M :=
  ginibreFrameRowPrefixWeight
    (fun j ↦ ginibreFrameTriangularUnit (ginibreFrameCloseCoordinates x j))
    (ginibreFrameClosingRowLogDiagonal a) i

def ginibreFrameClosingRowWeightExponent (a : Fin n → ℝ) (x : Fin n → X) (i : J) (b : I) : ℝ :=
  (∑ j, ginibreFramePrefix (ginibreFrameClosingRowLogDiagonal a) i j) -
    (∑ j, ginibreFramePrefix (fun t ↦ (ginibreFrameCloseCoordinates x t).1 b/2) i j)

theorem ginibreFrameClosingRowWeight_lower_and_diag (a : Fin n → ℝ) (x : Fin n → X) (i : J) :
    (ginibreFrameClosingRowWeight a x i).IsLowerTriangular ∧
      ∀ b, ginibreFrameClosingRowWeight a x i b b =
        Complex.ofReal (Real.exp (ginibreFrameClosingRowWeightExponent a x i b)) := by
  let B (j : J) := ginibreFrameTriangularUnit (ginibreFrameCloseCoordinates x j)
  let d (j : J) (b : I) := (ginibreFrameCloseCoordinates x j).1 b/2
  exact ginibreFrameRowPrefixWeight_lower_and_diag B (ginibreFrameClosingRowLogDiagonal a) d
    (fun j ↦ by simpa only [B,ginibreFrameTriangularUnit_val] using ginibreFrameTriangular_lower _)
    (fun j b ↦ by simp only [B,d,ginibreFrameTriangularUnit_val,ginibreFrameTriangular_diag]) i

theorem ginibreFrameClosingRowWeight_diag_last (a : Fin n → ℝ) (x : Fin n → X) (b : I) :
    ginibreFrameClosingRowWeight a x (Fin.last n) b b =
      Complex.ofReal (Real.exp ((∑ j, a j/2)-(∑ j, (x j).1 b/2))) := by
  rw [(ginibreFrameClosingRowWeight_lower_and_diag a x _).2]
  unfold ginibreFrameClosingRowWeightExponent ginibreFramePrefix
  congr 2
  simp only [ginibreFrameClosingRowLogDiagonal,ginibreFrameCloseCoordinates,Fin.val_last,
    show ∀ i : Fin n, (⟨i.val,by omega⟩ : J)=i.castSucc from fun _ ↦ rfl,Fin.snoc_castSucc]

theorem isUnit_det_sum_ginibreFrameClosingRowWeight (a : Fin n → ℝ) (x : Fin n → X) :
    IsUnit (∑ i, ginibreFrameClosingRowWeight a x i).det := by
  apply isUnit_det_ginibreFrameRowWeight_sum _ (fun i b ↦
    Real.exp (ginibreFrameClosingRowWeightExponent a x i b))
  · exact fun i ↦ (ginibreFrameClosingRowWeight_lower_and_diag a x i).1
  · exact fun i ↦ (ginibreFrameClosingRowWeight_lower_and_diag a x i).2
  · exact fun _ _ ↦ Real.exp_pos _

def ginibreFrameConjugateRow (z : V) : V := fun i ↦ star (z i)

def ginibreFrameClosingUpperRowShift (a : Fin n → ℝ) (x : Fin n → X) (z : V) : V :=
  ginibreFrameConjugateRow
    (ginibreFrameFreeRowShift (ginibreFrameClosingRowWeight a x) (ginibreFrameConjugateRow z))

theorem measurePreserving_ginibreRowConj :
    MeasurePreserving (ginibreFrameConjugateRow (k:=k) (n:=n)) volume volume := by
  have h : MeasurePreserving (star : (I → ℂ) → (I → ℂ)) volume volume :=
    measurePreserving_pi _ _ (fun _ : I ↦ Complex.conjLIE.measurePreserving)
  exact measurePreserving_pi _ _ (fun _ : Fin n ↦ h)

theorem lintegral_ginibreFrameClosingUpperRowShift
    (a : Fin n → ℝ) (x : Fin n → X) {f : V → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z : V, ENNReal.ofReal (Real.exp (∑ i, ginibreFrameHaarLogDensity
        ((hermitianLastCoordinateSplitEquiv k).symm (a i,(z i,x i)))))*f z) =
      ENNReal.ofReal (Real.exp (∑ i, ginibreFrameHaarLogDensity (x i))) *
        (ENNReal.ofReal ((Complex.normSq (ginibreFrameMeanWeight
          (ginibreFrameClosingRowWeight a x)).det)⁻¹) *
          ∫⁻ z, f (ginibreFrameClosingUpperRowShift a x z)) := by
  let E := ginibreFrameClosingRowWeight a x
  let C := ginibreFrameConjugateRow (k:=k) (n:=n)
  have hC : MeasurePreserving C volume volume := measurePreserving_ginibreRowConj
  let F (z : V) := ENNReal.ofReal (Real.exp (∑ i, ginibreFrameHaarLogDensity
    ((hermitianLastCoordinateSplitEquiv k).symm (a i,(z i,x i)))))*f z
  have hW : Measurable (fun z : V ↦ ENNReal.ofReal (Real.exp (∑ i, ginibreFrameHaarLogDensity
      ((hermitianLastCoordinateSplitEquiv k).symm (a i,(z i,x i)))))) :=
    (Real.continuous_exp.measurable.comp (Finset.measurable_fun_sum _ fun i _ ↦
      continuous_ginibreFrameHaarLogDensity.measurable.comp
        ((hermitianLastCoordinateSplitEquiv k).symm.measurable.comp
          (measurable_const.prodMk ((measurable_pi_apply i).prodMk measurable_const))))).ennreal_ofReal
  have hF : Measurable F := hW.mul hf
  have hShift (z : V) : ginibreFrameClosingUpperRowShift a x (C z)=C (ginibreFrameFreeRowShift E z) := by
    have hCC : C (C z)=z := by
      funext i
      exact star_star (z i)
    change C (ginibreFrameFreeRowShift E (C (C z)))=C (ginibreFrameFreeRowShift E z)
    rw [hCC]
  have hS : Measurable (ginibreFrameClosingUpperRowShift a x) := by
    let L := (ginibreFrameFreeRowShift E).restrictScalars ℝ
    exact hC.measurable.comp (L.toContinuousLinearMap.continuous.measurable.comp hC.measurable)
  change (∫⁻ z, F z)=_
  have hFS : Measurable (fun z ↦ f (ginibreFrameClosingUpperRowShift a x z)) := hf.comp hS
  rw [← hC.lintegral_comp hF,← hC.lintegral_comp hFS]
  simp_rw [hShift]
  have hEq (z : V) : F (C z)=ENNReal.ofReal (Real.exp (∑ i, ginibreFrameHaarLogDensity
        ((hermitianLastCoordinateSplitEquiv k).symm (a i,(z i,x i)))))*(f ∘ C) z := by
    simp only [F,ginibreFrameHaarLogDensity_splitLast,Function.comp_apply]
  simp_rw [hEq]
  exact lintegral_ginibreFrameRankHaarStep a x E (isUnit_det_sum_ginibreFrameClosingRowWeight a x)
    (ginibreFrameClosingRowWeight_lower_and_diag a x _).1
    (ginibreFrameClosingRowWeight_diag_last a x) (hf.comp hC.measurable)

end NHBandPoisson
