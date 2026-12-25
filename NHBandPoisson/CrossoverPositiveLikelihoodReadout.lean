module

public import NHBandPoisson.CrossoverDriverTangentReadout
public import NHBandPoisson.CrossoverFrameCubicQuarticReduction
public import NHBandPoisson.CrossoverFrameTaylorCoordinatePolynomial
public import NHBandPoisson.GinibreFrameQuadraticRemainderTransfer

/-! The exact remainder and its low-degree Taylor coefficients are
measurable observations of the closed tangent frame. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

namespace NHBandPoisson

private theorem measurable_crossoverComplexMatrixInv {I : Type*} [Fintype I] [DecidableEq I] :
    Measurable (fun A : Matrix I I ℂ ↦ A⁻¹) := by
  simp_rw [Matrix.inv_def, Ring.inverse_eq_inv]
  exact (measurable_inv.comp continuous_id.matrix_det.measurable).smul continuous_id.matrix_adjugate.measurable

theorem measurable_ginibreFramePairRemainder {k : ℕ} (q : ℝ) :
    Measurable (ginibreFramePairRemainder (k := k) q) := by
  let X := HermitianMatrixCoordinates (k+1)
  let M := Matrix (Fin (k+1)) (Fin (k+1)) ℂ
  have hEntry (i j : Fin (k+1)) : Measurable (fun A : M ↦ A i j) :=
    (measurable_pi_apply j).comp (measurable_pi_apply i)
  let _ : MeasurableAdd₂ M := ⟨measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
    ((hEntry i j).comp measurable_fst).add ((hEntry i j).comp measurable_snd)⟩
  let _ : MeasurableSub₂ M := ⟨measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
    ((hEntry i j).comp measurable_fst).sub ((hEntry i j).comp measurable_snd)⟩
  let g (p : X × X) := ginibreFrameTriangular p.1
  let h (p : X × X) := ginibreFrameTriangular p.2
  have hg : Continuous g := continuous_ginibreFrameTriangular_allRanks.comp continuous_fst
  have hh : Continuous h := continuous_ginibreFrameTriangular_allRanks.comp continuous_snd
  let A (p : X × X) := g p * (g p)ᴴ - 1
  let B (p : X × X) := (h p)ᴴ * h p - 1
  have hA : Continuous A := (hg.matrix_mul hg.matrix_conjTranspose).sub continuous_const
  have hB : Continuous B := (hh.matrix_conjTranspose.matrix_mul hh).sub continuous_const
  have hD : Measurable (ginibreFramePairDeviation (k := k)) := by
    change Measurable (fun p : X × X ↦ (1/3:ℂ) • (((1 + B p)⁻¹ - 1) + A p))
    exact (continuous_const_smul (1/3:ℂ)).measurable.comp
      (((measurable_crossoverComplexMatrixInv.comp (continuous_const.add hB).measurable).sub
      measurable_const).add hA.measurable)
  have hTrace : Measurable (fun x : M ↦ x.trace.re) :=
    (Complex.continuous_re.comp continuous_id.matrix_trace).measurable
  have hDet : Measurable (fun x : M ↦ x.det.re) :=
    (Complex.continuous_re.comp continuous_id.matrix_det).measurable
  have hA' : Measurable (ginibreFramePairAction (k := k) q) := by
    let R (p : X × X) : M := 1 + ginibreFramePairDeviation p
    have hR : Measurable R := measurable_const.add hD
    have hRi : Measurable (fun p : X × X ↦ (R p)⁻¹ - 1) :=
      (measurable_crossoverComplexMatrixInv.comp hR).sub measurable_const
    exact (Real.measurable_log.comp (hDet.comp hR)).add ((hTrace.comp hRi).const_mul _)
  let Y (p : X × X) := hermitianMatrixOfCoordinates p.2
  let E (p : X × X) := hermitianMatrixOfCoordinates p.1 - Y p
  have hY : Continuous Y := (continuous_hermitianMatrixOfCoordinates _).comp continuous_snd
  have hE : Continuous E := ((continuous_hermitianMatrixOfCoordinates _).comp continuous_fst).sub hY
  have hM : Measurable (ginibreFramePairTangentModel (k := k) q) :=
    (((hTrace.comp hA.measurable).sub (hTrace.comp hB.measurable)).add
      (hTrace.comp (hY.matrix_mul hY).measurable)).const_mul _ |>.add
        ((hTrace.comp (hE.matrix_mul hE).measurable).const_mul _)
  exact hA'.sub hM

theorem continuous_crossoverCyclicFrameTaylorCoefficient {k L j : ℕ} (q : ℝ) (hj : j < 5) :
    Continuous (crossoverCyclicFrameTaylorCoefficient (k := k) (L := L) q j) := by
  unfold crossoverCyclicFrameTaylorCoefficient
  simp_rw [crossoverFrameChartTaylorCoefficient_eq_adjacent_monomials q hj]
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro r _
  apply Continuous.const_mul
  apply continuous_finsetProd
  intro d _
  exact (ginibreHermitianTangentComponentLinear (r d).2).toContinuousLinearMap.continuous.comp
    (continuous_apply (((finRotate L).symm ^ (r d).1.val) i))

theorem measurable_ginibreFrameExactClosedRemainder {k n : ℕ} (q : ℝ) :
    Measurable (ginibreFrameExactClosedRemainder (k := k) (n := n) q) := by
  unfold ginibreFrameExactClosedRemainder
  apply Finset.measurable_fun_sum
  intro i _
  exact (measurable_ginibreFramePairRemainder q).comp
    ((((measurable_pi_apply i).prodMk (measurable_pi_apply ((finRotate (n+1)).symm i)))).comp
      measurable_ginibreFrameClosedTangentField)

end NHBandPoisson
