module

public import PeriodicBands.SplitPlaneHeight
public import PeriodicBands.ForwardMiddleImages
public import PeriodicBands.MiddleComparisonMeasurability

/-! # Measurability of actual output heights and Gram nondegeneracy -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise ComplexOrder
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

theorem splitPlaneHeight_measurable {Ω : Type*} [MeasurableSpace Ω] {w r : ℕ}
    (X Y : Ω → Matrix (Fin w) (Fin r) ℂ) (hX : Measurable X) (hY : Measurable Y) :
    Measurable (fun ω => splitPlaneHeight (X ω) (Y ω)) := by
  have h : Continuous (fun p : Matrix (Fin w) (Fin r) ℂ × Matrix (Fin w) (Fin r) ℂ =>
      (p.1.conjTranspose * p.1 + p.2.conjTranspose * p.2).det.re) := by fun_prop
  have hGram := h.measurable.comp (hX.prodMk hY)
  change Measurable (fun ω => Real.log ((X ω).conjTranspose * X ω + (Y ω).conjTranspose * Y ω).det.re / 2 -
    Real.log ((Y ω).conjTranspose * Y ω).det.re / 2)
  have hLower : Measurable (fun ω => Real.log ((Y ω).conjTranspose * Y ω).det.re / 2) :=
    frameGramLogVolume_measurable.comp hY
  exact ((Real.measurable_log.comp hGram).div_const 2).sub hLower

theorem freshMiddleLowerImage_measurable {Ω : Type*} [MeasurableSpace Ω] {w r : ℕ}
    (B C Z : Ω → Matrix (Fin w) (Fin w) ℂ) (z : Ω → ℂ)
    (P Q : Ω → Matrix (Fin w) (Fin r) ℂ)
    (hB : Measurable B) (hC : Measurable C) (hZ : Measurable Z) (hz : Measurable z)
    (hP : Measurable P) (hQ : Measurable Q) :
    Measurable (fun ω => freshMiddleLowerImage (B ω) (C ω) (Z ω) (z ω) (P ω) (Q ω)) := by
  have hInv := matrix_actual_inverse_measurable.comp hB
  have hMean : Measurable (fun ω => z ω • (1 : Matrix (Fin w) (Fin w) ℂ)) := hz.smul measurable_const
  exact (rectangular_matrix_mul_measurable _ _ (hInv.mul hC) hP).neg.sub
    (rectangular_matrix_mul_measurable _ _ (hInv.mul (hZ.sub hMean)) hQ)

theorem column_gram_posDef_measurableSet {Ω : Type*} [MeasurableSpace Ω] {w r : ℕ}
    (B : Ω → Matrix (Fin w) (Fin r) ℂ) (hB : Measurable B) :
    MeasurableSet {ω | ((B ω).conjTranspose * B ω).PosDef} := by
  have h : Continuous (fun A : Matrix (Fin w) (Fin r) ℂ => (A.conjTranspose * A).det) := by fun_prop
  have hSet : {ω | ((B ω).conjTranspose * B ω).PosDef} = {ω | ((B ω).conjTranspose * B ω).det ≠ 0} := by
    ext ω
    exact (Matrix.posSemidef_conjTranspose_mul_self (B ω)).posDef_iff_det_ne_zero
  rw [hSet]
  exact (measurableSet_eq_fun (h.measurable.comp hB) measurable_const).compl

end PeriodicBands
