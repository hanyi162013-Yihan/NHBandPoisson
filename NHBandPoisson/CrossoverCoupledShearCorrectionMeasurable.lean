module

public import NHBandPoisson.CrossoverCoupledShearHigherRow
public import NHBandPoisson.GinibreComplexIntervalSketch

/-! The actual site correction is jointly measurable in the frozen
data and Gaussian input, and has finite moments on every frozen fibre. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder ENNReal

namespace NHBandPoisson

variable {k n : ℕ}
local notation "I" => Fin k
local notation "J" => Fin (n + 1)
local notation "B" => (Fin n × I) ⊕ I
local notation "D" => EuclideanSpace ℝ (B × Fin 2)
local notation "X" => Fin n → HermitianMatrixCoordinates k
local notation "A" => (X × (Fin n → ℝ)) × D

set_option maxHeartbeats 2350000 in
theorem measurable_crossoverCoupledShearSiteCorrection
    (K : Matrix J J ℂ) (s : ℝ) (i : J) (b : I × Fin 2) :
    Measurable (fun p : A ↦ crossoverCoupledShearSiteCorrection K p.1.2 p.1.1 s p.2 i b) := by
  let w (p : A) := ginibreFrameCoupledFreeRow K ((p.1.2, p.1.1), p.2)
  let y (p : A) := ginibreFrameRankAssemble p.1.1 p.1.2 (w p)
  let z (p : A) := ginibreFrameClosedShearRow p.1.2 p.1.1 (w p) (i, b.1)
  let e := ginibreFrameFullConditionedRowSiteIndex n k (i, b)
  have hw : Measurable w := (measurable_ginibreFrameCoupledFreeRow K).comp
    ((measurable_fst.snd.prodMk measurable_fst.fst).prodMk measurable_snd)
  have hy : Measurable y := measurePreserving_ginibreFrameRankAssemble.measurable.comp
    (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk hw))
  have hclose : Measurable (fun p : A ↦ ginibreFrameCloseCoordinates (y p) i) :=
    (measurable_pi_apply i).comp (measurable_ginibreFrameCloseCoordinates.comp hy)
  have hz : Measurable z :=
    (measurable_pi_apply b.1).comp
      (((hermitianLastCoordinateSplitEquiv k).measurable.comp hclose).snd.fst)
  have hfree : Measurable (fun p : A ↦ p.2 e) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : B × Fin 2 ↦ ℝ) e).continuous.measurable.comp measurable_snd
  have hEq (p : A) : crossoverCoupledShearSiteCorrection K p.1.2 p.1.1 s p.2 i b =
      s * (p.2 e - if b.2 = 0 then (z p).re else (z p).im) := by
    change s * (p.2 e - ginibreFrameFullConditionedRowSiteReadout p.1.2 p.1.1 (w p) (i, b)) = _
    rw [ginibreFrameFullConditionedRowSiteReadout_closedShearRow]
    rfl
  rw [funext hEq]
  by_cases hb : b.2 = 0
  · simp only [hb, ite_true]
    exact (hfree.sub (Complex.continuous_re.measurable.comp hz)).const_mul _
  · simp only [ite_eq_right hb]
    exact (hfree.sub (Complex.continuous_im.measurable.comp hz)).const_mul _

theorem memLp_crossoverCoupledShearSiteCorrection
    (K : Matrix J J ℂ) (hK : K.PosDef) (a : Fin n → ℝ) (x : X)
    (s : ℝ) (i : J) (b : I × Fin 2) (p : ℝ≥0∞) (hp : p ≠ ⊤) :
    MemLp (fun z ↦ crossoverCoupledShearSiteCorrection K a x s z i b) p
      (gaussianProperComplex (ginibreFrameReindexedRowCovariance (k := k) K)) := by
  let S := ginibreFrameReindexedRowCovariance (k := k) K
  let P := gaussianConstraintResidual S (ginibreFrameClosingGaussianConstraint a x)
  let R := gaussianMatrixReadout (gaussianComplexMatrixRealification P)
  let e := ginibreFrameFullConditionedRowSiteIndex n k (i, b)
  let E : D →L[ℝ] ℝ := PiLp.proj 2 (fun _ : B × Fin 2 ↦ ℝ) e
  let L := E - E.comp R
  let μ := gaussianProperComplex S
  let _ : IsGaussian μ := by unfold μ gaussianProperComplex; infer_instance
  have hf (z : D) : crossoverCoupledShearSiteCorrection K a x s z i b = s * L z := by
    unfold crossoverCoupledShearSiteCorrection
    have h := congrArg (fun z : D ↦ z e)
      (ginibreFrameFullConditionedRowReadout_coupledFreeRow K hK a x z)
    exact congrArg (fun y : ℝ ↦ s * (z e - y)) h
  change MemLp _ p μ
  rw [funext hf]
  exact ((IsGaussian.memLp_id μ p hp).continuousLinearMap_comp L).const_mul s

end NHBandPoisson
