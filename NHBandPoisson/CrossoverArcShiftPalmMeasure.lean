module

public import NHBandPoisson.CrossoverArcActualCampbell
public import Mathlib.MeasureTheory.Measure.GiryMonad

/-! The weighted root graph yields an explicit finite-volume Palm
measure for the arc pencil, before normalization by its intensity. -/

@[expose] public noncomputable section

open MeasureTheory Polynomial Set
open scoped ENNReal NNReal Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {W l : ℕ}

def crossoverArcSimpleRootGraphFiber (arc : Finset (Fin l)) (a : Fin l→ℂ) (ε : ℂ)
    (A : BandMatrix W l) : Measure (BandMatrix W l × ℂ) :=
  Measure.sum (fun u : crossoverArcSimpleRoots (crossoverRingArcPencilPolynomial arc A a ε) ↦
    Measure.dirac (A,(u:ℂ)))

theorem measurable_crossoverArcSimpleRootGraphFiber (arc : Finset (Fin l)) (a : Fin l→ℂ) (ε : ℂ) :
    Measurable (crossoverArcSimpleRootGraphFiber (W:=W) arc a ε) := by
  apply Measure.measurable_of_measurable_coe
  intro S hS
  let F (z : ℂ × BandMatrix W l) := S.indicator (fun _ ↦ (1:ℝ≥0∞)) (z.2,z.1)
  have hF : Measurable F := (measurable_const.indicator hS).comp measurable_swap
  have hE (A : BandMatrix W l) : crossoverArcSimpleRootGraphFiber arc a ε A S=
      ∑' u : crossoverArcSimpleRoots (crossoverRingArcPencilPolynomial arc A a ε),F (u,A) := by
    simp only [crossoverArcSimpleRootGraphFiber,Measure.sum_apply _ hS,Measure.dirac_apply' _ hS,F]
    rfl
  simp_rw [hE]
  let hBorel : BorelSpace (BandMatrix W l) := inferInstanceAs (BorelSpace (Site W l→Site W l→ℂ))
  exact @measurable_crossoverArcSimpleRootSum (BandMatrix W l) _ _ _ _ _ _ hBorel _
    (analyticAt_eval_crossoverRingArcPencil_joint arc a ε) F hF

def crossoverArcSimpleRootGraphMeasure (ν : Measure (BandMatrix W l)) (arc : Finset (Fin l))
    (a : Fin l→ℂ) (ε : ℂ) : Measure (BandMatrix W l × ℂ) :=
  ν.bind (crossoverArcSimpleRootGraphFiber arc a ε)

theorem lintegral_crossoverArcSimpleRootGraphMeasure (ν : Measure (BandMatrix W l))
    (arc : Finset (Fin l)) (a : Fin l→ℂ) (ε : ℂ) (F : BandMatrix W l × ℂ→ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z,F z ∂crossoverArcSimpleRootGraphMeasure ν arc a ε)=
      ∫⁻ A,∑' u : crossoverArcSimpleRoots (crossoverRingArcPencilPolynomial arc A a ε),F (A,u) ∂ν := by
  rw [crossoverArcSimpleRootGraphMeasure,Measure.lintegral_bind
    (measurable_crossoverArcSimpleRootGraphFiber arc a ε).aemeasurable hF.aemeasurable]
  apply lintegral_congr
  intro A
  rw [crossoverArcSimpleRootGraphFiber,lintegral_sum_measure]
  exact tsum_congr fun u ↦ lintegral_dirac' (A,(u:ℂ)) hF

def crossoverRingArcShiftPalmMeasure (arc : Finset (Fin l)) (a : Fin l→ℂ) (ε u : ℂ) :
    Measure (BandMatrix W l) :=
  let σ := crossoverArcGaussianShiftVariance W arc*‖ε⁻¹‖₊^2
  let μ := crossoverArcSimpleRootGraphMeasure (crossoverArcCenteredMatrixLaw W arc) arc a ε
  (μ.withDensity (fun z ↦ circularGaussianDensity σ (u-z.2))).map
    (fun z ↦ crossoverArcAddGaussianShift arc (ε*(u-z.2),z.1))

theorem lintegral_crossoverRingArcShiftPalmMeasure (arc : Finset (Fin l)) (a : Fin l→ℂ) (ε u : ℂ)
    (F : BandMatrix W l→ℝ≥0∞) (hF : Measurable F) :
    let σ := crossoverArcGaussianShiftVariance W arc*‖ε⁻¹‖₊^2
    let ν := crossoverArcCenteredMatrixLaw W arc
    (∫⁻ A,F A ∂crossoverRingArcShiftPalmMeasure arc a ε u)=
      ∫⁻ A,∑' r : crossoverArcSimpleRoots (crossoverRingArcPencilPolynomial arc A a ε),
        circularGaussianDensity σ (u-r)*F (crossoverArcAddGaussianShift arc (ε*(u-r),A)) ∂ν := by
  intro σ ν
  let d (z : BandMatrix W l × ℂ) := circularGaussianDensity σ (u-z.2)
  let g (z : BandMatrix W l × ℂ) := crossoverArcAddGaussianShift arc (ε*(u-z.2),z.1)
  have hd : Measurable d := (measurable_circularGaussianDensity σ).comp
    (measurable_const.sub measurable_snd)
  have hg : Measurable g := (continuous_crossoverArcAddGaussianShift arc).measurable.comp
    ((measurable_const.mul (measurable_const.sub measurable_snd)).prodMk measurable_fst)
  let μ := crossoverArcSimpleRootGraphMeasure ν arc a ε
  change (∫⁻ A,F A ∂(μ.withDensity d).map g)=_
  rw [lintegral_map hF hg]
  calc
    _ = ∫⁻ z,d z*F (g z) ∂μ := lintegral_withDensity_eq_lintegral_mul _ hd (hF.comp hg)
    _ = _ := lintegral_crossoverArcSimpleRootGraphMeasure ν arc a ε _ (hd.mul (hF.comp hg))

theorem lintegral_crossoverRingArcRootSum_eq_shiftPalmMeasure (hW : 0<W)
    (arc : Finset (Fin l)) (hArc : arc.Nonempty) (a : Fin l→ℂ) {ε : ℂ} (hε : ε≠0)
    (F : BandMatrix W l × ℂ→ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ A,(∑' u : crossoverArcSimpleRoots (crossoverRingArcPencilPolynomial arc A a ε),F (A,u))
      ∂matrixLaw W l)=∫⁻ u,∫⁻ A,F (A,u) ∂crossoverRingArcShiftPalmMeasure arc a ε u := by
  rw [lintegral_crossoverRingArcRootSum_campbell hW arc hArc a hε F hF]
  apply lintegral_congr
  intro u
  exact (lintegral_crossoverRingArcShiftPalmMeasure arc a ε u _
    (hF.comp (measurable_id.prodMk measurable_const))).symm

end NHBandPoisson
