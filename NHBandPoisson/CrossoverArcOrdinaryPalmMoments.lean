module

public import NHBandPoisson.CrossoverArcOrdinaryMomentReadout
public import NHBandPoisson.CrossoverArcShiftPalmMeasure

/-! The full-arc shift Palm measure disintegrates the ordinary
root sum in the restriction moment formula. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Polynomial
open scoped ENNReal Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {W l : ℕ}
local notation "I" => Site W l
local notation "M" => BandMatrix W l

theorem crossoverArcOrdinaryPencil_eq_fullArc (A : M) (ε : ℂ) :
    crossoverArcOrdinaryPencil ε A=crossoverRingArcPencilPolynomial Finset.univ A (fun _ ↦ 0) ε := by
  unfold crossoverArcOrdinaryPencil crossoverArcRestrictionPencilPolynomial crossoverRingArcPencilPolynomial
    crossoverArcPencilPolynomial
  simp [crossoverArcRestrictionWeight]

def crossoverArcOrdinaryShiftPalm (ε u : ℂ) : Measure M :=
  crossoverRingArcShiftPalmMeasure Finset.univ (fun _ ↦ 0) ε u

theorem lintegral_crossoverArcOrdinaryRootSum_eq_shiftPalm (hW : 0<W) (hl : 0<l)
    {ε : ℂ} (hε : ε≠0) (F : M × ℂ→ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ A,(∑' u : crossoverArcSimpleRoots (crossoverArcOrdinaryPencil ε A),F (A,u)) ∂matrixLaw W l)=
      ∫⁻ u,∫⁻ A,F (A,u) ∂crossoverArcOrdinaryShiftPalm ε u := by
  calc
    _ = ∫⁻ A,(∑' u : crossoverArcSimpleRoots
        (crossoverRingArcPencilPolynomial Finset.univ A (fun _ ↦ 0) ε),F (A,u)) ∂matrixLaw W l := by
      apply lintegral_congr
      intro A
      let e : crossoverArcSimpleRoots (crossoverArcOrdinaryPencil ε A)≃
          crossoverArcSimpleRoots (crossoverRingArcPencilPolynomial Finset.univ A (fun _ ↦ 0) ε) :=
        Equiv.subtypeEquivRight (fun u ↦ by rw [crossoverArcOrdinaryPencil_eq_fullArc])
      exact e.tsum_eq (fun u ↦ F (A,u))
    _ = _ := lintegral_crossoverRingArcRootSum_eq_shiftPalmMeasure hW Finset.univ
      ⟨⟨0,hl⟩,Finset.mem_univ _⟩ (fun _ ↦ 0) hε F hF

theorem measurable_crossoverArcOrdinaryPinCofactorRatio
    (ε : ℂ) (b : ℂ→I→ℂ) (hb : ∀ i,Measurable (fun u ↦ b u i)) :
    Measurable (fun x : M × ℂ ↦ crossoverArcOrdinaryPinCofactorRatio (x.1-(ε*x.2) • (1:M)) (b x.2)) := by
  let Y (x : M × ℂ) := x.1-(ε*x.2) • (1:M)
  have hY : Continuous Y := continuous_fst.sub ((continuous_const.mul continuous_snd).smul continuous_const)
  let c (j : I) (x : M × ℂ) := (principalMinor (Y x) j).det
  have hc (j : I) : Measurable (c j) := by
    have hC : Continuous (fun x : M × ℂ ↦ principalMinor (Y x) j) := by
      apply continuous_matrix
      intro i k
      exact ((continuous_apply k.val).comp (continuous_apply i.val)).comp hY
    exact hC.matrix_det.measurable
  unfold crossoverArcOrdinaryPinCofactorRatio crossoverArcOrdinaryPinCofactorSum
  exact (Finset.measurable_fun_sum _ fun i _ ↦ ((hb i).comp measurable_snd).mul (hc i)).div
    (Finset.measurable_fun_sum _ fun i _ ↦ measurable_const.mul (hc i))

theorem measurable_crossoverArcRestrictionOrdinaryMomentReadouts
    (U V : Finset I) (H η : I→ℂ) (ε s σ : ℂ) {f : ℂ→ℂ} (hf : ContDiff ℝ 1 f) :
    Measurable (fun x : M × ℂ ↦ crossoverArcRestrictionOrdinaryFirstReadout U V x.1 H η ε s σ x.2 f) ∧
    Measurable (fun x : M × ℂ ↦ crossoverArcRestrictionOrdinaryVelocityReadout U V x.1 H η ε s σ x.2 f) := by
  have hL : Measurable (fun x : M × ℂ ↦ crossoverArcOrdinaryPinLikelihood
      (crossoverArcOrdinaryPinOffset U V H η ε s σ x.2) x.1) :=
    measurable_crossoverArcOrdinaryPinLikelihood _ _ (fun i ↦
      ((continuous_apply i).comp ((continuous_crossoverArcOrdinaryPinOffset U V H η ε s σ).comp
        continuous_snd)).measurable) measurable_fst
  have hη := measurable_crossoverArcOrdinaryPinCofactorRatio (W:=W) (l:=l) ε (fun _ ↦ η)
    (fun i ↦ measurable_const)
  have hG := measurable_crossoverArcOrdinaryPinCofactorRatio (W:=W) (l:=l) ε
    (fun _ ↦ crossoverArcRestrictionWeight U V s) (fun i ↦ measurable_const)
  have hV := measurable_crossoverArcOrdinaryPinCofactorRatio (W:=W) (l:=l) ε
    (fun u i ↦ (H i-u)*crossoverArcRestrictionWeightSlope U V i)
    (fun i ↦ ((continuous_const.sub continuous_id).mul continuous_const).measurable)
  exact ⟨hL.mul ((hη.norm.mul hG.norm).mul
      (hf.continuous.measurable.norm.comp measurable_snd)).ennreal_ofReal,
    hL.mul ((hη.norm.mul hV.norm).mul
      ((crossoverWirtingerBar_continuous hf).measurable.norm.comp measurable_snd)).ennreal_ofReal⟩

theorem lintegral_crossoverArcRestriction_moments_le_ordinaryShiftPalm
    (hW : 0<W) (hl : 0<l) (U V : Finset I) (hVU : V⊆U) (H η : I→ℂ)
    {ε : ℂ} (hε : ε≠0) (s σ : ℂ) {f : ℂ→ℂ} (hf : ContDiff ℝ 1 f) :
    (∫⁻ A,crossoverArcRestrictionTraceAbsoluteRootSum U V A H η ε s σ f ∂matrixLaw W l)=
      (∫⁻ u,∫⁻ X,crossoverArcRestrictionOrdinaryFirstReadout U V X H η ε s σ u f
        ∂crossoverArcOrdinaryShiftPalm ε u) ∧
    (∫⁻ A,(∑' u : crossoverArcSimpleRoots (crossoverArcRestrictionPencilPolynomial U V A H η ε s σ),
      crossoverArcRestrictionRootVelocityMark U V A H η ε s σ f u) ∂matrixLaw W l)≤
      ∫⁻ u,∫⁻ X,crossoverArcRestrictionOrdinaryVelocityReadout U V X H η ε s σ u f
        ∂crossoverArcOrdinaryShiftPalm ε u := by
  obtain ⟨h₁,h₂⟩ := lintegral_crossoverArcRestriction_moments_eq_ordinaryReadouts hW U V hVU H η hε s σ hf
  obtain ⟨hm₁,hm₂⟩ := measurable_crossoverArcRestrictionOrdinaryMomentReadouts U V H η ε s σ hf
  refine ⟨h₁.trans (lintegral_crossoverArcOrdinaryRootSum_eq_shiftPalm hW hl hε _ hm₁),?_⟩
  rw [h₂,← lintegral_crossoverArcOrdinaryRootSum_eq_shiftPalm hW hl hε _ hm₂]
  apply lintegral_mono
  intro X
  apply ENNReal.tsum_le_tsum
  intro u
  split_ifs <;> simp

end NHBandPoisson
