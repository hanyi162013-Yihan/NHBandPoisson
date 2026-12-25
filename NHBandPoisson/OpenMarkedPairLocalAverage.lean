module

public import NHBandPoisson.OpenMarkedPairGapMeasure

/-! Form of the marked two-point local variation estimate required in
Section 7, and its implication for the companion intensity. -/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal

namespace NHBandPoisson

variable {W ℓ : ℕ}

/-- The local average estimate of Lemma 4.2 in center and gap coordinates. -/
def OpenMarkedPairLocalAverage (C : ℝ) : Prop :=
  ∀ W ℓ : ℕ, 0<W → ∀ i : Site W ℓ, ∃ f : ℂ × ℂ → ℝ≥0∞, Measurable f ∧
    openRowPairGapMeasure i = ((volume : Measure ℂ).prod volume).withDensity f ∧
    ∀ R>0, ((W*ℓ:ℕ):ℝ)*R^2≤4 →
      ∀ᵐ g : ℂ ∂volume, ∀ᵐ x : ℂ ∂volume, f (x,g) ≤
        ENNReal.ofReal (C/R^2)*(∫⁻ y in ball x R, f (y,g))

private theorem openRowPairGapMeasure_prod_eq_lintegral (i : Site W ℓ)
    {f : ℂ × ℂ → ℝ≥0∞} (hf : Measurable f)
    (hμ : openRowPairGapMeasure i=((volume : Measure ℂ).prod volume).withDensity f)
    {S U : Set ℂ} (hS : MeasurableSet S) (hU : MeasurableSet U) :
    openRowPairGapMeasure i (S ×ˢ U)=∫⁻ g in U, (∫⁻ x in S, f (x,g)) := by
  rw [hμ,withDensity_apply _ (hS.prod hU),← Measure.prod_restrict S U]
  exact lintegral_prod_symm _ hf.aemeasurable

theorem lintegral_openRowMarkedCompanion_smallDisk_le_of_pairAverage
    {C : ℝ} (hPair : OpenMarkedPairLocalAverage C) (hW : 0<W)
    (i : Site W ℓ) (z : ℂ) {r R : ℝ} (hR : 0<R) (hrR : r≤R)
    (hScale : ((W*ℓ:ℕ):ℝ)*R^2≤4) :
    let κ := boxRowMarkedDensity (fun p ↦ OpenAdjacent p.1.1 p.2.1) i (eigenvalueCompanionMark r)
    (∫⁻ x in ball z r, κ x) ≤
      ENNReal.ofReal (C/R^2)*volume (ball z r)*(∫⁻ x in ball z (2*R), κ x) := by
  intro κ
  obtain ⟨f,hf,hμ,hLocal⟩ := hPair W ℓ hW i
  let S := ball z r
  let T := ball z (2*R)
  let U := ball (0:ℂ) (2*r)
  let a := ENNReal.ofReal (C/R^2)
  have hSmall (x : ℂ) (hx : x∈S) : ball x R⊆T := by
    intro w hw
    have hx' : dist x z<r := hx
    have hw' : dist w x<R := hw
    change dist w z<2*R
    linarith only [dist_triangle w x z,hx',hw',hrR]
  have hκS : (∫⁻ x in S, κ x)=∫⁻ g in U, (∫⁻ x in S, f (x,g)) :=
    (openRowPairGapMeasure_prod_ball_eq_companionDensity hW i measurableSet_ball r).symm.trans
      (openRowPairGapMeasure_prod_eq_lintegral i hf hμ measurableSet_ball measurableSet_ball)
  have hκT : (∫⁻ x in T, κ x)=∫⁻ g in U, (∫⁻ x in T, f (x,g)) :=
    (openRowPairGapMeasure_prod_ball_eq_companionDensity hW i measurableSet_ball r).symm.trans
      (openRowPairGapMeasure_prod_eq_lintegral i hf hμ measurableSet_ball measurableSet_ball)
  rw [hκS,hκT,← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ball_lt_top.ne))]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_of_ae (s := U) (hLocal R hR hScale)] with g hg
  have hE : ∀ᵐ x ∂(volume : Measure ℂ).restrict S,
      f (x,g)≤a*(∫⁻ x in T, f (x,g)) := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := S) measurableSet_ball,
      ae_restrict_of_ae (s := S) hg] with x hx hF
    exact hF.trans (mul_le_mul_of_nonneg_left
      (lintegral_mono' (Measure.restrict_mono (hSmall x hx) le_rfl) le_rfl) zero_le)
  refine (lintegral_mono_ae hE).trans_eq ?_
  rw [lintegral_const,Measure.restrict_apply_univ]
  change a*(∫⁻ x in T, f (x,g))*volume S = a*volume S*(∫⁻ x in T, f (x,g))
  ac_rfl

end NHBandPoisson
