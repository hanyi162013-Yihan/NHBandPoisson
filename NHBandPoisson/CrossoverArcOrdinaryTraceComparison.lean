module

public import NHBandPoisson.CrossoverArcOrdinaryPalmMoments
public import NHBandPoisson.CrossoverArcRestrictionTraceComparison

/-! The quantitative restriction estimate needs only the two
ordinary Palm cofactor moment envelopes. -/

@[expose] public noncomputable section

open MeasureTheory Metric
open scoped ENNReal

namespace NHBandPoisson

theorem exists_crossoverArcRestrictionTrace_expectedComparison_of_ordinaryPalm :
    ∃ C≥(0:ℝ), ∀ {W l : ℕ} (_hW : 0<W) (_hl : 0<l)
      (U V : Finset (Site W l)) (_hVU : V⊆U) (H η : Site W l→ℂ) (_hη : ∀ i∉V,η i=0)
      {ε : ℂ} (_hε : ε≠0) (σ : ℂ) {J A B E : ℝ}
      (_hJ : 2≤J) (_hA : 0≤A) (_hB : 0≤B) (_hE : 0≤E)
      {f : ℂ→ℂ} (_hf : ContDiff ℝ 1 f) (_hfc : HasCompactSupport f),
      (∀ s∈ball (0:ℂ) (2*J),
        (∫⁻ u,∫⁻ X,crossoverArcRestrictionOrdinaryVelocityReadout U V X H η ε s σ u f
          ∂crossoverArcOrdinaryShiftPalm ε u)≤ENNReal.ofReal A) →
      (∀ s∈ball (0:ℂ) (2*J),
        (∫⁻ u,∫⁻ X,crossoverArcRestrictionOrdinaryFirstReadout U V X H η ε s σ u f
          ∂crossoverArcOrdinaryShiftPalm ε u)≤ENNReal.ofReal (B*(1+‖s‖*E))) →
      (∫⁻ X,ENNReal.ofReal (Real.pi*‖crossoverArcRestrictionTrace U V X H η ε σ f 1-
        crossoverArcRestrictionTrace U V X H η ε σ f 0‖) ∂matrixLaw W l)≤
        ENNReal.ofReal (A*(14*Real.pi+4*Real.pi*Real.log J) +
          C*B*(1/J+2*E)*(4*Real.pi*Real.log 2)) := by
  obtain ⟨C,hC,hCmp⟩ := exists_crossoverArcRestrictionTrace_expectedComparison
  refine ⟨C,hC,?_⟩
  intro W l hW hl U V hVU H η hη ε hε σ J A B E hJ hA hB hE f hf hfc hVel hTrace
  apply hCmp hW U V hVU H η hη hε σ hJ hA hB hE hf hfc
  · intro s hs
    exact (lintegral_crossoverArcRestriction_moments_le_ordinaryShiftPalm hW hl U V hVU H η hε s σ hf).2.trans
      (hVel s hs)
  · intro s hs
    exact (lintegral_crossoverArcRestriction_moments_le_ordinaryShiftPalm hW hl U V hVU H η hε s σ hf).1.le.trans
      (hTrace s hs)

end NHBandPoisson
