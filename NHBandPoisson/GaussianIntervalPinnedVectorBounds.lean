module

public import NHBandPoisson.GaussianPinnedIntervalSample
public import NHBandPoisson.GaussianPinnedLeftInterval
public import NHBandPoisson.GaussianPinnedVectorDecay

/-! Both differences on the retained interval share the same
fractional power and cut-distance envelope. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal

namespace NHBandPoisson

variable {W ℓ r : ℕ}

theorem lintegral_gaussianPinnedIntervalVectors_sub_le
    (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (μ : Measure (BandMatrix W ℓ)) [IsProbabilityMeasure μ] (hW : 0<W)
    (e : Site W r ↪ Site W ℓ) (a : Site W r)
    (hAdj : ∀ y : Site W r, R (e a).1 (e y).1 ↔ OpenAdjacent a.1 y.1)
    (hNoCut : ∀ v : RestrictionExterior e, ¬R (e a).1 v.val.1)
    (z : ℂ) {q C c : ℝ} (hq : 0<q) (hc : 0≤c) (D : ℕ)
    (hLeft : ∀ x : DeletedSite a, (∫⁻ p, scalarSquarePower (q/12)
        (boxIntervalGaussianPinnedLeftDifference R e a hAdj hNoCut z x.val p.1 p.2)
        ∂gaussianPinnedSampleLaw R (e a) μ)≤
        ENNReal.ofReal (31500*(max 1 C)^3*(W:ℝ)^122*Real.exp (-(c/12)*D/W)))
    (hRight : ∀ x, (∫⁻ A, scalarSquarePower (q/6) (boxIntervalPinnedCandidateDifference e z a x A) ∂μ)≤
        ENNReal.ofReal (72*(max 1 C)^2*(W:ℝ)^81*Real.exp (-(c/6)*D/W))) :
    let ρ := gaussianPinnedSampleLaw R (e a) μ
    let f := gaussianPinnedSampleRestrict R e a hAdj hNoCut
    let E := ENNReal.ofReal (pinnedVectorPrefactor W C c*Real.exp (-(((c/12)/W)*(D:ℝ))))
    ∀ y : Site W r,
      (∫⁻ p, scalarSquarePower (q/12) (gaussianPinnedSampleLeft R z (e a) p (e y)-
        gaussianPinnedSampleLeft OpenAdjacent z a (f p) y) ∂ρ)≤E ∧
      (∫⁻ p, scalarSquarePower (q/12) (gaussianPinnedSampleRight R z (e a) p (e y)-
        gaussianPinnedSampleRight OpenAdjacent z a (f p) y) ∂ρ)≤E := by
  let J := AdjacentRowColumns R (e a)
  let ν := Measure.pi (fun _ : J ↦ entryLaw W)
  let ρ := gaussianPinnedSampleLaw R (e a) μ
  let P := pinnedVectorPrefactor W C c
  let t := -(((c/12)/W)*(D:ℝ))
  let E := ENNReal.ofReal (P*Real.exp t)
  have hT : -(c/12)*(D:ℝ)/W=t := by unfold t; ring
  have hT' : -(c/6)*(D:ℝ)/W=t*2 := by unfold t; ring
  have hP : 1≤P := one_le_pinnedVectorPrefactor hW C hc
  dsimp only
  intro y
  constructor
  · change (∫⁻ p, scalarSquarePower (q/12)
      (boxIntervalGaussianPinnedLeftDifference R e a hAdj hNoCut z y p.1 p.2) ∂ρ)≤E
    by_cases hy : y=a
    · subst y
      simp only [boxIntervalGaussianPinnedLeftDifference_at_pin,scalarSquarePower_eq_ofReal_norm_rpow,
        norm_zero,Real.zero_rpow (show 2*(q/12)≠0 by positivity),ENNReal.ofReal_zero,lintegral_zero,zero_le]
    · have h := hLeft ⟨y,hy⟩
      rw [hT] at h
      exact h.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (pinnedVectorPrefactor_ge_leftDifference hW C hc) (Real.exp_nonneg _)))
  · let F (A : BandMatrix W ℓ) := boxIntervalPinnedCandidateDifference e z a y A
    have hF : Measurable F := measurable_boxIntervalPinnedCandidateDifference e z a y
    have hM : (∫⁻ A, scalarSquarePower (q/6) (F A) ∂μ)≤ENNReal.ofReal (P*Real.exp (t*2)) := by
      have h := hRight y
      rw [hT'] at h
      exact h.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (pinnedVectorPrefactor_ge_rightDifference hW C hc) (Real.exp_nonneg _)))
    have h := lintegral_scalarSquarePower_le_expEnvelope_of_largerPower μ F hF
      (show 0<q/12 by positivity) (show q/12≤q/6 by linarith) hP hM
    have hRatio : q/12/(q/6)=1/2 := by
      field_simp [hq.ne']
      norm_num
    rw [hRatio,show t*2*(1/2:ℝ)=t by ring] at h
    change (∫⁻ p, scalarSquarePower (q/12) (F p.1) ∂ρ)≤E
    exact ((measurePreserving_fst (μ := μ) (ν := ν)).lintegral_comp
      ((measurable_scalarSquarePower (q/12)).comp hF)).trans_le h

end NHBandPoisson
