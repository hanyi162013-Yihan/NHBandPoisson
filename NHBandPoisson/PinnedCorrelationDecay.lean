module

public import NHBandPoisson.CorrelationPinSummation

/-! Pointwise exponential coordinate moments yield exponential decay
of the row-averaged spectral observable. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ}

set_option maxHeartbeats 1400000 in
theorem boxRowCorrelationDensity_spatial_le
    (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R] (hW : 0<W)
    (μ : Measure (BandMatrix W ℓ)) [IsProbabilityMeasure μ] (z : ℂ)
    (a x y : Site W ℓ) (u v : Bool) {q : ℝ} (hq : 0≤q)
    (d : Fin ℓ → Fin ℓ → ℕ) {A C c : ℝ} (hA : 0≤A) (hc : 0≤c)
    {G : ℂ × BandMatrix W ℓ → ℝ≥0∞} (hG : Measurable G)
    (hμ : let P : BoxEntrySupport W ℓ := fun e ↦ R e.1.1 e.2.1
      μ=((Measure.pi (fun _ : BoxRowExterior P a ↦ entryLaw W)).prod
        (Measure.pi (fun _ : BoxRowColumns P a ↦ entryLaw W))).map (assembleSplitBoxRow P a))
    (hRegular : ∀ᵐ b ∂gaussianPinnedSampleLaw R a μ,
      (z,gaussianPinnedBoxMatrix (fun e : Site W ℓ × Site W ℓ ↦ R e.1.1 e.2.1) b.1 z a b.2)
        ∈boxSpectralRegularSet W ℓ)
    (hPoint : ∀ (B : BandMatrix W ℓ), (z,B)∈boxSpectralRegularSet W ℓ →
      boxSpectralInversePowerMark R 1 (z,B)*G (z,B)≤
        (ENNReal.ofReal (3*(W:ℝ))+boxSpectralInversePowerMark R 1 (z,B))*
        ENNReal.ofReal (‖pinnedRowCandidate (eigenvectorSideMatrix u B) z a x‖^(q/24)*
          ‖pinnedRowCandidate (eigenvectorSideMatrix v B) z a y‖^(q/24)))
    (hInv : boxRowInverseWeightDensity R a 2 z≤ENNReal.ofReal (A*(W:ℝ)^140))
    (hVec : ∀ j : Site W ℓ, ∀ s : Bool,
      (∫⁻ b,scalarSquarePower (q/12) (gaussianPinnedSampleCoordinate R z a j s b)
        ∂gaussianPinnedSampleLaw R a μ)≤
        ENNReal.ofReal (pinnedVectorPrefactor W C c*Real.exp (-(c/12)*d a.1 j.1/W))) :
    boxRowMarkedDensity (fun e : Site W ℓ × Site W ℓ ↦ R e.1.1 e.2.1) a
      (fun e ↦ boxSpectralInversePowerMark R 1 e*G e) z≤
      ENNReal.ofReal (4*(9+A)*(W:ℝ)^140*(pinnedVectorPrefactor W C c)^2*
        Real.exp (-(c/48/W)*((d a.1 x.1:ℝ)+(d a.1 y.1:ℝ)))) := by
  let P := pinnedVectorPrefactor W C c
  let θ (j : Site W ℓ) := -(c/12)*(d a.1 j.1:ℝ)/W
  let E (j : Site W ℓ) := ENNReal.ofReal (P*Real.exp (θ j))
  let B := 4*(9+A)*(W:ℝ)^140
  let K := ENNReal.ofReal (3*(W:ℝ))
  have hW₁ : 1≤(W:ℝ) := by exact_mod_cast hW
  have hP : 1≤P := one_le_pinnedVectorPrefactor hW C hc
  have hE (j : Site W ℓ) : E j^(1/4:ℝ)≤ENNReal.ofReal (P*Real.exp (θ j*(1/4))) :=
    ofReal_expEnvelope_rpow_le P (θ j) hP (by norm_num) (by norm_num)
  have hB : 1≤B := by
    unfold B
    nlinarith only [hA,one_le_pow₀ hW₁ (n := 140),mul_nonneg hA (pow_nonneg (Nat.cast_nonneg W) 140)]
  have hRow :
      (4*(K^2+ENNReal.ofReal (A*(W:ℝ)^140)))^(1/2:ℝ)≤ENNReal.ofReal B := by
    have h2 : (W:ℝ)^2≤(W:ℝ)^140 := pow_le_pow_right₀ hW₁ (by norm_num)
    have hBase : 4*(K^2+ENNReal.ofReal (A*(W:ℝ)^140))≤ENNReal.ofReal B := by
      unfold K B
      rw [← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_add (sq_nonneg _) (by positivity),
        ← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4)]
      exact ENNReal.ofReal_le_ofReal (by linarith only [show (3*(W:ℝ))^2=9*(W:ℝ)^2 by ring,h2])
    refine (ENNReal.rpow_le_rpow hBase (by norm_num)).trans ?_
    have hOne : (1:ℝ≥0∞)≤ENNReal.ofReal B := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hB
    simpa only [ENNReal.rpow_one] using
      ENNReal.rpow_le_rpow_of_exponent_le hOne (show (1/2:ℝ)≤1 by norm_num)
  have hPow (w : ℂ) : ENNReal.ofReal (‖w‖^(4*(q/24)))=scalarSquarePower (q/12) w := by
    unfold scalarSquarePower
    rw [← Real.rpow_ofNat,← Real.rpow_mul (norm_nonneg _)]
    congr 2
    ring
  have hVec' (j : Site W ℓ) (s : Bool) :
      (∫⁻ b,ENNReal.ofReal (‖gaussianPinnedSampleCoordinate R z a j s b‖^(4*(q/24)))
        ∂gaussianPinnedSampleLaw R a μ)≤E j := by
    simp_rw [hPow]
    exact hVec j s
  refine (boxRowCorrelationDensity_le_of_moments R μ z a x y u v (by positivity)
    K (ENNReal.ofReal (A*(W:ℝ)^140)) (E x) (E y) hG hμ hRegular hPoint hInv
    (hVec' x u) (hVec' y v)).trans ?_
  refine (mul_le_mul' hRow (mul_le_mul' (hE x) (hE y))).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity : 0≤P*Real.exp (θ x*(1/4))),
    ← ENNReal.ofReal_mul ((zero_le_one.trans hB) : 0≤B)]
  congr 1
  have hθ : θ x*(1/4)+θ y*(1/4)=-(c/48/W)*((d a.1 x.1:ℝ)+(d a.1 y.1:ℝ)) := by unfold θ; ring
  rw [← hθ,Real.exp_add]
  unfold B P
  ring

end NHBandPoisson
