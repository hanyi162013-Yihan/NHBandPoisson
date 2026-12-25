module

public import NHBandPoisson.ConditionalLowerTailDeficitIntegratedCorrection
public import NHBandPoisson.ConditionalLowerTailDeficitSupport
public import NHBandPoisson.NonnegativeProbabilityPowerTail
public import NHBandPoisson.RealDensitySignedTailLaplace
public import NHBandPoisson.RealWassersteinOne
public import NHBandPoisson.RealShapeGammaMoments

/-! Integration gives the first correction to every integer deficit
moment and a sharp Wasserstein distance to the exponential law. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson

set_option maxHeartbeats 6400000 in
theorem lowerTailDeficitLaw_moment_and_wassersteinCorrections
    (μ : ProbabilityMeasure ℝ) (hμ : ∀ᵐ y ∂(μ : Measure ℝ), 0 ≤ y)
    (hAtom : ∀ y, (μ : Measure ℝ) {y} = 0)
    (hPos : ∀ x > 0, 0 < (μ : Measure ℝ).real (Iic x)) {β C κ : ℝ} (hβ : 0 < β) (hC : 0 < C)
    (hTail : Tendsto (fun x : ℝ ↦ Real.exp (β/x)*(μ : Measure ℝ).real (Iic x))
      (𝓝[>] (0:ℝ)) (𝓝 C))
    (hSlope : Tendsto (fun x : ℝ ↦ (Real.exp (β/x)*(μ : Measure ℝ).real (Iic x)-C)/x)
      (𝓝[>] (0:ℝ)) (𝓝 κ)) :
    let P := lowerTailDeficitLaw μ
    let Q := exponentialLowerTailDeficitLimitLaw β hβ
    (∀ k : ℕ, Tendsto (fun x : ℝ ↦ ((∫ y : ℝ, y^(k+1) ∂(P x : Measure ℝ))-
      Real.Gamma ((k:ℝ)+2)/β^(k+1))/x) (𝓝[>] (0:ℝ))
      (𝓝 (-(((k:ℝ)+1)*Real.Gamma ((k:ℝ)+3)/β^(k+2))))) ∧
    Tendsto (fun x : ℝ ↦ (realWassersteinOne (P x) Q).toReal/x)
      (𝓝[>] (0:ℝ)) (𝓝 (2/β^2)) := by
  intro P Q
  let E (t : ℝ) := Real.exp (-β*t)
  let A (x t : ℝ) := (P x : Measure ℝ).real (Ioi t)
  let B (t : ℝ) := (Q : Measure ℝ).real (Ioi t)
  have hX : ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  have hA (x : ℝ) (hx : 0 < x) : ∀ᵐ y ∂(P x : Measure ℝ), 0 ≤ y :=
    (ae_mem_Icc_lowerTailDeficitLaw μ hμ hx (hPos x hx)).mono fun _ hy ↦ hy.1
  have hB : ∀ᵐ y ∂(Q : Measure ℝ), 0 ≤ y := ae_realShapeGamma_nonneg 1 β
  have hE (t : ℝ) (ht : 0 ≤ t) : B t = E t :=
    (measureReal_exponentialLowerTailDeficitLimitLaw_Ioi hβ t).trans (ite_eq_left ht)
  have hInt (k : ℕ) := tendsto_integral_weighted_lowerTailDeficitCorrection
    μ hμ hAtom hPos hβ hC hTail hSlope k
  constructor
  · intro k
    have h := ((hInt k).1).const_mul ((k:ℝ)+1)
    have hCoef : ((k:ℝ)+1)*(-(Real.Gamma ((k:ℝ)+3)/β^(k+2))) =
        -(((k:ℝ)+1)*Real.Gamma ((k:ℝ)+3)/β^(k+2)) := by ring
    rw [hCoef] at h
    refine h.congr' ?_
    filter_upwards [hX] with x hx
    have hP₁ := integrable_and_integral_pow_eq_weighted_tail (P x) (hA x hx) k
      (integrable_pow_lowerTailDeficitLaw μ hμ hx (hPos x hx) (k+1))
    have hQ₁ := integrable_and_integral_pow_eq_weighted_tail Q hB k
      (integrable_realShapeGamma_pow zero_lt_one hβ (k+1))
    have hQ₂ : (∫ y : ℝ, y^(k+1) ∂(Q : Measure ℝ)) = Real.Gamma ((k:ℝ)+2)/β^(k+1) := by
      change (∫ y : ℝ, y^(k+1) ∂gammaMeasure 1 β) = _
      rw [integral_realShapeGamma_pow zero_lt_one hβ,Real.Gamma_one,one_mul,
        show (1:ℝ)+((k+1:ℕ):ℝ) = (k:ℝ)+2 by push_cast; ring]
    change ((k:ℝ)+1)*(∫ t in Ioi (0:ℝ), t^k*((A x t-E t)/x)) =
      ((∫ y : ℝ, y^(k+1) ∂(P x : Measure ℝ))-Real.Gamma ((k:ℝ)+2)/β^(k+1))/x
    rw [← hQ₂,hP₁.2,hQ₁.2,← integral_sub hP₁.1 hQ₁.1,← integral_div,
      ← integral_const_mul ((k:ℝ)+1)]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    change ((k:ℝ)+1)*(t^k*((A x t-E t)/x)) =
      (((k:ℝ)+1)*t^k*A x t-((k:ℝ)+1)*t^k*B t)/x
    rw [hE t (show 0 < t from ht).le]
    ring
  · have h := (hInt 0).2
    have hG : Real.Gamma (3:ℝ) = 2 := by
      rw [show (3:ℝ) = ((2:ℕ):ℝ)+1 by norm_num,Real.Gamma_nat_eq_factorial]
      norm_num
    simp only [pow_zero,one_mul,Nat.cast_zero,zero_add,hG] at h
    refine h.congr' ?_
    filter_upwards [hX] with x hx
    have hIP : Integrable id (P x : Measure ℝ) := by
      change Integrable (fun y : ℝ ↦ y) (lowerTailDeficitLaw μ x : Measure ℝ)
      simpa only [pow_one] using integrable_pow_lowerTailDeficitLaw μ hμ hx (hPos x hx) 1
    have hIQ : Integrable id (Q : Measure ℝ) := by
      change Integrable (fun y : ℝ ↦ y) (gammaMeasure 1 β)
      simpa only [pow_one] using integrable_realShapeGamma_pow zero_lt_one hβ 1
    let H (t : ℝ) := |A x t-B t|
    have hFull : (∫ t in Ioi (0:ℝ), H t) = ∫ t, H t := by
      apply setIntegral_eq_integral_of_ae_compl_eq_zero
      filter_upwards [Measure.ae_ne volume (0:ℝ)] with t ht hNot
      have ht' : t < 0 := lt_of_le_of_ne (le_of_not_gt hNot) ht
      unfold H A B
      rw [measureReal_Ioi_eq_one_of_ae_nonneg_at_neg _ (hA x hx) ht',
        measureReal_Ioi_eq_one_of_ae_nonneg_at_neg _ hB ht',sub_self,abs_zero]
    have hW := toReal_realWassersteinOne_eq_integral_abs_tail_sub (P x) Q
      (integrable_measureReal_Ioi_sub_of_nonnegativeSupport _ _ (hA x hx) hB hIP hIQ)
    change (∫ t in Ioi (0:ℝ), |(A x t-E t)/x|) = (realWassersteinOne (P x) Q).toReal/x
    calc
      _ = ∫ t in Ioi (0:ℝ), H t/x := setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
        unfold H
        rw [hE t (show 0 < t from ht).le,abs_div,abs_of_pos hx]
      _ = _ := by rw [integral_div,hFull,hW]

end NHBandPoisson
