module

public import NHBandPoisson.GaussianTraceComparison
public import NHBandPoisson.SpectralRowDensitySymmetry
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Finite integrability of the pinned trace weight and its interpretation
as a real-valued row expectation. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal BigOperators

namespace NHBandPoisson

variable {W ℓ : ℕ}

noncomputable def gaussianPinnedSampleWeight (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (z : ℂ) (a : Site W ℓ) (k : ℕ) (p : GaussianPinnedSample R a) : ℝ :=
  gaussianPinnedTraceWeight R p.1 z a p.2 k

theorem gaussianPinnedSampleWeight_nonneg (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (z : ℂ) (a : Site W ℓ) (k : ℕ) (p : GaussianPinnedSample R a) :
    0≤gaussianPinnedSampleWeight R z a k p :=
  gaussianPinnedTraceWeight_nonneg R p.1 z a p.2 k

theorem measurable_gaussianPinnedSampleWeight (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (z : ℂ) (a : Site W ℓ) (k : ℕ) :
    Measurable (gaussianPinnedSampleWeight R z a k) := by
  let l := gaussianPinnedSampleLeft R z a
  let r := gaussianPinnedSampleRight R z a
  let b (p : GaussianPinnedSample R a) (j : AdjacentRowColumns R a) := r p j.val
  let T (p : GaussianPinnedSample R a) := (normalizedPinnedOuterProduct R (l p) (r p)).trace
  have hT : Measurable T := measurable_normalizedPinnedOuterProduct_trace R l r
    (measurable_gaussianPinnedSampleLeft_apply R z a) (measurable_gaussianPinnedSampleRight_apply R z a)
  have hE : Measurable (fun p ↦ gaussianRowExpFactor W z (b p)) :=
    measurable_gaussianRowExpFactor_comp W z b (fun j ↦ measurable_gaussianPinnedSampleRight_apply R z a j.val)
  change Measurable (fun p ↦ gaussianRowExpFactor W z (b p)*(3*(W:ℝ)*‖T p‖^2)^k)
  exact hE.mul (((hT.norm.pow_const (2:ℕ)).const_mul _).pow_const k)

theorem norm_gaussianPinnedTrace_le_card (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (z : ℂ) (a : Site W ℓ) (ha : R a.1 a.1) (p : GaussianPinnedSample R a) :
    ‖gaussianPinnedTrace R p.1 z a p.2‖≤(W*ℓ:ℕ) := by
  let l := gaussianPinnedSampleLeft R z a p
  let r := gaussianPinnedSampleRight R z a p
  let A := normalizedPinnedOuterProduct R l r
  have h (i : Site W ℓ) : ‖A i i‖≤1 := norm_normalizedPinnedOuterProduct_diag_le_one R l r a i ha
    (gaussianPinnedSampleLeft_at_pin R z a p) (gaussianPinnedSampleRight_at_pin R z a p)
  change ‖A.trace‖≤_
  unfold Matrix.trace Matrix.diag
  calc
    _ ≤ ∑ i, ‖A i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Site W ℓ, (1:ℝ) := Finset.sum_le_sum fun i _ ↦ h i
    _ = _ := by simp [Nat.mul_comm]

theorem gaussianPinnedSampleWeight_le_card (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (z : ℂ) (a : Site W ℓ) (ha : R a.1 a.1) (k : ℕ) (p : GaussianPinnedSample R a) :
    gaussianPinnedSampleWeight R z a k p≤(3*(W:ℝ)*((W*ℓ:ℕ):ℝ)^2)^k := by
  unfold gaussianPinnedSampleWeight gaussianPinnedTraceWeight
  refine (mul_le_of_le_one_left (by positivity) (gaussianRowExpFactor_le_one _ _ _)).trans ?_
  apply pow_le_pow_left₀ (by positivity)
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (norm_gaussianPinnedTrace_le_card R z a ha p) 2) (by positivity)

theorem integrable_gaussianPinnedSampleWeight (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (z : ℂ) (a : Site W ℓ) (ha : R a.1 a.1) (k : ℕ)
    (μ : Measure (GaussianPinnedSample R a)) [IsFiniteMeasure μ] :
    Integrable (gaussianPinnedSampleWeight R z a k) μ := by
  apply Integrable.of_bound (measurable_gaussianPinnedSampleWeight R z a k).aestronglyMeasurable
    ((3*(W:ℝ)*((W*ℓ:ℕ):ℝ)^2)^k)
  exact ae_of_all _ fun p ↦ by
    rw [Real.norm_of_nonneg (gaussianPinnedSampleWeight_nonneg R z a k p)]
    exact gaussianPinnedSampleWeight_le_card R z a ha k p

noncomputable def pinnedWeightMean (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (μ : Measure (BandMatrix W ℓ)) (a : Site W ℓ) (k : ℕ) (z : ℂ) : ℝ :=
  (∫ p, gaussianPinnedSampleWeight R z a k p ∂gaussianPinnedSampleLaw R a μ)/Real.pi

theorem pinnedWeightMean_nonneg (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (μ : Measure (BandMatrix W ℓ)) (a : Site W ℓ) (k : ℕ) (z : ℂ) :
    0≤pinnedWeightMean R μ a k z :=
  div_nonneg (integral_nonneg (gaussianPinnedSampleWeight_nonneg R z a k)) Real.pi_pos.le

theorem ae_boxRowInverseWeightDensity_eq_pinnedWeightMean
    (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R] (μ : Measure (BandMatrix W ℓ)) [IsFiniteMeasure μ]
    (hW : 0<W) (hR : ∀ b, R b b) (a : Site W ℓ) (k : ℕ)
    (hS : ∀ᵐ A ∂μ, A.charpoly.Separable)
    (hC : ∀ᵐ A ∂μ, ∀ i, IsCoprime A.charpoly (principalMinor A i).charpoly)
    (hμ : let P : BoxEntrySupport W ℓ := fun p ↦ R p.1.1 p.2.1
      μ = ((Measure.pi (fun _ : BoxRowExterior P a ↦ entryLaw W)).prod
        (Measure.pi (fun _ : BoxRowColumns P a ↦ entryLaw W))).map (assembleSplitBoxRow P a)) :
    boxRowInverseWeightDensity R a k =ᵐ[(volume : Measure ℂ)] (fun z ↦ ENNReal.ofReal (pinnedWeightMean R μ a k z)) := by
  have h := ae_boxRowMarkedDensity_inversePower_eq_lintegral_traceWeight R μ hW hR a k hS hC hμ
  filter_upwards [h] with z hz
  let ρ := gaussianPinnedSampleLaw R a μ
  let F := gaussianPinnedSampleWeight R z a k
  have hI : Integrable F ρ := integrable_gaussianPinnedSampleWeight R z a (hR _) k ρ
  have hN : ∀ᵐ p ∂ρ, 0≤F p/Real.pi :=
    ae_of_all _ (fun p ↦ div_nonneg (gaussianPinnedSampleWeight_nonneg R z a k p) Real.pi_pos.le)
  refine hz.trans ?_
  change (∫⁻ p, ENNReal.ofReal (F p/Real.pi) ∂ρ)=ENNReal.ofReal ((∫ p, F p ∂ρ)/Real.pi)
  rw [← ofReal_integral_eq_lintegral_ofReal (hI.div_const _) hN,integral_div]

end NHBandPoisson
