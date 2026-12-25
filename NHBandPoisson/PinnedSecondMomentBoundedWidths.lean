module

public import NHBandPoisson.PinnedWeightMean
public import NHBandPoisson.PinnedWeightPolynomialBound
public import NHBandPoisson.SiteMinorSpatialDecay

/-! The spatial fractional moments imply a second inverse-mark bound
uniform in the path length or ring length for bounded widths. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ}

private theorem pinnedWeightMean_two_le_of_traceBound
    (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R] (μ : Measure (BandMatrix W ℓ)) [IsFiniteMeasure μ]
    (a : Site W ℓ) (ha : R a.1 a.1) (z : ℂ) {B : ℝ} (hB : 0≤B)
    (h : (∫⁻ p, ENNReal.ofReal (‖gaussianPinnedTrace R p.1 z a p.2‖^4)
      ∂gaussianPinnedSampleLaw R a μ)≤ENNReal.ofReal B) :
    pinnedWeightMean R μ a 2 z≤(3*(W:ℝ))^2*B/Real.pi := by
  let ν := gaussianPinnedSampleLaw R a μ
  let F := gaussianPinnedSampleWeight R z a 2
  have hF (p : GaussianPinnedSample R a) :
      F p≤(3*(W:ℝ))^2*‖gaussianPinnedTrace R p.1 z a p.2‖^4 := by
    unfold F gaussianPinnedSampleWeight gaussianPinnedTraceWeight
    rw [mul_pow,← pow_mul]
    exact mul_le_of_le_one_left (by positivity) (gaussianRowExpFactor_le_one _ _ _)
  have hI : Integrable F ν := integrable_gaussianPinnedSampleWeight R z a ha 2 ν
  change (∫ p, F p ∂ν)/Real.pi ≤ _
  apply div_le_div_of_nonneg_right _ Real.pi_pos.le
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sq_nonneg _) hB)).mp
  rw [ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ (gaussianPinnedSampleWeight_nonneg R z a 2))]
  refine (lintegral_mono (fun p ↦ ENNReal.ofReal_le_ofReal (hF p))).trans ?_
  simp_rw [ENNReal.ofReal_mul (sq_nonneg (3*(W:ℝ)))]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_of_nonneg_left h zero_le

private theorem pinnedWeightMean_two_le_of_spatial
    (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R] (μ : Measure (BandMatrix W ℓ)) [IsFiniteMeasure μ]
    (a : Site W ℓ) (ha : R a.1 a.1) (z : ℂ) {q C c : ℝ}
    (hW : 0<W) (hq : 0≤q) (hq' : q≤1/2) (hc : 0<c)
    (d : Fin ℓ → ℕ)
    (hSum : (∑ b, Real.exp (-(((c/12)/W)/8)*(d b:ℝ)))≤2*(1+(((c/12)/W)/8)⁻¹))
    (hVec : ∀ x : Site W ℓ,
      let ν := gaussianPinnedSampleLaw R a μ
      let E := ENNReal.ofReal (pinnedVectorPrefactor W C c*Real.exp (-(c/12)*d x.1/W))
      ((∫⁻ p, scalarSquarePower q (gaussianPinnedSampleLeft R z a p x) ∂ν)≤E) ∧
        ((∫⁻ p, scalarSquarePower q (gaussianPinnedSampleRight R z a p x) ∂ν)≤E)) :
    pinnedWeightMean R μ a 2 z≤
      (9*(31500*(max 1 C)^3*Real.exp c)*(2*(1+96/c))^8/Real.pi)*(W:ℝ)^140 := by
  let t := (c/12)/(W:ℝ)
  let P := pinnedVectorPrefactor W C c
  let K := pinnedWeightDecaySumBound W t
  let μ' := gaussianPinnedSampleLaw R a μ
  have ht : 0<t := by unfold t; positivity
  have hP : 1≤P := one_le_pinnedVectorPrefactor hW C hc.le
  have hK : 1≤K := one_le_pinnedWeightDecaySumBound hW ht
  have hS : (∑ x : Site W ℓ, Real.exp (-(t/8)*(d x.1:ℝ)))≤K :=
    sum_site_decay_le_of_block_decay d (t/8) _ hSum
  have hRate (x : Site W ℓ) : -(c/12)*(d x.1:ℝ)/W= -t*d x.1 := by unfold t; ring
  have hM (x : Site W ℓ) := hVec x
  simp_rw [hRate] at hM
  have h := lintegral_ofReal_normalizedTrace_pow_le_spatial μ' R
    (gaussianPinnedSampleLeft R z a) (gaussianPinnedSampleRight R z a) a ha
    (gaussianPinnedSampleLeft_at_pin R z a) (gaussianPinnedSampleRight_at_pin R z a)
    (measurable_gaussianPinnedSampleLeft_apply R z a) (measurable_gaussianPinnedSampleRight_apply R z a)
    hq hq' P t K hP ht.le hK (fun x ↦ d x.1) hS
    (fun x ↦ (hM x).1) (fun x ↦ (hM x).2) (k := 4) (by decide) (by decide)
  refine (pinnedWeightMean_two_le_of_traceBound R μ a ha z
    (mul_nonneg (zero_le_one.trans hP) (pow_nonneg (zero_le_one.trans hK) _)) h).trans ?_
  calc
    _ ≤ (3*(W:ℝ))^2*(P*((2*(1+96/c))*(W:ℝ)^2)^8)/Real.pi := by
      have hk := pow_le_pow_left₀ (zero_le_one.trans hK) (pinnedWeightDecaySumBound_le_quadratic hW hc) 8
      gcongr
    _ = _ := by unfold P pinnedVectorPrefactor; ring

theorem exists_pinnedSecondMoment_le_polynomial {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) :
    ∃ A>0, ∀ W : ℕ, 0<W → ∀ z∈bulk δ,
      (∀ ℓ : ℕ, ∀ a : Site W ℓ,
        pinnedWeightMean OpenAdjacent (openMatrixLaw W ℓ) a 2 z≤A*(W:ℝ)^140) ∧
      (∀ m : ℕ, ∀ a : Site W (m+3),
        pinnedWeightMean Adjacent (matrixLaw W (m+3)) a 2 z≤A*(W:ℝ)^140) := by
  obtain ⟨q,hq,hq',C,hC,c,hc,hDecay⟩ := exists_siteMinor_spatialDecay_allWidths hδ hδ'
  refine ⟨9*(31500*(max 1 C)^3*Real.exp c)*(2*(1+96/c))^8/Real.pi,by positivity,?_⟩
  intro W hW z hz
  have hNorm : ‖z‖≤1 := by
    change ‖z‖^2≤1-δ at hz
    nlinarith only [hz,hδ,norm_nonneg z]
  have hq'' : q≤1/2 := by linarith
  have hq₀ : 0≤q/12 := by positivity
  have hq₁ : q/12≤1/2 := by linarith
  have ht : 0<((c/12)/(W:ℝ))/8 := by positivity
  obtain ⟨hOpen,hRing⟩ := hDecay W hW z hz
  constructor
  · intro ℓ a
    apply pinnedWeightMean_two_le_of_spatial OpenAdjacent (openMatrixLaw W ℓ) a (Or.inl rfl) z
      hW hq₀ hq₁ hc (openBlockDistance a.1)
      ((sum_openBlockDecay_le a.1 ht).trans (min_le_right ..))
    intro x
    exact lintegral_openGaussianPinnedVectors_spatial_le hW z hNorm a x hq hq'' hc (hOpen ℓ a)
  · intro m a
    apply pinnedWeightMean_two_le_of_spatial Adjacent (matrixLaw W (m+3)) a (Or.inl rfl) z
      hW hq₀ hq₁ hc (cyclicBlockDistance a.1)
      ((sum_cyclicBlockDecay_le a.1 ht).trans (min_le_right ..))
    intro x
    exact lintegral_ringGaussianPinnedVectors_spatial_le hW z hNorm a x hq hq'' hc (hRing m a)

end NHBandPoisson
