module

public import NHBandPoisson.GaussianPinnedLeftDecay
public import NHBandPoisson.PinnedCandidateDecay

/-! A common fractional exponent and envelope for both conditioned
vectors on open and periodic boxes. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal

namespace NHBandPoisson

variable {W ℓ m : ℕ}

noncomputable def pinnedVectorPrefactor (W : ℕ) (C c : ℝ) : ℝ :=
  31500*(max 1 C)^3*Real.exp c*(W:ℝ)^122

theorem one_le_pinnedVectorPrefactor (hW : 0<W) (C : ℝ) {c : ℝ} (hc : 0≤c) :
    1≤pinnedVectorPrefactor W C c := by
  have hw : (1:ℝ)≤W := by exact_mod_cast hW
  unfold pinnedVectorPrefactor
  calc
    _ ≤ (31500*1*1*1:ℝ) := by norm_num
    _ ≤ _ := by
      gcongr
      · exact one_le_pow₀ (le_max_left ..)
      · exact Real.one_le_exp_iff.mpr hc
      · exact one_le_pow₀ hw

theorem pinnedVectorPrefactor_ge_left (hW : 0<W) (C c : ℝ) :
    105*max 1 C*Real.exp c*(W:ℝ)^40≤pinnedVectorPrefactor W C c := by
  have hw : (1:ℝ)≤W := by exact_mod_cast hW
  unfold pinnedVectorPrefactor
  gcongr
  · norm_num
  · simpa only [pow_one] using pow_le_pow_right₀ (le_max_left (1:ℝ) C) (show 1≤3 by decide)
  · decide

theorem pinnedVectorPrefactor_ge_right (hW : 0<W) (C : ℝ) {c : ℝ} (hc : 0≤c) :
    (6*max 1 C*Real.exp (c/2))*(W:ℝ)^40≤pinnedVectorPrefactor W C c := by
  refine le_trans ?_ (pinnedVectorPrefactor_ge_left hW C c)
  gcongr
  · norm_num
  · linarith

theorem pinnedVectorPrefactor_ge_leftDifference (hW : 0<W) (C : ℝ) {c : ℝ} (hc : 0≤c) :
    31500*(max 1 C)^3*(W:ℝ)^122≤pinnedVectorPrefactor W C c := by
  unfold pinnedVectorPrefactor
  have h : 1≤Real.exp c := Real.one_le_exp_iff.mpr hc
  have h' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h
    (by positivity : 0≤31500*(max 1 C)^3)) (by positivity : 0≤(W:ℝ)^122)
  simpa only [mul_one] using h'

theorem pinnedVectorPrefactor_ge_rightDifference (hW : 0<W) (C : ℝ) {c : ℝ} (hc : 0≤c) :
    72*(max 1 C)^2*(W:ℝ)^81≤pinnedVectorPrefactor W C c := by
  have hw : (1:ℝ)≤W := by exact_mod_cast hW
  refine le_trans ?_ (pinnedVectorPrefactor_ge_leftDifference hW C hc)
  gcongr <;> first | exact le_max_left .. | norm_num

theorem lintegral_scalarSquarePower_le_expEnvelope_of_largerPower {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℂ) (hf : Measurable f)
    {p q B t : ℝ} (hp : 0<p) (hpq : p≤q) (hB : 1≤B)
    (h : (∫⁻ ω, scalarSquarePower q (f ω) ∂μ)≤ENNReal.ofReal (B*Real.exp t)) :
    (∫⁻ ω, scalarSquarePower p (f ω) ∂μ)≤ENNReal.ofReal (B*Real.exp (t*(p/q))) := by
  have hq := hp.trans_le hpq
  have hr : 0≤p/q := (div_pos hp hq).le
  exact (lintegral_scalarSquarePower_le_largerPower μ f hf hp hpq).trans
    ((ENNReal.rpow_le_rpow h hr).trans (ofReal_expEnvelope_rpow_le B t hB hr
      (div_le_one_of_le₀ hpq hq.le)))

theorem lintegral_gaussianPinnedVectors_spatial_le
    (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (μ : Measure (BandMatrix W ℓ)) [IsProbabilityMeasure μ] (hW : 0<W)
    (hμ : μ=supportedBoxLaw (fun p : Site W ℓ × Site W ℓ ↦ R p.1.1 p.2.1))
    (hR : ∀ ⦃u v⦄, R u v → R v u)
    (z : ℂ) (hz : ‖z‖≤1) (a x : Site W ℓ) (ha : R a.1 a.1)
    (d : Fin ℓ → Fin ℓ → ℕ) (hSelf : d a.1 a.1=0)
    (hSymm : ∀ u v, d u v=d v u) (hTriangle : ∀ i j k, d i k≤d i j+d j k)
    (hStep : ∀ y, R a.1 y → d a.1 y≤1) (hCard : (minorBlockNeighbors R a.1).card≤2)
    (hSupp : ∀ᵐ A ∂μ, ∀ i j : Site W ℓ, ¬R i.1 j.1 → A i j=0)
    {q C c : ℝ} (hq : 0<q) (hq' : q≤1/2) (hc : 0<c)
    (hMinor : BoxMinorEntryDecay μ d z a q C c) :
    let ν := Measure.pi (fun _ : AdjacentRowColumns R a ↦ entryLaw W)
    let E := ENNReal.ofReal (pinnedVectorPrefactor W C c*Real.exp (-(c/12)*d a.1 x.1/W))
    ((∫⁻ p, scalarSquarePower (q/12) (gaussianPinnedLeftCandidate (fun p ↦ R p.1.1 p.2.1) p.1 z a p.2 x)
      ∂μ.prod ν)≤E) ∧ ((∫⁻ p, scalarSquarePower (q/12) (pinnedRowCandidate p.1 z a x) ∂μ.prod ν)≤E) := by
  let ν := Measure.pi (fun _ : AdjacentRowColumns R a ↦ entryLaw W)
  let ρ := μ.prod ν
  let P := pinnedVectorPrefactor W C c
  let t := -(c/2)*(d a.1 x.1 : ℝ)/W
  let L (p : BandMatrix W ℓ × (AdjacentRowColumns R a → ℂ)) :=
    gaussianPinnedLeftCandidate (fun p ↦ R p.1.1 p.2.1) p.1 z a p.2 x
  have hLMeas : Measurable L :=
    measurable_gaussianPinnedLeftCandidate_apply (fun p ↦ R p.1.1 p.2.1) z a x
  let F (A : BandMatrix W ℓ) := pinnedRowCandidate A z a x
  have hF : Measurable F := measurable_pinnedRowCandidate_value z a x
  have hP : 1≤P := one_le_pinnedVectorPrefactor hW C hc.le
  have hSmall : 0<q/12 := by positivity
  have hSmall' : q/12≤q/2 := by linarith
  have hExp : t*(q/12/(q/2))=-(c/12)*(d a.1 x.1 : ℝ)/W := by
    have hRatio : q/12/(q/2)=1/6 := by
      field_simp [hq.ne']
      norm_num
    rw [hRatio]
    unfold t
    ring
  constructor
  · have h := lintegral_gaussianPinnedLeftCandidate_spatialDecay R μ hW z hz a x ha hCard d hSelf hTriangle
      hStep hq hq' hc.le hMinor
    have hB : (∫⁻ p, scalarSquarePower (q/2) (L p) ∂ρ)≤ENNReal.ofReal (P*Real.exp t) :=
      h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (pinnedVectorPrefactor_ge_left hW C c)
        (Real.exp_nonneg _)))
    have h' := lintegral_scalarSquarePower_le_expEnvelope_of_largerPower ρ L hLMeas hSmall hSmall' hP hB
    rwa [hExp] at h'
  · have hSupp' : ∀ᵐ A ∂supportedBoxLaw (fun p : Site W ℓ × Site W ℓ ↦ R p.1.1 p.2.1),
        ∀ i j : Site W ℓ, ¬R i.1 j.1 → A i j=0 := hμ ▸ hSupp
    have hM' := hMinor
    rw [hμ] at hM'
    have h := lintegral_pinnedRowCandidate_le_of_minorDecay R hR hW z a x d hSelf hTriangle
      (fun y hy ↦ hSymm a.1 y ▸ hStep y hy) hCard hq hq' hc hSupp' hM'
    rw [← hμ,hSymm x.1 a.1] at h
    have hB : (∫⁻ A, scalarSquarePower (q/2) (F A) ∂μ)≤ENNReal.ofReal (P*Real.exp t) :=
      h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (pinnedVectorPrefactor_ge_right hW C hc.le)
        (Real.exp_nonneg _)))
    have h' := lintegral_scalarSquarePower_le_expEnvelope_of_largerPower μ F hF hSmall hSmall' hP hB
    rw [hExp] at h'
    change (∫⁻ p, scalarSquarePower (q/12) (F p.1) ∂ρ)≤_
    exact ((measurePreserving_fst (μ := μ) (ν := ν)).lintegral_comp
      ((measurable_scalarSquarePower (q/12)).comp hF)).trans_le h'

theorem lintegral_openGaussianPinnedVectors_spatial_le (hW : 0<W)
    (z : ℂ) (hz : ‖z‖≤1) (a x : Site W ℓ) {q C c : ℝ}
    (hq : 0<q) (hq' : q≤1/2) (hc : 0<c)
    (hMinor : BoxMinorEntryDecay (openMatrixLaw W ℓ) openBlockDistance z a q C c) :
    let ν := Measure.pi (fun _ : AdjacentRowColumns OpenAdjacent a ↦ entryLaw W)
    let μ := (openMatrixLaw W ℓ).prod ν
    let E := ENNReal.ofReal (pinnedVectorPrefactor W C c*Real.exp (-(c/12)*openBlockDistance a.1 x.1/W))
    ((∫⁻ p, scalarSquarePower (q/12) (gaussianPinnedLeftCandidate
      (fun p ↦ OpenAdjacent p.1.1 p.2.1) p.1 z a p.2 x) ∂μ)≤E) ∧
    ((∫⁻ p, scalarSquarePower (q/12) (pinnedRowCandidate p.1 z a x) ∂μ)≤E) :=
  lintegral_gaussianPinnedVectors_spatial_le OpenAdjacent (openMatrixLaw W ℓ) hW rfl
    (fun {_ _} h ↦ openAdjacent_comm.mp h) z hz a x (Or.inl rfl) openBlockDistance
    (openBlockDistance_self a.1) openBlockDistance_comm openBlockDistance_triangle
    (fun _ hy ↦ openBlockDistance_le_one_of_adjacent hy) (card_open_minorBlockNeighbors_le_two _)
    (ae_openMatrixLaw_supported W ℓ) hq hq' hc hMinor

theorem lintegral_ringGaussianPinnedVectors_spatial_le (hW : 0<W)
    (z : ℂ) (hz : ‖z‖≤1) (a x : Site W (m+3)) {q C c : ℝ}
    (hq : 0<q) (hq' : q≤1/2) (hc : 0<c)
    (hMinor : BoxMinorEntryDecay (matrixLaw W (m+3)) cyclicBlockDistance z a q C c) :
    let ν := Measure.pi (fun _ : AdjacentRowColumns Adjacent a ↦ entryLaw W)
    let μ := (matrixLaw W (m+3)).prod ν
    let E := ENNReal.ofReal (pinnedVectorPrefactor W C c*Real.exp (-(c/12)*cyclicBlockDistance a.1 x.1/W))
    ((∫⁻ p, scalarSquarePower (q/12) (gaussianPinnedLeftCandidate
      (fun p ↦ Adjacent p.1.1 p.2.1) p.1 z a p.2 x) ∂μ)≤E) ∧
    ((∫⁻ p, scalarSquarePower (q/12) (pinnedRowCandidate p.1 z a x) ∂μ)≤E) :=
  lintegral_gaussianPinnedVectors_spatial_le Adjacent (matrixLaw W (m+3)) hW rfl
    (@adjacent_symm (m+3)) z hz a x (Or.inl rfl) cyclicBlockDistance
    (cyclicBlockDistance_self a.1) cyclicBlockDistance_comm cyclicBlockDistance_triangle
    (fun _ hy ↦ cyclicBlockDistance_le_one_of_adjacent hy) (card_ring_minorBlockNeighbors_le_two _)
    (ae_ringMatrixLaw_supported W (m+3)) hq hq' hc hMinor

end NHBandPoisson
