module

public import NHBandPoisson.BoundedFractionalLp
public import NHBandPoisson.PinnedOuterProductMoments
public import NHBandPoisson.GaussianPinnedTraceWeight

/-! Moments of the normalized trace and its change follow by summing
bounded diagonal coordinates. -/

@[expose] public section

open MeasureTheory
open scoped Matrix BigOperators ENNReal Matrix.Norms.Frobenius

namespace NHBandPoisson

variable {Ω : Type*} [MeasurableSpace Ω] {W ℓ : ℕ}

theorem lintegral_scalarSquarePower_normalizedPinnedOuterProduct_diag_le
    (μ : Measure Ω) (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R] (l r : Ω → BandVector W ℓ)
    (a x : Site W ℓ) (ha : R a.1 a.1) (hl : ∀ ω, l ω a=1) (hr : ∀ ω, r ω a=1)
    (hlx : Measurable (fun ω ↦ l ω x)) (hrx : Measurable (fun ω ↦ r ω x))
    {q : ℝ} (hq : 0≤q) :
    (∫⁻ ω, scalarSquarePower (q/2) (normalizedPinnedOuterProduct R (l ω) (r ω) x x) ∂μ)≤
      (∫⁻ ω, scalarSquarePower q (l ω x) ∂μ)^(1/2 : ℝ) *
      (∫⁻ ω, scalarSquarePower q (r ω x) ∂μ)^(1/2 : ℝ) := by
  refine le_trans ?_ (lintegral_scalarSquarePower_mul_two_le μ _ _ hlx hrx q)
  apply lintegral_mono
  intro ω
  apply scalarSquarePower_mono_norm (by positivity : 0≤q/2)
  exact norm_normalizedPinnedOuterProduct_entry_le_prod R (l ω) (r ω)
    (one_le_norm_activePinnedOuterProduct R (l ω) (r ω) a ha (hl ω) (hr ω)) x x

theorem norm_normalizedPinnedOuterProduct_diag_le_one
    (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R] (l r : BandVector W ℓ)
    (a x : Site W ℓ) (ha : R a.1 a.1) (hl : l a=1) (hr : r a=1) :
    ‖normalizedPinnedOuterProduct R l r x x‖≤1 :=
  (norm_entry_le_frobeniusNorm _ x x).trans_eq (norm_normalizedPinnedOuterProduct R l r a ha hl hr)

theorem lintegral_scalarSquarePower_normalizedPinnedOuterProduct_diag_sub_le
    (μ : Measure Ω) (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R] (l r l' r' : Ω → BandVector W ℓ)
    (a x : Site W ℓ) (ha : R a.1 a.1)
    (hl : ∀ ω, l ω a=1) (hr : ∀ ω, r ω a=1) (hl' : ∀ ω, l' ω a=1) (hr' : ∀ ω, r' ω a=1)
    (hL : ∀ i, Measurable (fun ω ↦ l ω i)) (hR : ∀ i, Measurable (fun ω ↦ r ω i))
    (hL' : ∀ i, Measurable (fun ω ↦ l' ω i)) (hR' : ∀ i, Measurable (fun ω ↦ r' ω i))
    {q : ℝ} (hq : 0<q) (hq' : q≤1) :
    (∫⁻ ω, scalarSquarePower (q/2) (normalizedPinnedOuterProduct R (l ω) (r ω) x x
      -normalizedPinnedOuterProduct R (l' ω) (r' ω) x x) ∂μ)≤
      ENNReal.ofReal ((2:ℝ)^q) *
        (sumRootCoordinateMoment μ q (fun ω i ↦ l ω i-l' ω i) * sumRootCoordinateMoment μ q r +
          sumRootCoordinateMoment μ q l' * sumRootCoordinateMoment μ q (fun ω i ↦ r ω i-r' ω i)) := by
  let K (ω : Ω) := activePinnedOuterProduct R (l ω) (r ω)-activePinnedOuterProduct R (l' ω) (r' ω)
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal ((2:ℝ)^q)*squareMassPower (q/2) (K ω) ∂μ := by
      apply lintegral_mono
      intro ω
      have h := scalarSquarePower_normalizedPinnedOuterProduct_entry_sub_le R (l ω) (r ω) (l' ω) (r' ω)
        a ha (hl ω) (hr ω) (hl' ω) (hr' ω) x x (show 0≤q/2 by positivity)
      simpa only [K,show 2*(q/2)=q by ring] using h
    _ = ENNReal.ofReal ((2:ℝ)^q)*(∫⁻ ω, squareMassPower (q/2) (K ω) ∂μ) := by
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := mul_le_mul_right
      (lintegral_squareMassPower_activePinnedOuterProduct_sub_le μ R l r l' r' hL hR hL' hR' hq hq') _

theorem lintegral_ofReal_trace_norm_pow_le_of_diag
    (μ : Measure Ω) (A : Ω → BandMatrix W ℓ) (hA : ∀ i, Measurable (fun ω ↦ A ω i i))
    {q B : ℝ} (E : Site W ℓ → ℝ≥0∞) {k : ℕ} (hq : 0≤q) (hk : 0<k) (hqk : 2*q≤k)
    (hB : 0≤B) (hSup : ∀ i, ∀ᵐ ω ∂μ, ‖A ω i i‖≤B)
    (hMom : ∀ i, (∫⁻ ω, scalarSquarePower q (A ω i i) ∂μ)≤E i) :
    (∫⁻ ω, ENNReal.ofReal (‖(A ω).trace‖^k) ∂μ)≤
      (∑ i, (ENNReal.ofReal (B^((k:ℝ)-2*q))*E i)^(1/(k:ℝ)))^k := by
  simp only [Matrix.trace,Matrix.diag]
  refine (lintegral_ofReal_norm_sum_pow_le μ (fun i ω ↦ A ω i i) hA hk).trans ?_
  apply pow_le_pow_left'
  apply Finset.sum_le_sum
  intro i _
  apply ENNReal.rpow_le_rpow _ (by positivity)
  exact (lintegral_ofReal_norm_pow_le_of_bounded_smallPower μ _ hq hqk hB (hSup i)).trans
    (mul_le_mul_right (hMom i) _)

end NHBandPoisson
