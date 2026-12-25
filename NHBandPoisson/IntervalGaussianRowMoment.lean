module

public import NHBandPoisson.GaussianRowNoiseMoment
public import NHBandPoisson.FractionalProductEnvelope

/-! Average the coupled conditioned-row comparison against the matrix
law and the independent Gaussian row noise. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal BigOperators Matrix ComplexConjugate

namespace NHBandPoisson

variable {W ℓ r : ℕ}

theorem measurable_gaussianPinnedBoxRow_apply (P : BoxEntrySupport W ℓ) [DecidablePred P]
    (z : ℂ) (a : Site W ℓ) (j : BoxRowColumns P a) :
    Measurable (fun p : BandMatrix W ℓ × (BoxRowColumns P a → ℂ) ↦
      gaussianPinnedBoxRow P p.1 z a p.2 j) := by
  let J := BoxRowColumns P a
  let C (p : BandMatrix W ℓ × (J → ℂ)) (j : J) := pinnedRowCandidate p.1 z a j.val
  have hC (k : J) : Measurable (fun p ↦ C p k) := (measurable_pinnedRowCandidate_value z a k.val).comp measurable_fst
  have hX (k : J) : Measurable (fun p : BandMatrix W ℓ × (J → ℂ) ↦ p.2 k) :=
    (measurable_pi_apply k).comp measurable_snd
  have hN : Measurable (fun p ↦ ∑ k : J, ‖C p k‖^2) :=
    Finset.measurable_fun_sum _ fun k _ ↦ (hC k).norm.pow_const 2
  have hD : Measurable (fun p ↦ ((∑ k : J, ‖C p k‖^2 : ℝ):ℂ)) :=
    Complex.continuous_ofReal.measurable.comp hN
  have hL : Measurable (fun p ↦ conj (C p j)/((∑ k : J, ‖C p k‖^2 : ℝ):ℂ)) :=
    (Complex.continuous_conj.measurable.comp (hC j)).div hD
  have hS : Measurable (fun p : BandMatrix W ℓ × (J → ℂ) ↦ ∑ k : J, C p k*p.2 k) :=
    Finset.measurable_fun_sum _ fun k _ ↦ (hC k).mul (hX k)
  exact ((hX j).sub (hL.mul hS)).add (hL.mul_const z)

noncomputable def boxIntervalGaussianRowDifference
    (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R] (e : Site W r ↪ Site W ℓ) (a : Site W r)
    (hAdj : ∀ x : Site W r, R (e a).1 (e x).1 ↔ OpenAdjacent a.1 x.1)
    (hNoCut : ∀ v : RestrictionExterior e, ¬R (e a).1 v.val.1) (z : ℂ)
    (x : BoxRowColumns (fun p : Site W r × Site W r ↦ OpenAdjacent p.1.1 p.2.1) a)
    (A : BandMatrix W ℓ) (ξ : BoxRowColumns (fun p : Site W ℓ × Site W ℓ ↦ R p.1.1 p.2.1) (e a) → ℂ) : ℂ :=
  let f := intervalRowColumnsEquiv R e a hAdj hNoCut
  gaussianPinnedBoxRow (fun p ↦ R p.1.1 p.2.1) A z (e a) ξ (f x) -
    gaussianPinnedBoxRow (fun p ↦ OpenAdjacent p.1.1 p.2.1) (A.submatrix e e) z a (ξ ∘ f) x

theorem measurable_boxIntervalGaussianRowDifference
    (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R] (e : Site W r ↪ Site W ℓ) (a : Site W r)
    (hAdj : ∀ x : Site W r, R (e a).1 (e x).1 ↔ OpenAdjacent a.1 x.1)
    (hNoCut : ∀ v : RestrictionExterior e, ¬R (e a).1 v.val.1) (z : ℂ)
    (x : BoxRowColumns (fun p : Site W r × Site W r ↦ OpenAdjacent p.1.1 p.2.1) a) :
    Measurable (fun p : BandMatrix W ℓ ×
        (BoxRowColumns (fun p : Site W ℓ × Site W ℓ ↦ R p.1.1 p.2.1) (e a) → ℂ) ↦
      boxIntervalGaussianRowDifference R e a hAdj hNoCut z x p.1 p.2) := by
  let P : BoxEntrySupport W ℓ := fun p ↦ R p.1.1 p.2.1
  let Q : BoxEntrySupport W r := fun p ↦ OpenAdjacent p.1.1 p.2.1
  let : DecidablePred P := fun _ ↦ inferInstanceAs (Decidable (R _ _))
  let : DecidablePred Q := fun _ ↦ inferInstanceAs (Decidable (OpenAdjacent _ _))
  let I := BoxRowColumns Q a
  let J := BoxRowColumns P (e a)
  let f : I ≃ J := intervalRowColumnsEquiv R e a hAdj hNoCut
  have hA : Measurable (fun p : BandMatrix W ℓ × (J → ℂ) ↦ p.1.submatrix e e) :=
    (continuous_id.matrix_submatrix e e).measurable.comp measurable_fst
  have hξ : Measurable (fun p : BandMatrix W ℓ × (J → ℂ) ↦ p.2 ∘ f) :=
    measurable_pi_iff.mpr fun j : I ↦ (measurable_pi_apply (f j)).comp measurable_snd
  let F (p : BandMatrix W ℓ × (J → ℂ)) := gaussianPinnedBoxRow P p.1 z (e a) p.2 (f x)
  let G (p : BandMatrix W r × (I → ℂ)) := gaussianPinnedBoxRow Q p.1 z a p.2 x
  have hF : Measurable F := measurable_gaussianPinnedBoxRow_apply P z (e a) (f x)
  have hG : Measurable G := measurable_gaussianPinnedBoxRow_apply Q z a x
  change Measurable (fun p : BandMatrix W ℓ × (J → ℂ) ↦ F p - G (p.1.submatrix e e,p.2 ∘ f))
  exact hF.sub (hG.comp (hA.prodMk hξ))

theorem lintegral_boxIntervalGaussianRowDifference_le
    (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R] (μ : Measure (BandMatrix W ℓ)) [SFinite μ]
    (hW : 0<W) (e : Site W r ↪ Site W ℓ) (a : Site W r)
    (hAdj : ∀ x : Site W r, R (e a).1 (e x).1 ↔ OpenAdjacent a.1 x.1)
    (hNoCut : ∀ v : RestrictionExterior e, ¬R (e a).1 v.val.1) (z : ℂ) (hz : ‖z‖≤1)
    (x : BoxRowColumns (fun p : Site W r × Site W r ↦ OpenAdjacent p.1.1 p.2.1) a)
    {p : ℝ} (hp : 0<p) (hp' : p≤1/2) (D : ℝ≥0∞)
    (hRight : ∀ y : Site W r, OpenAdjacent a.1 y.1 →
      (∫⁻ A, scalarSquarePower p (boxIntervalPinnedCandidateDifference e z a y A) ∂μ)≤D) :
    (∫⁻ u, scalarSquarePower p (boxIntervalGaussianRowDifference R e a hAdj hNoCut z x u.1 u.2)
      ∂μ.prod (Measure.pi (fun _ : BoxRowColumns (fun p : Site W ℓ × Site W ℓ ↦ R p.1.1 p.2.1) (e a) ↦ entryLaw W)))≤
      ENNReal.ofReal (140*(W:ℝ)^2)*D := by
  let I := BoxRowColumns (fun p : Site W r × Site W r ↦ OpenAdjacent p.1.1 p.2.1) a
  let J := BoxRowColumns (fun p : Site W ℓ × Site W ℓ ↦ R p.1.1 p.2.1) (e a)
  let ν := Measure.pi (fun _ : J ↦ entryLaw W)
  let f := intervalRowColumnsEquiv R e a hAdj hNoCut
  let F (j : I) (A : BandMatrix W ℓ) := boxIntervalPinnedCandidateDifference e z a j.val A
  let G (ξ : J → ℂ) := 4*(∑ j : I, ‖ξ (f j)‖)+3*‖z‖
  let T (u : BandMatrix W ℓ × (J → ℂ)) := boxIntervalGaussianRowDifference R e a hAdj hNoCut z x u.1 u.2
  have hF (j : I) : Measurable (F j) := measurable_boxIntervalPinnedCandidateDifference e z a j.val
  have hG : Measurable G :=
    ((Finset.measurable_fun_sum _ (fun j _ ↦ (measurable_pi_apply (f j)).norm)).const_mul 4).add_const _
  have hG₀ (ξ : J → ℂ) : 0≤G ξ := by unfold G; positivity
  have hFG (u : BandMatrix W ℓ × (J → ℂ)) : ‖T u‖≤G u.2*∑ j : I, ‖F j u.1‖ :=
    norm_gaussianPinnedIntervalRow_sub_le R e a hAdj hNoCut u.1 z u.2 x
  have hCard₀ : Fintype.card I≤3*W+1 :=
    card_boxRowColumns_le_of_neighbors OpenAdjacent a (card_open_minorBlockNeighbors_le_two a.1)
  have hCard : Fintype.card I≤4*W := by omega
  have hN : 8*Fintype.card I+3≤35*W := by omega
  have hN' : ((8*Fintype.card I : ℕ):ℝ≥0∞)+3 ≤ ((35*W : ℕ):ℝ≥0∞) := by exact_mod_cast hN
  have hNoise : (∫⁻ ξ, ENNReal.ofReal ((G ξ)^(2*p)) ∂ν)≤((35*W:ℕ):ℝ≥0∞) :=
    (lintegral_gaussianRowNoiseEnvelope_le hW f z hz (by positivity : 0<2*p)
      (by linarith : 2*p≤1)).trans hN'
  have hCandidates : (∑ j : I, ∫⁻ A, scalarSquarePower p (F j A) ∂μ)≤
      ((4*W:ℕ):ℝ≥0∞)*D := by
    calc
      _ ≤ ∑ _j : I, D := Finset.sum_le_sum fun j _ ↦ hRight j.val j.property
      _ = ((Fintype.card I:ℕ):ℝ≥0∞)*D := by simp
      _ ≤ _ := mul_le_mul_left (by exact_mod_cast hCard) _
  calc
    _ ≤ (∑ j : I, ∫⁻ A, scalarSquarePower p (F j A) ∂μ) *
        ∫⁻ ξ, ENNReal.ofReal ((G ξ)^(2*p)) ∂ν :=
      lintegral_scalarSquarePower_le_prod_sum μ ν F hF G hG hG₀ T hp hp'
        (Filter.Eventually.of_forall hFG)
    _ ≤ (((4*W:ℕ):ℝ≥0∞)*D)*((35*W:ℕ):ℝ≥0∞) := mul_le_mul' hCandidates hNoise
    _ = _ := by
      rw [← ENNReal.ofReal_natCast (4*W), ← ENNReal.ofReal_natCast (35*W)]
      rw [mul_right_comm,← ENNReal.ofReal_mul (by positivity)]
      congr 2
      push_cast
      ring

end NHBandPoisson
