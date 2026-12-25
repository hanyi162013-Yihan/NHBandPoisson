module

public import NHBandPoisson.PropositionThreeSix

/-! The exponential envelopes for every pair of sites and both
eigenvector orientations can be controlled by one nonnegative sum. -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace NHBandPoisson

variable {W ℓ : ℕ}

abbrev BulkCorrelationPair (W ℓ : ℕ) := Bool × Bool × Site W ℓ × Site W ℓ

noncomputable def weightedBulkCorrelationTerm
    (i : Site W ℓ) (d : Site W ℓ → Site W ℓ → ℕ) (δ c : ℝ)
    (b : BulkCorrelationPair W ℓ) (A : BandMatrix W ℓ)
    (j : Fin (Fintype.card (Site W ℓ))) : ℝ≥0∞ :=
  let x := b.2.2.1
  let y := b.2.2.2
  let z := orderedEigenvalues A j
  ENNReal.ofReal (Real.exp ((c/2)*d x y/(W:ℝ)^2))*
    (unitEigenvectorCoordinateMark i x y b.1 b.2.1 (z,A)*
      (bulk δ).indicator (fun _ ↦ (1:ℝ≥0∞)) z)

noncomputable def weightedBulkCorrelationSum
    (i : Site W ℓ) (d : Site W ℓ → Site W ℓ → ℕ) (δ c : ℝ) (A : BandMatrix W ℓ) : ℝ≥0∞ :=
  ∑ b : BulkCorrelationPair W ℓ,∑ j,weightedBulkCorrelationTerm i d δ c b A j

theorem measurable_weightedBulkCorrelationTerm
    (i : Site W ℓ) (d : Site W ℓ → Site W ℓ → ℕ) (δ c : ℝ)
    (b : BulkCorrelationPair W ℓ) (j : Fin (Fintype.card (Site W ℓ))) :
    Measurable (fun A ↦ weightedBulkCorrelationTerm i d δ c b A j) := by
  let z (A : BandMatrix W ℓ) := orderedEigenvalues A j
  have hz : Measurable z := measurable_orderedEigenvalues.eval (a := j)
  have hF : Measurable ((bulk δ).indicator (fun _ ↦ (1:ℝ≥0∞))) :=
    measurable_const.indicator ((isCompact_bulk δ).measurableSet)
  have hG := measurable_unitEigenvectorCoordinateMark i b.2.2.1 b.2.2.2 b.1 b.2.1
  exact ((hG.comp (hz.prodMk measurable_id)).mul (hF.comp hz)).const_mul _

theorem measurable_weightedBulkCorrelationSum
    (i : Site W ℓ) (d : Site W ℓ → Site W ℓ → ℕ) (δ c : ℝ) :
    Measurable (weightedBulkCorrelationSum i d δ c) :=
  Finset.measurable_fun_sum _ (fun b _ ↦ Finset.measurable_fun_sum _
    (fun j _ ↦ measurable_weightedBulkCorrelationTerm i d δ c b j))

set_option maxHeartbeats 1300000 in
theorem lintegral_weightedBulkCorrelationSum_le (μ : Measure (BandMatrix W ℓ))
    (i : Site W ℓ) (d : Site W ℓ → Site W ℓ → ℕ) {δ p C c : ℝ} (hC : 0≤C) (hc : 0≤c)
    (hBound : BoxSpatialCorrelationBound μ i d δ p C c) :
    (∫⁻ A,weightedBulkCorrelationSum i d δ c A ∂μ)≤
      ENNReal.ofReal (4*C*((W*ℓ:ℕ):ℝ)^2*(W:ℝ)^386)*(volume : Measure ℂ) (bulk δ) := by
  let F := (bulk δ).indicator (fun _ ↦ (1:ℝ≥0∞))
  have hF : Measurable F := measurable_const.indicator ((isCompact_bulk δ).measurableSet)
  let V := (volume : Measure ℂ) (bulk δ)
  let K := ENNReal.ofReal (C*(W:ℝ)^386)
  have hB (b : BulkCorrelationPair W ℓ) :
      (∫⁻ A,∑ j,weightedBulkCorrelationTerm i d δ c b A j ∂μ)≤K*V := by
    let x := b.2.2.1
    let y := b.2.2.2
    let e : ℝ := c*d x y/(W:ℝ)^2
    have he : 0≤e := by unfold e; positivity
    let H (q : ℂ × BandMatrix W ℓ) := unitEigenvectorCoordinateMark i x y b.1 b.2.1 q
    have hH : Measurable H := measurable_unitEigenvectorCoordinateMark i x y b.1 b.2.1
    let G (A : BandMatrix W ℓ) :=
      ∑ j : Fin (Fintype.card (Site W ℓ)),H (orderedEigenvalues A j,A)*F (orderedEigenvalues A j)
    have hG : Measurable G := by
      apply Finset.measurable_fun_sum
      intro j _
      have hz := measurable_orderedEigenvalues.eval (a := j)
      exact (hH.comp (hz.prodMk measurable_id)).mul (hF.comp hz)
    have hT (A : BandMatrix W ℓ) :
        (∑ j,weightedBulkCorrelationTerm i d δ c b A j)=ENNReal.ofReal (Real.exp (e/2))*G A := by
      unfold G weightedBulkCorrelationTerm
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      change ENNReal.ofReal (Real.exp ((c/2)*d x y/(W:ℝ)^2))*_ = ENNReal.ofReal (Real.exp (e/2))*_
      rw [show (c/2)*d x y/(W:ℝ)^2=e/2 by unfold e; ring]
    simp_rw [hT]
    rw [lintegral_const_mul _ hG]
    have h := (hBound x y (bulk δ) ((isCompact_bulk δ).measurableSet) Subset.rfl).1 b.1 b.2.1
    change (∫⁻ A,G A ∂μ)≤ENNReal.ofReal (C*(W:ℝ)^386*Real.exp (-c*d x y/(W:ℝ)^2))*V at h
    rw [show -c*d x y/(W:ℝ)^2=-e by unfold e; ring] at h
    refine (mul_le_mul' le_rfl h).trans ?_
    rw [← mul_assoc,← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    apply mul_le_mul' _ le_rfl
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = (C*(W:ℝ)^386)*(Real.exp (e/2)*Real.exp (-e)) := by ring
      _ = (C*(W:ℝ)^386)*Real.exp (-(e/2)) := by rw [← Real.exp_add]; congr 2; ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by linarith))
  unfold weightedBulkCorrelationSum
  rw [lintegral_finsetSum _ (fun b _ ↦ Finset.measurable_fun_sum _
    (fun j _ ↦ measurable_weightedBulkCorrelationTerm i d δ c b j))]
  refine (Finset.sum_le_sum (fun b _ ↦ hB b)).trans_eq ?_
  have hCard : Fintype.card (BulkCorrelationPair W ℓ)=4*(W*ℓ)^2 := by
    simp only [BulkCorrelationPair,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
    ring
  rw [Finset.sum_const,Finset.card_univ,hCard,nsmul_eq_mul,← mul_assoc,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  unfold V
  apply congrArg (fun a : ℝ ↦ ENNReal.ofReal a*(volume : Measure ℂ) (bulk δ))
  push_cast
  ring

end NHBandPoisson
