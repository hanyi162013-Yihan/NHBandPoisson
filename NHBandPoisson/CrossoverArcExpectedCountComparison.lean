module

public import NHBandPoisson.CrossoverArcClosedPartitionComparison
public import NHBandPoisson.CrossoverArcEndpointTraceMeasurable

/-! Integration of the pointwise count comparison for a fixed bounded
shift vector. The four expected traces can be estimated separately. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace NHBandPoisson

open Polynomial

theorem ae_crossoverRingArcPencilPolynomial_shifted_separable
    {W L : ℕ} (hW : 0<W) (V : Finset (Fin L)) (t : ℂ) {ε : ℂ} (hε : ε≠0) :
    ∀ᵐ X ∂matrixLaw W L,
      (crossoverRingArcPencilPolynomial V (crossoverArcAddGaussianShift V (ε*t,X)) 0 ε).Separable := by
  let d (i : Fin L) := -(if i∈V then t else 0)
  filter_upwards [ae_crossoverRingArcPencilPolynomial_separable hW V d hε] with X hp
  have he := crossoverRingArcPencilPolynomial_shiftProfile V X 0 ε t
  rw [he]
  simpa [d] using hp

set_option maxHeartbeats 1700000 in
theorem lintegral_crossoverCountVectorCost_fullRingShifted_le_middleRestrictionTerms
    {W L : ℕ} (hW : 0<W) {I J : Type*} [Fintype I] [Fintype J]
    (B V C K : J→Finset (Fin L)) (hCK : ∀ j,C j⊆K j) (hKB : ∀ j,K j⊆B j) (hKV : ∀ j,K j⊆V j)
    (hDis : Pairwise (fun i j ↦ Disjoint (B i) (B j))) (hCov : ∀ b,∃ j,b∈B j)
    (t : J→ℂ) {ε : ℂ} (hε : ε≠0) (D : I→Set ℂ) (hD : ∀ i,MeasurableSet (D i)) :
    let U : Finset (Site W L) := Finset.univ
    let A (R : Finset (Fin L)) := R.product (Finset.univ : Finset (Fin W))
    let F i := (D i).indicator (fun _ ↦ (1:ℂ))
    let H (b : Site W L) := crossoverArcShiftProfile B t b.1
    let P (j : J) (_ : Site W L) := t j
    let T (Q R : Finset (Site W L)) (g : Site W L→ℂ) (i : I) (X : BandMatrix W L) :=
      crossoverArcEndpointTrace Q X g (crossoverArcSiteIndicator R) ε (F i)
    (∫⁻ X,crossoverCountTransportCost
      ((fun i ↦ crossoverArcWindowEquationCount Finset.univ X (fun b ↦ -crossoverArcShiftProfile B t b) ε (D i)),
        sumCountVectors (fun j i ↦ crossoverArcShiftedWindowCount (V j) 0 ε (D i) (X,t j))) ∂matrixLaw W L) ≤
    ∑ i,∑ j, ((∫⁻ X,‖T U (A (C j)) H i X-T (A (K j)) (A (C j)) H i X‖ₑ ∂matrixLaw W L)+
      (∫⁻ X,‖T (A (V j)) (A (C j)) (P j) i X-T (A (K j)) (A (C j)) (P j) i X‖ₑ ∂matrixLaw W L)+
      (∫⁻ X,‖T U (A (B j)\A (C j)) H i X‖ₑ ∂matrixLaw W L)+
      (∫⁻ X,‖T (A (V j)) (A (V j)\A (C j)) (P j) i X‖ₑ ∂matrixLaw W L)) := by
  intro U A F H P T
  let μ := matrixLaw W L
  let E₁ i j (X : BandMatrix W L) := ‖T U (A (C j)) H i X-T (A (K j)) (A (C j)) H i X‖ₑ
  let E₂ i j (X : BandMatrix W L) := ‖T (A (V j)) (A (C j)) (P j) i X-T (A (K j)) (A (C j)) (P j) i X‖ₑ
  let E₃ i j (X : BandMatrix W L) := ‖T U (A (B j)\A (C j)) H i X‖ₑ
  let E₄ i j (X : BandMatrix W L) := ‖T (A (V j)) (A (V j)\A (C j)) (P j) i X‖ₑ
  let E i j (X : BandMatrix W L) := E₁ i j X+E₂ i j X+E₃ i j X+E₄ i j X
  have hT (Q R : Finset (Site W L)) (g : Site W L→ℂ) (i : I) : Measurable (T Q R g i) := by
    have hf : Measurable (F i) := measurable_const.indicator (hD i)
    exact measurable_crossoverArcEndpointTrace Q g (crossoverArcSiteIndicator R) ε hf
  have hE₁ i j : Measurable (E₁ i j) :=
    ((hT U (A (C j)) H i).sub (hT (A (K j)) (A (C j)) H i)).enorm
  have hE₂ i j : Measurable (E₂ i j) :=
    ((hT (A (V j)) (A (C j)) (P j) i).sub (hT (A (K j)) (A (C j)) (P j) i)).enorm
  have hE₃ i j : Measurable (E₃ i j) := (hT U (A (B j)\A (C j)) H i).enorm
  have hE₄ i j : Measurable (E₄ i j) := (hT (A (V j)) (A (V j)\A (C j)) (P j) i).enorm
  have hE i j : Measurable (E i j) := (((hE₁ i j).add (hE₂ i j)).add (hE₃ i j)).add (hE₄ i j)
  have hArc : ∀ᵐ X ∂μ, ∀ j,
      (crossoverRingArcPencilPolynomial (V j) (crossoverArcAddGaussianShift (V j) (ε*t j,X)) 0 ε).Separable :=
    Filter.eventually_all.mpr fun j ↦ ae_crossoverRingArcPencilPolynomial_shifted_separable hW (V j) (t j) hε
  refine (lintegral_mono_ae (g:=fun X ↦ ∑ i,∑ j,E i j X) ?_).trans_eq ?_
  · filter_upwards [hArc,ae_crossoverRingArcPencilPolynomial_separable hW Finset.univ
      (fun b ↦ -crossoverArcShiftProfile B t b) hε] with X hArcX hFullX
    have h := crossoverCountVectorCost_fullRingShifted_le_middleRestrictionTerms B V C K hCK hKB hKV
      hDis hCov X t ε D hFullX hArcX
    have hU : (Finset.univ : Finset (Fin L)).product (Finset.univ : Finset (Fin W))=U := by
      simp [U]
    simp only [hU] at h
    refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [E,E₁,E₂,E₃,E₄,← ofReal_norm,ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
      ENNReal.ofReal_add (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _),
      ENNReal.ofReal_add (add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)) (norm_nonneg _)]
    rfl
  · rw [lintegral_finsetSum _ (fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ hE i j)]
    simp_rw [lintegral_finsetSum _ (fun j (_ : j∈(Finset.univ : Finset J)) ↦ hE _ j)]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    unfold E
    have h₁₂ : Measurable (fun X ↦ E₁ i j X+E₂ i j X) := (hE₁ i j).add (hE₂ i j)
    have h₁₂₃ : Measurable (fun X ↦ E₁ i j X+E₂ i j X+E₃ i j X) := h₁₂.add (hE₃ i j)
    rw [lintegral_add_left (μ:=μ) h₁₂₃ (E₄ i j),
      lintegral_add_left (μ:=μ) h₁₂ (E₃ i j),
      lintegral_add_left (μ:=μ) (hE₁ i j) (E₂ i j)]

end NHBandPoisson
