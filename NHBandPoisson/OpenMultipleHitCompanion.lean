module

public import NHBandPoisson.OpenRowMarkRemoval
public import NHBandPoisson.EigenvalueCompanionMark

/-! In a simple spectrum, each eigenvalue counted by the multiple-hit
event has a distinct companion in the same disk. -/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Polynomial

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem one_le_eigenvalueCompanionMark_of_multipleHit
    {A : BandMatrix W ℓ} (hSep : A.charpoly.Separable) (j : Fin (Fintype.card (Site W ℓ)))
    {z : ℂ} {r : ℝ} (hj : orderedEigenvalues A j∈ball z r)
    (hN : 2≤eigenvalueCountIn A (ball z r)) :
    1≤eigenvalueCompanionMark r (orderedEigenvalues A j,A) := by
  classical
  let U := ball z r
  have hEx : ∃ k, orderedEigenvalues A k∈U ∧ k≠j := by
    by_contra! h
    have hs : (Finset.univ.filter (fun k ↦ orderedEigenvalues A k∈U)) ⊆ {j} := by
      intro k hk
      exact Finset.mem_singleton.mpr (h k (Finset.mem_filter.mp hk).2)
    have hCard : eigenvalueCountIn A U≤1 := by
      change (Finset.univ.filter (fun k ↦ orderedEigenvalues A k∈U)).card≤1
      simpa only [Finset.card_singleton] using Finset.card_le_card hs
    exact (by decide : ¬ (2:ℕ)≤1) (hN.trans hCard)
  obtain ⟨k,hk,hkj⟩ := hEx
  let v := orderedEigenvalues A j
  let w := orderedEigenvalues A k
  have hDiff : w-v≠0 := sub_ne_zero.mpr ((orderedEigenvalues_injective_of_separable hSep).ne hkj)
  have hNorm : w-v∈ball (0:ℂ) (2*r) := by
    have hw : dist w z<r := hk
    have hv : dist z v<r := by rw [dist_comm]; exact hj
    rw [mem_ball,dist_zero_right,← dist_eq_norm]
    linarith only [dist_triangle w z v, hw, hv]
  have hRoot : (shiftedDetPolynomial A).eval (v+(w-v))=0 := by
    rw [show v+(w-v)=w by abel,eval_shiftedDetPolynomial_eq_zero_iff_isRoot]
    exact orderedEigenvalues_isRoot A k
  let S : Set ℂ := {u | u∈ball (0:ℂ) (2*r) ∧ u≠0 ∧ (shiftedDetPolynomial A).eval (v+u)=0}
  have hS : S.Nonempty := ⟨w-v,hNorm,hDiff,hRoot⟩
  change (1:ℝ≥0∞) ≤ (S.encard:ℝ≥0∞)
  simpa only [ENat.toENNReal_one] using ENat.toENNReal_mono (one_le_encard_iff_nonempty.mpr hS)

theorem boxRowMarkedDensity_first_indicator (P : BoxEntrySupport W ℓ) [DecidablePred P]
    (i : Site W ℓ) (S : Set ℂ) (H : ℂ × BandMatrix W ℓ → ℝ≥0∞) :
    boxRowMarkedDensity P i ((Prod.fst ⁻¹' S).indicator H) =
      S.indicator (boxRowMarkedDensity P i H) := by
  ext z
  by_cases hz : z∈S
  · rw [indicator_of_mem hz]
    unfold boxRowMarkedDensity gaussianRowMarkedIntensity
    have h (A : BandMatrix W ℓ) : (Prod.fst ⁻¹' S).indicator H (z,A)=H (z,A) :=
      indicator_of_mem (show (z,A)∈Prod.fst ⁻¹' S from hz) _
    simp_rw [h]
  · rw [indicator_of_notMem hz]
    unfold boxRowMarkedDensity gaussianRowMarkedIntensity
    have h (A : BandMatrix W ℓ) : (Prod.fst ⁻¹' S).indicator H (z,A)=0 :=
      indicator_of_notMem (show (z,A)∉Prod.fst ⁻¹' S from hz) _
    simp_rw [h,lintegral_zero,mul_zero]
    exact lintegral_zero

set_option maxHeartbeats 1700000 in
theorem lintegral_openSpectralAggregateRowMark_multipleHit_le (hW : 0<W) (z : ℂ) (r : ℝ) :
    (∫⁻ p in openSpectralDiskMultipleHitEvent (W := W) (ℓ := ℓ) z r,
      openSpectralAggregateRowMark p ∂openSpectralCountingLaw W ℓ) ≤
    ∑ i : Site W ℓ, (∫⁻ x in ball z r,
      boxRowMarkedDensity (fun p ↦ OpenAdjacent p.1.1 p.2.1) i (eigenvalueCompanionMark r) x) := by
  classical
  let μ := openMatrixLaw W ℓ
  let ν : Measure (Fin (Fintype.card (Site W ℓ))) := Measure.count
  let E := openSpectralDiskMultipleHitEvent (W := W) (ℓ := ℓ) z r
  let P : BoxEntrySupport W ℓ := fun p ↦ OpenAdjacent p.1.1 p.2.1
  let H := (Prod.fst ⁻¹' ball z r).indicator (eigenvalueCompanionMark (W := W) (ℓ := ℓ) r)
  let F := E.indicator (openSpectralAggregateRowMark (W := W) (ℓ := ℓ))
  let G (i : Site W ℓ) := boxRowMarkedSpectralSum P i H
  have hH : Measurable H :=
    (measurable_eigenvalueCompanionMark r).indicator (measurable_fst measurableSet_ball)
  have hF : Measurable F := measurable_openSpectralAggregateRowMark.indicator
    (measurableSet_openSpectralDiskMultipleHitEvent z r)
  have hG (i : Site W ℓ) : Measurable (G i) := measurable_boxRowMarkedSpectralSum P i hH
  have hPoint : ∀ᵐ A ∂μ, (∫⁻ j, F (A,j) ∂ν)≤∑ i, G i A := by
    filter_upwards [ae_openCharpoly_separable (ℓ := ℓ) hW] with A hSep
    change (∫⁻ j, F (A,j) ∂Measure.count) ≤ _
    rw [lintegral_count,tsum_fintype]
    simp only [G,boxRowMarkedSpectralSum]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : (A,j)∈E
    · have hz : orderedEigenvalues A j∈ball z r := hj.1
      have hN : 2≤eigenvalueCountIn A (ball z r) := hj.2
      have hC := one_le_eigenvalueCompanionMark_of_multipleHit hSep j hz hN
      change E.indicator openSpectralAggregateRowMark (A,j) ≤ _
      rw [indicator_of_mem hj]
      unfold openSpectralAggregateRowMark
      apply Finset.sum_le_sum
      intro i _
      simp only [H,indicator_of_mem (show (orderedEigenvalues A j,A)∈Prod.fst ⁻¹' ball z r from hz)]
      exact le_mul_of_one_le_right' hC
    · change E.indicator openSpectralAggregateRowMark (A,j) ≤ _
      rw [indicator_of_notMem hj]
      exact zero_le
  calc
    (∫⁻ p in E, openSpectralAggregateRowMark p ∂openSpectralCountingLaw W ℓ)
        = ∫⁻ A, ∫⁻ j, F (A,j) ∂ν ∂μ := by
      change (∫⁻ p in E, openSpectralAggregateRowMark p ∂μ.prod ν) = _
      have hE : MeasurableSet E := measurableSet_openSpectralDiskMultipleHitEvent z r
      exact (lintegral_indicator hE _).symm.trans (lintegral_prod F hF.aemeasurable)
    _ ≤ ∫⁻ A, ∑ i, G i A ∂μ := lintegral_mono_ae hPoint
    _ = ∑ i, ∫⁻ A, G i A ∂μ := lintegral_finsetSum _ (fun i _ ↦ hG i)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      unfold G
      rw [lintegral_openRowMarkedSpectralSum hW i hH]
      change (∫⁻ x, boxRowMarkedDensity P i ((Prod.fst ⁻¹' ball z r).indicator
        (eigenvalueCompanionMark r)) x) = _
      rw [boxRowMarkedDensity_first_indicator,lintegral_indicator measurableSet_ball]

end NHBandPoisson
