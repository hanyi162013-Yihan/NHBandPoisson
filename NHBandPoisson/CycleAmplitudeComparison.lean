module

public import NHBandPoisson.RingIncidence
public import NHBandPoisson.SpectralLowerMoment
public import NHBandPoisson.EdgeSignIsolation

/-! Combine the spectral and edge bounds before substituting the actual row covariances. -/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder

namespace NHBandPoisson

/-- The sum of spectral weights times the deleted-bond mixed minors. -/
noncomputable def cycleAmplitudeReference {n : ℕ}
    (β : Fin (n + 1) → ℝ)
    (A : Fin (n + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : ℝ :=
  ∑ r, β r * ∑ e, (determinantMoment (deleteEdgeMoments (A ∘ r.succAbove) e)).re

/-- The generic cycle upper bound from Appendix C.1. -/
theorem determinantMoment_le_cycleAmplitudeReference {n : ℕ}
    (M A : Fin (n + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hM : ∀ i, (M i).PosSemidef) (hA : ∀ i, (A i).PosSemidef)
    (c : Fin (n + 1)) (β : Fin (n + 1) → ℝ) (hβ : ∀ i, 0 ≤ β i)
    (hβM : ∀ i, (M i c c).re = β i)
    (hminor : ∀ r, minorRowMoments M r c =
      transformEdgeMoments (A ∘ r.succAbove) (cycleIncidenceMatrix ℂ n)) :
    (determinantMoment M).re ≤ (n + 1 : ℝ) ^ 2 * cycleAmplitudeReference β A := by
  have hq (r : Fin (n + 1)) :
      (determinantMoment (minorRowMoments M r c)).re ≤
        (n + 1 : ℝ) * ∑ e, (determinantMoment (deleteEdgeMoments (A ∘ r.succAbove) e)).re := by
    rw [hminor]
    simpa only [norm_det_cycleIncidenceMatrix_minor, one_pow, one_mul] using
      determinantMoment_transformEdges_le_sum (A ∘ r.succAbove)
        (fun i ↦ hA (r.succAbove i)) (cycleIncidenceMatrix ℂ n)
  calc
    _ ≤ (n + 1 : ℝ) * ∑ r, β r * (determinantMoment (minorRowMoments M r c)).re := by
      simpa only [hβM] using determinantMoment_le_spectral_column_sum M hM c
    _ ≤ (n + 1 : ℝ) * ∑ r, β r * ((n + 1 : ℝ) *
          ∑ e, (determinantMoment (deleteEdgeMoments (A ∘ r.succAbove) e)).re) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hq r) (hβ r)
    _ = _ := by
      unfold cycleAmplitudeReference
      rw [pow_two, mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ mul_left_comm _ _ _

/-- The comparison after the edge symmetrization follows from rowwise
positive semidefinite domination and the product of its constants. -/
theorem determinantMoment_deletedEdge_le_scaled_cycle {n : ℕ}
    (A : Fin n → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hA : ∀ i, (A i).PosSemidef)
    (e : Fin (n + 1)) (d : Fin n → ℝ)
    (hdom : ∀ i, (d i • A i - symmetrizeEdgeMoment e (A i)).PosSemidef) :
    (determinantMoment (deleteEdgeMoments A e)).re ≤
      (∏ i, d i) * (determinantMoment (transformEdgeMoments A (cycleIncidenceMatrix ℂ n))).re := by
  let B := cycleIncidenceMatrix ℂ n
  let N (i : Fin n) := symmetrizeEdgeMoment e (A i)
  have hs (i : Fin n) : (transformEdgeMoments N B i).PosSemidef :=
    (symmetrizeEdgeMoment_posSemidef e (A i) (hA i)).mul_mul_conjTranspose_same Bᵀ
  have hd (i : Fin n) :
      (d i • transformEdgeMoments A B i - transformEdgeMoments N B i).PosSemidef := by
    have H := (hdom i).mul_mul_conjTranspose_same Bᵀ
    simpa only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      transformEdgeMoments, N] using H
  have hm := determinantMoment_mono (A := transformEdgeMoments N B)
    (B := fun i ↦ d i • transformEdgeMoments A B i) hs hd
  calc
    _ ≤ (determinantMoment (transformEdgeMoments N B)).re := by
      simpa only [B, N, norm_det_cycleIncidenceMatrix_minor, one_pow, one_mul] using
        determinantMoment_deletedEdge_le_symmetrized A hA B e
    _ ≤ (determinantMoment (fun i ↦ d i • transformEdgeMoments A B i)).re := hm
    _ = _ := by
      simp only [← Complex.coe_smul, determinantMoment_scaleRows,
        ← Complex.ofReal_prod, Complex.re_ofReal_mul, B]

/-- The generic cycle lower bound after extracting the spectral variance and
controlling the symmetrized moments. -/
theorem cycleAmplitudeReference_le_determinantMoment {n : ℕ}
    (M A : Fin (n + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (c : Fin (n + 1)) (β : Fin (n + 1) → ℝ) (hβ : ∀ i, 0 ≤ β i)
    {K L : ℝ} (hK : 0 < K) (hL : 0 ≤ L)
    (hPSD : ∀ i, (M i - coordinateMoment c ((β i / K : ℝ) : ℂ)).PosSemidef)
    (hminor : ∀ r, minorRowMoments M r c =
      transformEdgeMoments (A ∘ r.succAbove) (cycleIncidenceMatrix ℂ n))
    (hisol : ∀ r e : Fin (n + 1), (determinantMoment (deleteEdgeMoments (A ∘ r.succAbove) e)).re ≤
      L * (determinantMoment (transformEdgeMoments (A ∘ r.succAbove) (cycleIncidenceMatrix ℂ n))).re) :
    cycleAmplitudeReference β A ≤ (n + 1 : ℝ) * L * K * (determinantMoment M).re := by
  have hcomp (r : Fin (n + 1)) :
      (∑ e, (determinantMoment (deleteEdgeMoments (A ∘ r.succAbove) e)).re) ≤
        (n + 1 : ℝ) * L * (determinantMoment (minorRowMoments M r c)).re := by
    calc
      _ ≤ ∑ _e : Fin (n + 1), L * (determinantMoment (minorRowMoments M r c)).re := by
        apply Finset.sum_le_sum
        intro e _
        rw [hminor]
        exact hisol r e
      _ = _ := by simp [mul_assoc]
  calc
    _ ≤ ∑ r, β r * ((n + 1 : ℝ) * L * (determinantMoment (minorRowMoments M r c)).re) := by
      apply Finset.sum_le_sum
      intro r _
      exact mul_le_mul_of_nonneg_left (hcomp r) (hβ r)
    _ = (n + 1 : ℝ) * L * K * ∑ r, β r / K * (determinantMoment (minorRowMoments M r c)).re := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      field_simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (determinantMoment_spectral_sum_le M c _ hPSD)
      positivity

end NHBandPoisson
