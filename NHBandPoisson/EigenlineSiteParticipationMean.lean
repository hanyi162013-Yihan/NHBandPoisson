module

public import NHBandPoisson.SphericalCoordinateShareMoments
public import NHBandPoisson.LocalizedSiteParticipation

/-! The conditional mean site inverse participation ratio is the
block mass square sum times the mean squared-share sum of one block. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

variable {W L : ℕ}

def siteIPRFromBlockShares (a : Fin L → ℝ) (u : Fin L → Fin W → ℝ) : ℝ :=
  ∑ b : Fin L, a b ^ 2 * ∑ i : Fin W, (u b i) ^ 2

theorem measurable_siteIPRFromBlockShares :
    Measurable (fun p : (Fin L → ℝ) × (Fin L → Fin W → ℝ) ↦ siteIPRFromBlockShares p.1 p.2) := by
  unfold siteIPRFromBlockShares
  apply Finset.measurable_sum
  intro b _
  exact (((measurable_pi_apply b).comp measurable_fst).pow_const 2).mul
    (Finset.measurable_sum _ fun i _ ↦
      ((measurable_pi_apply i).comp ((measurable_pi_apply b).comp measurable_snd)).pow_const 2)

theorem markedSiteIPR_eq_siteIPRFromBlockShares (P : BandMatrix W L)
    (hP : ∀ b, markedBlockMass P b ≠ 0) :
    markedSiteIPR P = siteIPRFromBlockShares (fun b ↦ markedBlockMass P b) (eigenlineCoordinateShares P) := by
  rw [markedSiteIPR, Fintype.sum_prod_type, siteIPRFromBlockShares]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [eigenlineCoordinateShares, div_pow]
  field_simp [hP b]

theorem lintegral_sphericalCoordinateShareLaw_sum_sq (n : ℕ) :
    (∫⁻ u, ENNReal.ofReal (∑ i : Fin (n + 1), (u i) ^ 2) ∂sphericalCoordinateShareLaw (n + 1)) =
      ENNReal.ofReal ((2 : ℝ) / (n + 2)) := by
  simp_rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  have hF (i : Fin (n + 1)) : Measurable (fun u : Fin (n + 1) → ℝ ↦ ENNReal.ofReal ((u i) ^ 2)) :=
    ENNReal.measurable_ofReal.comp ((measurable_pi_apply i).pow_const 2)
  rw [lintegral_finsetSum Finset.univ (fun i _ ↦ hF i)]
  simp_rw [lintegral_sphericalCoordinateShareLaw_sq]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_add, Nat.cast_one]
  congr 1
  field_simp

theorem lintegral_blockCoordinateShareLaw_siteIPRFromBlockShares (n : ℕ) (a : Fin L → ℝ) :
    (∫⁻ u, ENNReal.ofReal (siteIPRFromBlockShares a u) ∂blockCoordinateShareLaw (n + 1) L) =
      ENNReal.ofReal ((2 : ℝ) / (n + 2)) * ENNReal.ofReal (∑ b : Fin L, (a b) ^ 2) := by
  let G (v : Fin (n + 1) → ℝ) := ENNReal.ofReal (∑ i : Fin (n + 1), (v i) ^ 2)
  have hG : Measurable G := ENNReal.measurable_ofReal.comp (Finset.measurable_sum _ fun i _ ↦
      (measurable_pi_apply i).pow_const 2)
  have hS (u : Fin L → Fin (n + 1) → ℝ) :
      ENNReal.ofReal (siteIPRFromBlockShares a u) = ∑ b : Fin L, ENNReal.ofReal (a b ^ 2) * G (u b) := by
    rw [siteIPRFromBlockShares, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ mul_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
    exact Finset.sum_congr rfl (fun b _ ↦ ENNReal.ofReal_mul (sq_nonneg (a b)))
  simp_rw [hS]
  have hF (b : Fin L) : Measurable (fun u : Fin L → Fin (n + 1) → ℝ ↦ ENNReal.ofReal (a b ^ 2) * G (u b)) :=
    measurable_const.mul (hG.comp (measurable_pi_apply b))
  rw [lintegral_finsetSum Finset.univ (fun b _ ↦ hF b)]
  have hTerm (b : Fin L) :
      (∫⁻ u, ENNReal.ofReal (a b ^ 2) * G (u b) ∂blockCoordinateShareLaw (n + 1) L) =
        ENNReal.ofReal (a b ^ 2) * ENNReal.ofReal ((2 : ℝ) / (n + 2)) := by
    have hGb : Measurable (fun u : Fin L → Fin (n + 1) → ℝ ↦ G (u b)) :=
      hG.comp (measurable_pi_apply b)
    rw [lintegral_const_mul _ hGb]
    congr 1
    exact ((measurePreserving_eval (fun _ : Fin L ↦ sphericalCoordinateShareLaw (n + 1)) b).lintegral_comp hG).trans
      (lintegral_sphericalCoordinateShareLaw_sum_sq n)
  simp_rw [hTerm]
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _), mul_comm]

theorem lintegral_eigenpairMeasure_siteIPR_mul_profile_of_map (n : ℕ) (μ : Measure (EigenpairMark (n + 1) L))
    (hMap : μ.map (fun p ↦ (spectralAndBlockMasses p, eigenlineCoordinateShares p.2)) =
      (μ.map spectralAndBlockMasses).prod (blockCoordinateShareLaw (n + 1) L))
    (hMass : ∀ᵐ p ∂μ, ∀ b, markedBlockMass p.2 b ≠ 0)
    (f : ℂ × (Fin L → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ p, f (spectralAndBlockMasses p) * ENNReal.ofReal (markedSiteIPR p.2) ∂μ) =
      ENNReal.ofReal ((2 : ℝ) / (n + 2)) *
        (∫⁻ p, f (spectralAndBlockMasses p) * ENNReal.ofReal (∑ b : Fin L, (markedBlockMass p.2 b) ^ 2) ∂μ) := by
  let P := spectralAndBlockMasses (W := n + 1) (L := L)
  let J (p : EigenpairMark (n + 1) L) := (P p, eigenlineCoordinateShares p.2)
  let κ := blockCoordinateShareLaw (n + 1) L
  let H (x : (ℂ × (Fin L → ℝ)) × (Fin L → Fin (n + 1) → ℝ)) :=
    f x.1 * ENNReal.ofReal (siteIPRFromBlockShares x.1.2 x.2)
  let B (x : ℂ × (Fin L → ℝ)) := f x * ENNReal.ofReal (∑ b : Fin L, (x.2 b) ^ 2)
  have hP : Measurable P := measurable_spectralAndBlockMasses
  have hJ : Measurable J := hP.prodMk (measurable_eigenlineCoordinateShares.comp measurable_snd)
  have hB : Measurable B := hf.mul (ENNReal.measurable_ofReal.comp
    (Finset.measurable_sum _ fun b _ ↦ ((measurable_pi_apply b).comp measurable_snd).pow_const 2))
  have hQ : Measurable H := (hf.comp measurable_fst).mul (ENNReal.measurable_ofReal.comp
    (measurable_siteIPRFromBlockShares.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  have hU (x : ℂ × (Fin L → ℝ)) : Measurable (fun u : Fin L → Fin (n + 1) → ℝ ↦
      ENNReal.ofReal (siteIPRFromBlockShares x.2 u)) :=
    ENNReal.measurable_ofReal.comp (measurable_siteIPRFromBlockShares.comp (measurable_const.prodMk measurable_id))
  have hPoint : ∀ᵐ p ∂μ, f (P p) * ENNReal.ofReal (markedSiteIPR p.2) = H (J p) := by
    filter_upwards [hMass] with p hp
    change f (P p) * ENNReal.ofReal (markedSiteIPR p.2) =
      f (P p) * ENNReal.ofReal (siteIPRFromBlockShares (fun b ↦ markedBlockMass p.2 b) (eigenlineCoordinateShares p.2))
    rw [markedSiteIPR_eq_siteIPRFromBlockShares p.2 hp]
  have hJMap : μ.map J = (μ.map P).prod κ := hMap
  change (∫⁻ p, f (P p) * ENNReal.ofReal (markedSiteIPR p.2) ∂μ) =
    ENNReal.ofReal ((2 : ℝ) / (n + 2)) * ∫⁻ p, B (P p) ∂μ
  rw [lintegral_congr_ae hPoint, ← lintegral_map hQ hJ, hJMap, lintegral_prod H hQ.aemeasurable, ← lintegral_map hB hP]
  have hCalc (x : ℂ × (Fin L → ℝ)) :
      (∫⁻ u, H (x, u) ∂κ) = ENNReal.ofReal ((2 : ℝ) / (n + 2)) * B x := by
    change (∫⁻ u, f x * ENNReal.ofReal (siteIPRFromBlockShares x.2 u) ∂κ) = _
    rw [lintegral_const_mul _ (hU x), lintegral_blockCoordinateShareLaw_siteIPRFromBlockShares]
    unfold B
    ac_rfl
  simp_rw [hCalc, lintegral_const_mul _ hB]

theorem lintegral_rightEigenpairIntensity_siteIPR_mul_profile (n : ℕ) (hL : 4 ≤ L)
    (f : ℂ × (Fin L → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ p, f (spectralAndBlockMasses p) * ENNReal.ofReal (markedSiteIPR p.2) ∂rightEigenpairIntensity (n + 1) L) =
      ENNReal.ofReal ((2 : ℝ) / (n + 2)) *
        (∫⁻ p, f (spectralAndBlockMasses p) * ENNReal.ofReal (∑ b : Fin L, (markedBlockMass p.2 b) ^ 2)
          ∂rightEigenpairIntensity (n + 1) L) :=
  lintegral_eigenpairMeasure_siteIPR_mul_profile_of_map n _
    (map_rightEigenpairIntensity_blockCoordinateShares (Nat.succ_pos n) hL)
    ((ae_rightEigenpairIntensity_positiveBlockProjector (Nat.succ_pos n) hL).mono fun _ h b ↦ (h.2 b).ne') f hf

end NHBandPoisson
