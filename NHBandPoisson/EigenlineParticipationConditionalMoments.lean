module

public import NHBandPoisson.EigenlineParticipationConditionalVariance

/-! A conditional second-moment identity for eigenline participation,
tested against arbitrary measurable functions of the eigenvalue and profile. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace NHBandPoisson

variable {L : ℕ}

theorem lintegral_siteToBlockIPRFromShares_centered_sq (n : ℕ) (a : Fin L → ℝ)
    (ha : (∑ b, (a b) ^ 2) ≠ 0) :
    (∫⁻ u, ENNReal.ofReal ((siteToBlockIPRFromShares a u - 2 * ((n : ℝ) + 1) / ((n : ℝ) + 2)) ^ 2)
      ∂blockCoordinateShareLaw (n + 1) L) =
      ENNReal.ofReal (∑ b, (squareNormalizedBlockMasses a b) ^ 2) *
        ENNReal.ofReal (4 * ((n : ℝ) + 1) ^ 2 * (n : ℝ) /
          (((n : ℝ) + 2) ^ 2 * ((n : ℝ) + 3) * ((n : ℝ) + 4))) := by
  rw [← integral_siteToBlockIPRFromShares n a ha, ← evariance_eq_lintegral_ofReal,
    ← (memLp_siteToBlockIPRFromShares_two n a).ofReal_variance_eq,
    variance_siteToBlockIPRFromShares, ENNReal.ofReal_mul (by positivity)]

set_option maxHeartbeats 1550000 in
theorem lintegral_markedSiteToBlockIPR_centered_sq_of_shareLaw (n : ℕ) (hL : 0 < L)
    (μ : Measure (EigenpairMark (n + 1) L)) [IsFiniteMeasure μ]
    (hShare : μ.map (fun p ↦ (spectralAndBlockMasses p, eigenlineCoordinateShares p.2)) =
      (μ.map spectralAndBlockMasses).prod (blockCoordinateShareLaw (n + 1) L))
    (hMass : ∀ᵐ p ∂μ, ∀ b, markedBlockMass p.2 b ≠ 0)
    (f : ℂ × (Fin L → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ p, f (spectralAndBlockMasses p) * ENNReal.ofReal
      ((markedSiteToBlockIPR p.2 - 2 * ((n : ℝ) + 1) / ((n : ℝ) + 2)) ^ 2) ∂μ) =
      ENNReal.ofReal (4 * ((n : ℝ) + 1) ^ 2 * (n : ℝ) /
        (((n : ℝ) + 2) ^ 2 * ((n : ℝ) + 3) * ((n : ℝ) + 4))) *
        (∫⁻ p, f (spectralAndBlockMasses p) * ENNReal.ofReal
          (∑ b, (squareNormalizedBlockMasses (markedBlockMass p.2) b) ^ 2) ∂μ) := by
  let A := ℂ × (Fin L → ℝ)
  let U := Fin L → Fin (n + 1) → ℝ
  let κ := blockCoordinateShareLaw (n + 1) L
  let P := spectralAndBlockMasses (W := n + 1) (L := L)
  let η := μ.map P
  let m := 2 * ((n : ℝ) + 1) / ((n : ℝ) + 2)
  let V := ENNReal.ofReal (4 * ((n : ℝ) + 1) ^ 2 * (n : ℝ) /
    (((n : ℝ) + 2) ^ 2 * ((n : ℝ) + 3) * ((n : ℝ) + 4)))
  let J (p : EigenpairMark (n + 1) L) := (P p, markedSiteToBlockIPR p.2)
  let G (x : A × U) := (x.1, siteToBlockIPRFromShares x.1.2 x.2)
  let D (q : A × ℝ) := f q.1 * ENNReal.ofReal ((q.2 - m) ^ 2)
  let B (q : A) := f q * ENNReal.ofReal (∑ b, (squareNormalizedBlockMasses q.2 b) ^ 2)
  have hP : Measurable P := measurable_spectralAndBlockMasses
  have hJ : Measurable J := hP.prodMk (measurable_markedSiteToBlockIPR.comp measurable_snd)
  have hG : Measurable G := measurable_fst.prodMk
    (measurable_siteToBlockIPRFromShares.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hD : Measurable D := (hf.comp measurable_fst).mul
    (ENNReal.measurable_ofReal.comp ((measurable_snd.sub_const m).pow_const 2))
  have hSq (b : Fin L) : Measurable (fun q : A ↦ (q.2 b) ^ 2) :=
    ((measurable_pi_apply b).comp measurable_snd).pow_const 2
  have hSum : Measurable (fun q : A ↦ ∑ j, (q.2 j) ^ 2) :=
    Finset.measurable_fun_sum _ (fun j _ ↦ hSq j)
  have hB : Measurable B :=
    hf.mul (ENNReal.measurable_ofReal.comp (Finset.measurable_fun_sum _
      (fun b _ ↦ ((hSq b).div hSum).pow_const 2)))
  have hη : IsFiniteMeasure η := Measure.isFiniteMeasure_map μ P
  have hLaw : μ.map J = (η.prod κ).map G :=
    map_spectralAndBlockMasses_withSiteToBlockIPR_of_shareLaw μ hShare hMass
  have hProfile : ∀ᵐ q ∂η, (∑ b, (q.2 b) ^ 2) ≠ 0 := by
    apply (ae_map_iff hP.aemeasurable ((hSum (measurableSet_singleton 0)).compl)).mpr
    let b : Fin L := ⟨0, hL⟩
    filter_upwards [hMass] with p hp
    change (∑ j, (markedBlockMass p.2 j) ^ 2) ≠ 0
    exact ((sq_pos_of_ne_zero (hp b)).trans_le (Finset.single_le_sum
      (fun j _ ↦ sq_nonneg (markedBlockMass p.2 j)) (Finset.mem_univ b))).ne'
  have hInner : ∀ᵐ q ∂η, (∫⁻ u, D (G (q, u)) ∂κ) = V * B q := by
    filter_upwards [hProfile] with q hq
    have hm : Measurable (fun u : U ↦ ENNReal.ofReal ((siteToBlockIPRFromShares q.2 u - m) ^ 2)) :=
      ENNReal.measurable_ofReal.comp (((measurable_siteToBlockIPRFromShares.comp
        (measurable_const.prodMk measurable_id)).sub_const m).pow_const 2)
    change (∫⁻ u, f q * ENNReal.ofReal ((siteToBlockIPRFromShares q.2 u - m) ^ 2) ∂κ) = V * B q
    rw [lintegral_const_mul _ hm, lintegral_siteToBlockIPRFromShares_centered_sq n q.2 hq]
    dsimp [V, B]
    ac_rfl
  change (∫⁻ p, D (J p) ∂μ) = V * ∫⁻ p, B (P p) ∂μ
  rw [← lintegral_map hD hJ, hLaw, lintegral_map hD hG, ← lintegral_map hB hP]
  change (∫⁻ q, (D ∘ G) q ∂η.prod κ) = V * ∫⁻ q, B q ∂η
  rw [lintegral_prod (D ∘ G) (hD.comp hG).aemeasurable]
  change (∫⁻ q, ∫⁻ u, D (G (q, u)) ∂κ ∂η) = V * ∫⁻ q, B q ∂η
  rw [lintegral_congr_ae hInner, lintegral_const_mul _ hB]

theorem sum_sq_squareNormalizedBlockMasses_eq (a : Fin L → ℝ) :
    (∑ b, (squareNormalizedBlockMasses a b) ^ 2) = (∑ b, (a b) ^ 4) / (∑ b, (a b) ^ 2) ^ 2 := by
  simp only [squareNormalizedBlockMasses, div_pow, Finset.sum_div]
  simp_rw [← pow_mul]

theorem lintegral_rightEigenpairIntensity_siteToBlockIPR_centered_sq (n : ℕ) (hL : 4 ≤ L)
    (f : ℂ × (Fin L → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ p, f (spectralAndBlockMasses p) * ENNReal.ofReal
      ((markedSiteToBlockIPR p.2 - 2 * ((n : ℝ) + 1) / ((n : ℝ) + 2)) ^ 2)
      ∂rightEigenpairIntensity (n + 1) L) =
      ENNReal.ofReal (4 * ((n : ℝ) + 1) ^ 2 * (n : ℝ) /
        (((n : ℝ) + 2) ^ 2 * ((n : ℝ) + 3) * ((n : ℝ) + 4))) *
        (∫⁻ p, f (spectralAndBlockMasses p) * ENNReal.ofReal
          (∑ b, (squareNormalizedBlockMasses (markedBlockMass p.2) b) ^ 2)
          ∂rightEigenpairIntensity (n + 1) L) := by
  have := isProbabilityMeasure_rightEigenpairIntensity (Nat.succ_pos n) (by omega : 0 < L)
  exact lintegral_markedSiteToBlockIPR_centered_sq_of_shareLaw n (by omega) _
    (map_rightEigenpairIntensity_blockCoordinateShares (Nat.succ_pos n) hL)
    ((ae_rightEigenpairIntensity_positiveBlockProjector (Nat.succ_pos n) hL).mono fun _ h b ↦ (h.2 b).ne')
    f hf

theorem lintegral_openRightEigenpairCountingMeasure_siteToBlockIPR_centered_sq (n : ℕ) (hL : 0 < L)
    (f : ℂ × (Fin L → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ p, f (spectralAndBlockMasses p) * ENNReal.ofReal
      ((markedSiteToBlockIPR p.2 - 2 * ((n : ℝ) + 1) / ((n : ℝ) + 2)) ^ 2)
      ∂openRightEigenpairCountingMeasure (n + 1) L) =
      ENNReal.ofReal (4 * ((n : ℝ) + 1) ^ 2 * (n : ℝ) /
        (((n : ℝ) + 2) ^ 2 * ((n : ℝ) + 3) * ((n : ℝ) + 4))) *
        (∫⁻ p, f (spectralAndBlockMasses p) * ENNReal.ofReal
          (∑ b, (squareNormalizedBlockMasses (markedBlockMass p.2) b) ^ 2)
          ∂openRightEigenpairCountingMeasure (n + 1) L) := by
  have : IsFiniteMeasure (openRightEigenpairCountingMeasure (n + 1) L) := by
    unfold openRightEigenpairCountingMeasure
    infer_instance
  exact lintegral_markedSiteToBlockIPR_centered_sq_of_shareLaw n hL _
    (map_openRightEigenpairCountingMeasure_blockCoordinateShares (Nat.succ_pos n))
    ((ae_openRightEigenpairCountingMeasure_positiveBlockProjector (Nat.succ_pos n)).mono fun _ h b ↦ (h.2 b).ne')
    f hf

end NHBandPoisson
