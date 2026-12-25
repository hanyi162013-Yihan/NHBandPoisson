module

public import NHBandPoisson.SiteToBlockParticipationRatio
public import NHBandPoisson.SphericalParticipationExactVariance

/-! With the block mass profile fixed, the site-to-block IPR ratio is a
weighted sum of independent spherical IPR observations. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace NHBandPoisson

variable {W L : ℕ}

def squareNormalizedBlockMasses (a : Fin L → ℝ) (b : Fin L) : ℝ :=
  (a b) ^ 2 / ∑ j, (a j) ^ 2

def siteToBlockIPRFromShares (a : Fin L → ℝ) (u : Fin L → Fin W → ℝ) : ℝ :=
  ∑ b, squareNormalizedBlockMasses a b * normalizedBlockShareIPR (u b)

theorem measurable_siteToBlockIPRFromShares :
    Measurable (fun x : (Fin L → ℝ) × (Fin L → Fin W → ℝ) ↦ siteToBlockIPRFromShares x.1 x.2) := by
  apply Finset.measurable_fun_sum
  intro b _
  have h (j : Fin L) : Measurable (fun x : (Fin L → ℝ) × (Fin L → Fin W → ℝ) ↦ (x.1 j) ^ 2) :=
    ((measurable_pi_apply j).comp measurable_fst).pow_const 2
  exact ((h b).div (Finset.measurable_fun_sum _ fun j _ ↦ h j)).mul
    ((measurable_normalizedBlockShareIPR W).comp ((measurable_pi_apply b).comp measurable_snd))

theorem siteToBlockIPRFromShares_eq (a : Fin L → ℝ) (u : Fin L → Fin W → ℝ) :
    siteToBlockIPRFromShares a u = (W : ℝ) * siteIPRFromBlockShares a u / (∑ b, (a b) ^ 2) := by
  unfold siteToBlockIPRFromShares squareNormalizedBlockMasses siteIPRFromBlockShares normalizedBlockShareIPR
  rw [Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem sum_squareNormalizedBlockMasses_eq_one (a : Fin L → ℝ) (ha : (∑ b, (a b) ^ 2) ≠ 0) :
    (∑ b, squareNormalizedBlockMasses a b) = 1 := by
  unfold squareNormalizedBlockMasses
  rw [← Finset.sum_div, div_self ha]

theorem memLp_siteToBlockIPRFromShares_two (n : ℕ) (a : Fin L → ℝ) :
    MemLp (siteToBlockIPRFromShares a) 2 (blockCoordinateShareLaw (n + 1) L) :=
  memLp_finsetSum _ fun b _ ↦ ((memLp_normalizedBlockShareIPR_two n).comp_measurePreserving
    (measurePreserving_eval (fun _ : Fin L ↦ sphericalCoordinateShareLaw (n + 1)) b)).const_mul _

theorem integral_siteToBlockIPRFromShares (n : ℕ) (a : Fin L → ℝ) (ha : (∑ b, (a b) ^ 2) ≠ 0) :
    (∫ u, siteToBlockIPRFromShares a u ∂blockCoordinateShareLaw (n + 1) L) =
      2 * ((n : ℝ) + 1) / ((n : ℝ) + 2) := by
  let ν := sphericalCoordinateShareLaw (n + 1)
  let μ := blockCoordinateShareLaw (n + 1) L
  let G := normalizedBlockShareIPR (W := n + 1)
  have hG : Measurable G := measurable_normalizedBlockShareIPR (n + 1)
  have hP (b : Fin L) : MeasurePreserving (fun u : Fin L → Fin (n + 1) → ℝ ↦ u b) μ ν :=
    measurePreserving_eval (fun _ : Fin L ↦ ν) b
  have hTerm (b : Fin L) : (∫ u : Fin L → Fin (n + 1) → ℝ, G (u b) ∂μ) =
      2 * ((n : ℝ) + 1) / ((n : ℝ) + 2) := by
    have h := integral_map (hP b).aemeasurable hG.aestronglyMeasurable
    rw [(hP b).map_eq] at h
    exact h.symm.trans (integral_normalizedBlockShareIPR n)
  change (∫ u, ∑ b, squareNormalizedBlockMasses a b * G (u b) ∂μ) = _
  have hI (b : Fin L) : Integrable (fun u : Fin L → Fin (n + 1) → ℝ ↦
      squareNormalizedBlockMasses a b * G (u b)) μ :=
    (((memLp_normalizedBlockShareIPR_two n).comp_measurePreserving (hP b)).integrable
      (by norm_num)).const_mul _
  rw [integral_finsetSum _ (fun b _ ↦ hI b)]
  simp_rw [integral_const_mul, hTerm]
  rw [← Finset.sum_mul, sum_squareNormalizedBlockMasses_eq_one a ha, one_mul]

theorem variance_siteToBlockIPRFromShares (n : ℕ) (a : Fin L → ℝ) :
    variance (siteToBlockIPRFromShares a) (blockCoordinateShareLaw (n + 1) L) =
      (∑ b, (squareNormalizedBlockMasses a b) ^ 2) *
        (4 * ((n : ℝ) + 1) ^ 2 * (n : ℝ) /
          (((n : ℝ) + 2) ^ 2 * ((n : ℝ) + 3) * ((n : ℝ) + 4))) := by
  let X (b : Fin L) (u : Fin (n + 1) → ℝ) :=
    squareNormalizedBlockMasses a b * normalizedBlockShareIPR u
  have hX (b : Fin L) : MemLp (X b) 2 (sphericalCoordinateShareLaw (n + 1)) :=
    (memLp_normalizedBlockShareIPR_two n).const_mul _
  have hEq : siteToBlockIPRFromShares (W := n + 1) a =
      ∑ b : Fin L, fun u : Fin L → Fin (n + 1) → ℝ ↦ X b (u b) := by
    funext u
    rw [Finset.sum_apply]
    rfl
  rw [hEq, blockCoordinateShareLaw, variance_sum_pi hX]
  have hTerm (b : Fin L) : variance (X b) (sphericalCoordinateShareLaw (n + 1)) =
      (squareNormalizedBlockMasses a b) ^ 2 *
        (4 * ((n : ℝ) + 1) ^ 2 * (n : ℝ) /
          (((n : ℝ) + 2) ^ 2 * ((n : ℝ) + 3) * ((n : ℝ) + 4))) := by
    rw [show X b = fun u ↦ squareNormalizedBlockMasses a b * normalizedBlockShareIPR u from rfl,
      variance_const_mul, variance_normalizedBlockShareIPR]
  simp_rw [hTerm, Finset.sum_mul]

theorem sum_sq_squareNormalizedBlockMasses_le_one (a : Fin L → ℝ) (ha : (∑ b, (a b) ^ 2) ≠ 0) :
    (∑ b, (squareNormalizedBlockMasses a b) ^ 2) ≤ 1 := by
  have hSum := sum_squareNormalizedBlockMasses_eq_one a ha
  have hNN (b : Fin L) : 0 ≤ squareNormalizedBlockMasses a b :=
    div_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hLe (b : Fin L) : squareNormalizedBlockMasses a b ≤ 1 :=
    (Finset.single_le_sum (fun j _ ↦ hNN j) (Finset.mem_univ b)).trans_eq hSum
  rw [← hSum]
  exact Finset.sum_le_sum fun b _ ↦ by
    rw [pow_two]
    exact mul_le_of_le_one_left (hNN b) (hLe b)

theorem variance_siteToBlockIPRFromShares_le (n : ℕ) (a : Fin L → ℝ) (ha : (∑ b, (a b) ^ 2) ≠ 0) :
    variance (siteToBlockIPRFromShares a) (blockCoordinateShareLaw (n + 1) L) ≤
      4 / ((n : ℝ) + 1) := by
  rw [variance_siteToBlockIPRFromShares]
  refine (mul_le_of_le_one_left (by positivity) (sum_sq_squareNormalizedBlockMasses_le_one a ha)).trans ?_
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  let x := (n : ℝ)
  change 4 * (x + 1) ^ 2 * x * (x + 1) ≤ 4 * ((x + 2) ^ 2 * (x + 3) * (x + 4))
  have hx : 0 ≤ x := Nat.cast_nonneg _
  calc
    _ = 4 * ((x + 1) ^ 2 * (x + 1) * x) := by ring
    _ ≤ _ := by gcongr <;> linarith

theorem measureReal_siteToBlockIPRFromShares_abs_sub_mean_ge_le (n : ℕ)
    (a : Fin L → ℝ) (ha : (∑ b, (a b) ^ 2) ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    (blockCoordinateShareLaw (n + 1) L).real
      {u | ε ≤ |siteToBlockIPRFromShares a u - 2 * ((n : ℝ) + 1) / ((n : ℝ) + 2)|} ≤
        4 / (((n : ℝ) + 1) * ε ^ 2) := by
  have h := meas_ge_le_variance_div_sq (memLp_siteToBlockIPRFromShares_two n a) hε
  rw [integral_siteToBlockIPRFromShares n a ha] at h
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans ?_
  rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)), ← div_div]
  exact div_le_div_of_nonneg_right (variance_siteToBlockIPRFromShares_le n a ha) (sq_nonneg _)

def markedSiteToBlockIPR (P : BandMatrix W L) : ℝ :=
  (W : ℝ) * markedSiteIPR P / ∑ b, (markedBlockMass P b) ^ 2

theorem measurable_markedSiteToBlockIPR : Measurable (markedSiteToBlockIPR (W := W) (L := L)) :=
  (continuous_markedSiteIPR.measurable.const_mul _).div
    (Finset.measurable_fun_sum _ fun b _ ↦ (continuous_markedBlockMass b).measurable.pow_const _)

theorem markedSiteToBlockIPR_lineProjector {v : BandVector W L} (hL : 0 < L) :
    markedSiteToBlockIPR (lineProjector v) = normalizedSiteIPR v / normalizedBlockIPR v := by
  have hL' : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  simp only [markedSiteToBlockIPR, normalizedSiteIPR, normalizedBlockIPR, markedBlockMass_lineProjector, Nat.cast_mul]
  rw [mul_comm (W : ℝ) (L : ℝ), mul_assoc, mul_div_mul_left _ _ hL']

theorem markedSiteToBlockIPR_eq_readShares (P : BandMatrix W L) (hP : ∀ b, markedBlockMass P b ≠ 0) :
    markedSiteToBlockIPR P = siteToBlockIPRFromShares (markedBlockMass P) (eigenlineCoordinateShares P) := by
  rw [siteToBlockIPRFromShares_eq, markedSiteToBlockIPR, markedSiteIPR_eq_siteIPRFromBlockShares P hP]

set_option maxHeartbeats 1250000 in
theorem map_spectralAndBlockMasses_withSiteToBlockIPR_of_shareLaw (μ : Measure (EigenpairMark W L))
    (hShare : μ.map (fun p ↦ (spectralAndBlockMasses p, eigenlineCoordinateShares p.2)) =
      (μ.map spectralAndBlockMasses).prod (blockCoordinateShareLaw W L))
    (hMass : ∀ᵐ p ∂μ, ∀ b, markedBlockMass p.2 b ≠ 0) :
    μ.map (fun p ↦ (spectralAndBlockMasses p, markedSiteToBlockIPR p.2)) =
      ((μ.map spectralAndBlockMasses).prod (blockCoordinateShareLaw W L)).map
        (fun x ↦ (x.1, siteToBlockIPRFromShares x.1.2 x.2)) := by
  let F (p : EigenpairMark W L) := (spectralAndBlockMasses p, eigenlineCoordinateShares p.2)
  let G (x : (ℂ × (Fin L → ℝ)) × (Fin L → Fin W → ℝ)) := (x.1, siteToBlockIPRFromShares x.1.2 x.2)
  have hF : Measurable F :=
    measurable_spectralAndBlockMasses.prodMk (measurable_eigenlineCoordinateShares.comp measurable_snd)
  have hG : Measurable G := measurable_fst.prodMk
    (measurable_siteToBlockIPRFromShares.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  change _ = ((μ.map spectralAndBlockMasses).prod (blockCoordinateShareLaw W L)).map G
  have hMap : μ.map F = (μ.map spectralAndBlockMasses).prod (blockCoordinateShareLaw W L) := hShare
  rw [← hMap, Measure.map_map hG hF]
  apply Measure.map_congr
  filter_upwards [hMass] with p hp
  apply Prod.ext
  · rfl
  · exact markedSiteToBlockIPR_eq_readShares p.2 hp

theorem map_rightEigenpairIntensity_siteToBlockIPR (hW : 0 < W) (hL : 4 ≤ L) :
    (rightEigenpairIntensity W L).map (fun p ↦ (spectralAndBlockMasses p, markedSiteToBlockIPR p.2)) =
      (((rightEigenpairIntensity W L).map spectralAndBlockMasses).prod (blockCoordinateShareLaw W L)).map
        (fun x ↦ (x.1, siteToBlockIPRFromShares x.1.2 x.2)) :=
  map_spectralAndBlockMasses_withSiteToBlockIPR_of_shareLaw _
    (map_rightEigenpairIntensity_blockCoordinateShares hW hL)
    ((ae_rightEigenpairIntensity_positiveBlockProjector hW hL).mono fun _ h b ↦ (h.2 b).ne')

theorem map_openRightEigenpairCountingMeasure_siteToBlockIPR (hW : 0 < W) :
    (openRightEigenpairCountingMeasure W L).map (fun p ↦ (spectralAndBlockMasses p, markedSiteToBlockIPR p.2)) =
      (((openRightEigenpairCountingMeasure W L).map spectralAndBlockMasses).prod (blockCoordinateShareLaw W L)).map
        (fun x ↦ (x.1, siteToBlockIPRFromShares x.1.2 x.2)) :=
  map_spectralAndBlockMasses_withSiteToBlockIPR_of_shareLaw _
    (map_openRightEigenpairCountingMeasure_blockCoordinateShares hW)
    ((ae_openRightEigenpairCountingMeasure_positiveBlockProjector hW).mono fun _ h b ↦ (h.2 b).ne')

end NHBandPoisson
