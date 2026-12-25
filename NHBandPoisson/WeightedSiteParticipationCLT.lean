module

public import NHBandPoisson.EigenlineParticipationConditionalVariance
public import NHBandPoisson.WeightedSphericalParticipationLimit

/-! A profile-dependent scaling gives the same Gaussian participation
fluctuation for arbitrary deterministic sequences of nonzero profiles. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory
open scoped Topology

namespace NHBandPoisson

variable {L : ℕ}

def unitSquaredMassWeights (a : Fin L → ℝ) (b : Fin L) : ℝ :=
  (a b) ^ 2 / Real.sqrt (∑ j, (a j) ^ 4)

theorem sum_blockMass_fourth_pos (a : Fin L → ℝ) (ha : (∑ b, (a b) ^ 2) ≠ 0) :
    0 < ∑ b, (a b) ^ 4 := by
  obtain ⟨b, hb⟩ : ∃ b, a b ≠ 0 := by
    by_contra! h
    apply ha
    simp [h]
  have hb' : 0 < (a b) ^ 4 := by simpa only [← pow_mul] using pow_pos (sq_pos_of_ne_zero hb) 2
  exact hb'.trans_le (Finset.single_le_sum (f := fun j ↦ (a j) ^ 4)
    (fun _ _ ↦ by positivity) (Finset.mem_univ b))

theorem sum_unitSquaredMassWeights_sq (a : Fin L → ℝ) (ha : (∑ b, (a b) ^ 2) ≠ 0) :
    (∑ b, (unitSquaredMassWeights a b) ^ 2) = 1 := by
  let S := ∑ b, (a b) ^ 4
  have hS : 0 < S := sum_blockMass_fourth_pos a ha
  simp only [unitSquaredMassWeights, div_pow]
  rw [Real.sq_sqrt hS.le]
  simp_rw [← pow_mul]
  rw [← Finset.sum_div, div_self hS.ne']

def centeredSiteToBlockParticipation (n : ℕ) (a : Fin L → ℝ) (u : Fin L → Fin (n + 1) → ℝ) : ℝ :=
  (Real.sqrt ((n : ℝ) + 1) * ((∑ b, (a b) ^ 2) / Real.sqrt (∑ b, (a b) ^ 4))) *
    (siteToBlockIPRFromShares a u - 2 * ((n : ℝ) + 1) / ((n : ℝ) + 2))

theorem measurable_centeredSiteToBlockParticipation (n : ℕ) (a : Fin L → ℝ) :
    Measurable (centeredSiteToBlockParticipation n a) :=
  ((measurable_siteToBlockIPRFromShares.comp (measurable_const.prodMk measurable_id)).sub_const _).const_mul _

theorem centeredSiteToBlockParticipation_eq_weightedProductSum (n : ℕ) (a : Fin L → ℝ)
    (ha : (∑ b, (a b) ^ 2) ≠ 0) (u : Fin L → Fin (n + 1) → ℝ) :
    centeredSiteToBlockParticipation n a u =
      weightedProductSum (unitSquaredMassWeights a) (centeredSphericalParticipation n) u := by
  let S := ∑ b, (a b) ^ 2
  let R := Real.sqrt (∑ b, (a b) ^ 4)
  let m := 2 * ((n : ℝ) + 1) / ((n : ℝ) + 2)
  have hR : R ≠ 0 := (Real.sqrt_pos.mpr (sum_blockMass_fourth_pos a ha)).ne'
  have hWeight (b : Fin L) : unitSquaredMassWeights a b = (S / R) * squareNormalizedBlockMasses a b := by
    change (a b) ^ 2 / R = S / R * ((a b) ^ 2 / S)
    field_simp [show S ≠ 0 from ha, hR]
  symm
  calc
    _ = (Real.sqrt ((n : ℝ) + 1) * (S / R)) *
        ∑ b, squareNormalizedBlockMasses a b * (normalizedBlockShareIPR (u b) - m) := by
      rw [weightedProductSum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      rw [hWeight, centeredSphericalParticipation]
      dsimp [m]
      ring
    _ = _ := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [sum_squareNormalizedBlockMasses_eq_one a ha, one_mul]
      rfl

def centeredSiteToBlockParticipationLaw (n : ℕ) (a : Fin L → ℝ) : ProbabilityMeasure ℝ :=
  observationLaw (blockCoordinateShareLaw (n + 1) L) (measurable_centeredSiteToBlockParticipation n a)

theorem tendsto_centeredSiteToBlockParticipationLaw (N L : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (a : (n : ℕ) → Fin (L n) → ℝ) (ha : ∀ n, (∑ b, (a n b) ^ 2) ≠ 0) :
    Tendsto (fun n ↦ centeredSiteToBlockParticipationLaw (N n) (a n)) atTop (𝓝 participationGaussianLaw) := by
  have h := tendsto_weightedSphericalParticipationLaw N L hN
    (fun n ↦ unitSquaredMassWeights (a n)) (fun n ↦ sum_unitSquaredMassWeights_sq (a n) (ha n))
  apply h.congr
  intro n
  apply ProbabilityMeasure.toMeasure_injective
  change (blockCoordinateShareLaw (N n + 1) (L n)).map
      (weightedProductSum (unitSquaredMassWeights (a n)) (centeredSphericalParticipation (N n))) =
    (blockCoordinateShareLaw (N n + 1) (L n)).map (centeredSiteToBlockParticipation (N n) (a n))
  exact Measure.map_congr (ae_of_all _ fun u ↦
    (centeredSiteToBlockParticipation_eq_weightedProductSum (N n) (a n) (ha n) u).symm)

end NHBandPoisson
