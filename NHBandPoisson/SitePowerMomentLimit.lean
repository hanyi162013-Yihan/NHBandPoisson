module

public import NHBandPoisson.WeightedSphericalPowerMomentLimit

/-! The full site power statistics use a different block-mass weight
row for each order. The overlap of these rows controls their covariance. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory
open scoped Topology Matrix

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {L : ℕ}

def unitBlockPowerWeights (k : ℕ) (m : Fin L → ℝ) (b : Fin L) : ℝ :=
  (m b) ^ k / Real.sqrt (∑ j, ((m j) ^ k) ^ 2)

theorem sum_unitBlockPowerWeights_sq (k : ℕ) (m : Fin L → ℝ) {b : Fin L} (hb : m b ≠ 0) :
    (∑ j, (unitBlockPowerWeights k m j) ^ 2) = 1 := by
  let S := ∑ j, ((m j) ^ k) ^ 2
  have hS : 0 < S := (sq_pos_of_ne_zero (pow_ne_zero k hb)).trans_le
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg ((m j) ^ k)) (Finset.mem_univ b))
  simp only [unitBlockPowerWeights, div_pow]
  change (∑ j, ((m j) ^ k) ^ 2 / Real.sqrt S ^ 2) = 1
  rw [← Finset.sum_div, Real.sq_sqrt hS.le, div_self hS.ne']

def sitePowerMomentFromShares (k : ℕ) (m : Fin L → ℝ) {W : ℕ} (u : Fin L → Fin W → ℝ) : ℝ :=
  (∑ b, (m b) ^ k * sphericalPowerMoment k (u b)) / ∑ b, (m b) ^ k

theorem sitePowerMomentFromShares_eq_site_sum (n k : ℕ) (m : Fin L → ℝ) (u : Fin L → Fin (n + 1) → ℝ) :
    sitePowerMomentFromShares k m u =
      ((((n + 1 : ℕ) : ℝ) ^ k) / ((n + 1 : ℕ) : ℝ)) *
        ((∑ b, ∑ j, (m b * u b j) ^ k) / ∑ b, (m b) ^ k) := by
  unfold sitePowerMomentFromShares
  simp_rw [sphericalPowerMoment_eq_scaled_sum, mul_pow, ← Finset.mul_sum]
  let c := (((n + 1 : ℕ) : ℝ) ^ k) / ((n + 1 : ℕ) : ℝ)
  have hTerm (b : Fin L) : (m b) ^ k * (c * ∑ j, (u b j) ^ k) =
      c * ((m b) ^ k * ∑ j, (u b j) ^ k) := by ring
  change (∑ b, (m b) ^ k * (c * ∑ j, (u b j) ^ k)) / ∑ b, (m b) ^ k =
    c * ((∑ b, (m b) ^ k * ∑ j, (u b j) ^ k) / ∑ b, (m b) ^ k)
  simp_rw [hTerm]
  rw [← Finset.mul_sum, mul_div_assoc]

def centeredSitePowerMomentVector (p : I → ℕ) (n : ℕ) (m : Fin L → ℝ) (u : Fin L → Fin (n + 1) → ℝ) :
    EuclideanSpace ℝ I :=
  coordinateWeightedProductSum (fun i ↦ unitBlockPowerWeights (p i) m)
    (centeredSphericalPowerMomentFluctuation p n) u

omit [DecidableEq I] in
theorem measurable_centeredSitePowerMomentVector (p : I → ℕ) (n : ℕ) (m : Fin L → ℝ) :
    Measurable (centeredSitePowerMomentVector p n m) :=
  measurable_coordinateWeightedProductSum _ (continuous_centeredSphericalPowerMomentFluctuation p n).measurable

omit [Fintype I] [DecidableEq I] in
theorem centeredSitePowerMomentVector_apply (p : I → ℕ) (n : ℕ) (m : Fin L → ℝ)
    (i : I) (ha : (∑ b, (m b) ^ p i) ≠ 0) (u : Fin L → Fin (n + 1) → ℝ) :
    (centeredSitePowerMomentVector p n m u) i =
      Real.sqrt (((n + 1 : ℕ) : ℝ)) * ((∑ b, (m b) ^ p i) / Real.sqrt (∑ b, ((m b) ^ p i) ^ 2)) *
        (sitePowerMomentFromShares (p i) m u - sphericalPowerMomentMean n (p i)) := by
  let k := p i
  let T := ∑ b, (m b) ^ k
  let R := Real.sqrt (∑ b, ((m b) ^ k) ^ 2)
  let S := ∑ b, (m b) ^ k * sphericalPowerMoment k (u b)
  let c := sphericalPowerMomentMean n k
  let t := Real.sqrt (((n + 1 : ℕ) : ℝ))
  have hSum : (∑ b, (m b) ^ k * (sphericalPowerMoment k (u b) - c)) = S - T * c := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, S, T]
  have hL : (centeredSitePowerMomentVector p n m u) i = t * ((S - T * c) / R) := by
    change (∑ b, ((m b) ^ k / R) * (t * (sphericalPowerMoment k (u b) - c))) = _
    have hTerm (b : Fin L) :
        ((m b) ^ k / R) * (t * (sphericalPowerMoment k (u b) - c)) =
        t * (((m b) ^ k * (sphericalPowerMoment k (u b) - c)) / R) := by ring
    simp_rw [hTerm, ← Finset.mul_sum, ← Finset.sum_div, hSum]
  rw [hL]
  change t * ((S - T * c) / R) = t * (T / R) * (S / T - c)
  have hEq : T * (S / T - c) = S - T * c := by
    rw [mul_sub, mul_div_cancel₀ (a := S) (b := T) ha]
  rw [show t * (T / R) * (S / T - c) = t * ((T * (S / T - c)) / R) by ring, hEq]

omit [DecidableEq I] in
theorem covariance_centeredSitePowerMomentVector (p : I → ℕ) (n : ℕ) (m : Fin L → ℝ) (i k : I) :
    cov[fun u ↦ (centeredSitePowerMomentVector p n m u) i, fun u ↦ (centeredSitePowerMomentVector p n m u) k;
      blockCoordinateShareLaw (n + 1) L] =
      powerWeightGram (fun j ↦ unitBlockPowerWeights (p j) m) i k *
        (((n + 1 : ℕ) : ℝ) * cov[sphericalPowerMoment (p i), sphericalPowerMoment (p k);
          sphericalCoordinateShareLaw (n + 1)]) := by
  have h := covariance_coordinateWeightedProductSum (sphericalCoordinateShareLaw (n + 1))
    (fun j ↦ unitBlockPowerWeights (p j) m) (continuous_centeredSphericalPowerMomentFluctuation p n).measurable
    (fun j ↦ memLp_centeredSphericalPowerCoordinate_two n (p j)) i k
  change _ = powerWeightGram (fun j ↦ unitBlockPowerWeights (p j) m) i k *
    cov[centeredSphericalPowerCoordinate n (p i), centeredSphericalPowerCoordinate n (p k);
      sphericalCoordinateShareLaw (n + 1)] at h
  rw [covariance_centeredSphericalPowerCoordinate] at h
  exact h

theorem tendsto_centeredSitePowerMomentLaw_of_profileGram (p : I → ℕ)
    (N L : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (m : ∀ n, Fin (L n) → ℝ) (hm : ∀ n, ∃ b, m n b ≠ 0)
    (K : Matrix I I ℝ) (hK : ∀ i k, Tendsto (fun n ↦
      powerWeightGram (fun j ↦ unitBlockPowerWeights (p j) (m n)) i k) atTop (𝓝 (K i k))) :
    Tendsto (fun n ↦ observationLaw (blockCoordinateShareLaw (N n + 1) (L n))
      (measurable_centeredSitePowerMomentVector p (N n) (m n))) atTop
      (𝓝 (zeroMeanMultivariateGaussianLaw (sphericalPowerMomentCovariance p ⊙ K))) := by
  apply tendsto_weightedSphericalPowerMomentLaw_of_weightGram p N L hN
    (fun n i ↦ unitBlockPowerWeights (p i) (m n)) _ K hK
  intro n i
  obtain ⟨b, hb⟩ := hm n
  exact sum_unitBlockPowerWeights_sq (p i) (m n) hb

end NHBandPoisson
