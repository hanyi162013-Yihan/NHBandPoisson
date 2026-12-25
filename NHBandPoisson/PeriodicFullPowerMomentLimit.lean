module

public import NHBandPoisson.PeriodicFullPowerReadout
public import NHBandPoisson.PeriodicRankCollarEvent

/-! Independent Gaussian limits for whole-eigenvector site power fluctuations at
finitely many distinct spectral ranks in the localized Poisson regime. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal Matrix Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

theorem powerLocalizationError_le (W L j m : ℕ) (hW : 0 < W) (hL : 0 < L) (hj : j ≤ m) :
    let N := ((W * L : ℕ) : ℝ)
    let K := 3 * m + 3
    2 * (W : ℝ) ^ (j + 1) * (N * (N ^ (-((K : ℕ) : ℝ))) ^ 2) *
      ((L : ℝ) ^ j + (L : ℝ) ^ (2 * j)) ≤ 4 / N := by
  intro N K
  have hN : 0 < N := by dsimp [N]; exact_mod_cast Nat.mul_pos hW hL
  have hNW : (W : ℝ) ≤ N := by dsimp [N]; exact_mod_cast Nat.le_mul_of_pos_right W hL
  have hNL : (L : ℝ) ≤ N := by dsimp [N]; exact_mod_cast Nat.le_mul_of_pos_left L hW
  have hN₁ : 1 ≤ N := by dsimp [N]; exact_mod_cast (show 1 ≤ W * L from Nat.mul_pos hW hL)
  have hWpow : (W : ℝ) ^ (j + 1) ≤ N ^ (m + 1) :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hNW _).trans (pow_le_pow_right₀ hN₁ (Nat.add_le_add_right hj 1))
  have hLpow (a b : ℕ) (hab : a ≤ b) : (L : ℝ) ^ a ≤ N ^ b :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hNL _).trans (pow_le_pow_right₀ hN₁ hab)
  have hSum : (L : ℝ) ^ j + (L : ℝ) ^ (2 * j) ≤ 2 * N ^ (2 * m) := by
    have h₁ := hLpow j (2 * m) (by omega)
    have h₂ := hLpow (2 * j) (2 * m) (by omega)
    linarith
  have hDecay : N ^ (-((K : ℕ) : ℝ)) ≤ 1 := by
    rw [Real.rpow_neg hN.le, Real.rpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hN₁)
  have hSq : (N ^ (-((K : ℕ) : ℝ))) ^ 2 ≤ N ^ (-((K : ℕ) : ℝ)) :=
    sq_le (Real.rpow_nonneg hN.le _) hDecay
  calc
    _ ≤ 2 * N ^ (m + 1) * (N * N ^ (-((K : ℕ) : ℝ))) * (2 * N ^ (2 * m)) := by gcongr
    _ = 4 / N := by
      rw [Real.rpow_neg hN.le, Real.rpow_natCast]
      have hK : K = (m + 1) + (2 * m) + 2 := by dsimp [K]; omega
      rw [hK, pow_add, pow_add]
      field_simp
      ring

theorem euclideanDist_le_sqrt_card_mul_entryBound {I : Type*} [Fintype I] (x y : EuclideanSpace ℝ I)
    {a : ℝ} (ha : 0 ≤ a) (h : ∀ i, |x i - y i| ≤ a) :
    dist x y ≤ Real.sqrt (Fintype.card I : ℝ) * a := by
  rw [dist_eq_norm]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  calc
    _ ≤ ∑ _ : I, a ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      change (x i - y i) ^ 2 ≤ a ^ 2
      exact (sq_le_sq).mpr (by rw [abs_of_nonneg ha]; exact h i)
    _ = _ := by simp

theorem euclideanDist_le_sqrt_card_mul {k : ℕ} (x y : EuclideanSpace ℝ (Fin k))
    {a : ℝ} (ha : 0 ≤ a) (h : ∀ i, |x i - y i| ≤ a) :
    dist x y ≤ Real.sqrt (k : ℝ) * a := by
  simpa only [Fintype.card_fin] using euclideanDist_le_sqrt_card_mul_entryBound x y ha h

def BulkPeriodicFullPowerMomentLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ, ∀ hL : (∀ n, 4 ≤ L n),
    Tendsto W atTop atTop → Tendsto (fun n ↦ (W n + 1) * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n + 1) ((W n + 1) * L n)) atTop (𝓝 0) →
    ∀ z : ℕ → ℂ, (∀ n, z n ∈ bulk δ) → ∀ (k : ℕ) (q : Fin k → ℕ), Injective q →
      ∀ (r : ∀ n, Fin k → Fin (Fintype.card (Site (W n + 1) (L n)))),
        (∀ᶠ n in atTop, ∀ i, (r n i).val = q i) → ∀ (p : Fin k → ℕ), (∀ i, p i ≠ 0) → ∀ left : Fin k → Bool,
          let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
          let : ∀ n, NeZero (Fintype.card (Site (W n + 1) (L n))) :=
            fun n ↦ ⟨by rw [card_site]; exact (Nat.mul_pos (Nat.succ_pos _) (NeZero.pos (L n))).ne'⟩
          let s n := Real.sqrt (((((W n + 1) * L n) : ℕ) : ℝ) * bulkMeanDensityLimit (W n + 1) (z n))
          Tendsto (fun n ↦ observationLaw (fullOrientedLineAnchorLaw (W n + 1) (L n))
            (measurable_periodicRankFullPowerObservation p left (s n) (z n) (r n))) atTop
            (𝓝 ((observationLaw MarkedPoissonSample.law measurable_poissonSampledAnchorProfileJointObservation).prod
              (zeroMeanMultivariateGaussianLaw (disjointPowerMomentCovariance p).val)))

set_option maxHeartbeats 2400000 in
theorem bulkPeriodicFullPowerMomentLaw_of_neighborhoodLaw
    (hNeighborhood : BulkPeriodicNeighborhoodPowerMomentLaw)
    (hCoupling : BulkPeriodicNearestBlockProfileCoupling)
    (hLower : ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ c > 0,
      ∀ W : ℕ, 1 ≤ W → ∀ z ∈ bulk δ, c ≤ bulkMeanDensityLimit W z) :
    BulkPeriodicFullPowerMomentLaw := by
  intro δ hδ hδ' W L hL hW hN hScale z hz k q hq r hr p hpPower left _ _ s
  let w n := W n + 1
  let N n := w n * L n
  have hw n : 0 < w n := Nat.succ_pos _
  have hLpos n : 0 < L n := NeZero.pos _
  let m := Finset.univ.sup p
  let K := 3 * m + 3
  have hK : 0 ≤ (K : ℝ) := Nat.cast_nonneg K
  obtain ⟨radius, hR, hS, hCollar⟩ :=
    exists_periodicRankCollarEvent_tendsto hCoupling hLower hδ hδ' hK
      w L hw hL hN hScale z hz q r hr left
  let η n := (N n : ℝ) * ((N n : ℝ) ^ (-((K : ℕ) : ℝ))) ^ 2
  let X := SampledAnchorProfileJointObservation
  let : MetricSpace X := metrizableSpaceMetric _
  let μ n := fullOrientedLineAnchorLaw (w n) (L n)
  let F n := periodicRankNeighborhoodPowerObservation p left (s n) (z n) (r n) (radius n)
  let G n := periodicRankFullPowerObservation p left (s n) (z n) (r n)
  have hF n : Measurable (F n) := measurable_periodicRankNeighborhoodPowerObservation p left _ _ _ _
  have hG n : Measurable (G n) := measurable_periodicRankFullPowerObservation p left _ _ _
  apply tendsto_observationLaw_of_dist_tendsto_zero μ hF hG
    (hNeighborhood δ hδ hδ' W L hL hW hN hScale z hz k q hq r hr p left radius hR hS)
  intro ε hε
  have hNreal : Tendsto (fun n ↦ (N n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hErr : Tendsto (fun n ↦ Real.sqrt (k : ℝ) * (4 / (N n : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero, div_eq_mul_inv] using
      (((tendsto_inv_atTop_zero.comp hNreal).const_mul (4 : ℝ)).const_mul (Real.sqrt (k : ℝ)))
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) _ hCollar
  filter_upwards [hS, hErr.eventually (gt_mem_nhds hε)] with n hSn hεn
  apply measureReal_mono _ (measure_ne_top _ _)
  intro x hFar
  by_contra hOutside
  have hVec : x ∈ periodicRankCollarEvent left (s n) (z n) (r n) (radius n) (η n) :=
    not_not.mp hOutside
  have hNear : dist (F n x) (G n x) ≤ ε := by
    rw [Prod.dist_eq, max_le_iff]
    constructor
    · change dist (periodicSampledAnchorProfileJointObservation (s n) (z n) x)
        (periodicSampledAnchorProfileJointObservation (s n) (z n) x) ≤ ε
      rw [dist_self]
      exact hε.le
    · apply le_trans (_ : _ ≤ Real.sqrt (k : ℝ) * (4 / (N n : ℝ))) hεn.le
      apply euclideanDist_le_sqrt_card_mul _ _ (by positivity)
      intro i
      obtain ⟨v, hv, hV, hProj, hMax, hBall⟩ := hVec i
      have h := abs_periodicRankPower_sub_neighborhood_le p left (s n) (z n) (r n) x i
        (hpPower i) hSn hv hV hProj hMax hBall
      rw [abs_sub_comm]
      have hOrder : p i ≤ m := Finset.le_sup (f := p) (Finset.mem_univ i)
      exact h.trans (powerLocalizationError_le (w n) (L n) (p i) m (hw n) (hLpos n) hOrder)
  exact (not_lt_of_ge hNear) hFar

end NHBandPoisson
