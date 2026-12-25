module

public import NHBandPoisson.PeriodicFullEntropyReadout
public import NHBandPoisson.PeriodicFullPowerMomentLimit

/-! Whole-eigenline entropy fluctuations at distinct spectral ranks
converge to independent Gaussian marks in the periodic Poisson regime. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal Matrix Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

theorem entropyLocalizationError_le (W L : ℕ) (hW : 0 < W) (hL : 0 < L) :
    let N := ((W * L : ℕ) : ℝ)
    4 * (W : ℝ) ^ 3 * (N * (N ^ (-(9 : ℝ))) ^ 2) * ((L : ℝ) + (L : ℝ) ^ 2) ≤ 8 / N := by
  intro N
  have h₁ : 1 ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L from hL)
  have hL₄ : (L : ℝ) ≤ (L : ℝ) ^ 4 := by
    simpa only [pow_one] using (pow_le_pow_right₀ h₁ (show 1 ≤ 4 by decide))
  have hSum : (L : ℝ) + (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 2 + (L : ℝ) ^ 4 := by linarith
  have h := powerLocalizationError_le W L 2 2 hW hL le_rfl
  have h' : 2 * (W : ℝ) ^ 3 * (N * (N ^ (-(9 : ℝ))) ^ 2) * ((L : ℝ) ^ 2 + (L : ℝ) ^ 4) ≤ 4 / N := by
    simpa only [Nat.reduceAdd, Nat.reduceMul, Nat.cast_ofNat] using h
  calc
    _ ≤ 4 * (W : ℝ) ^ 3 * (N * (N ^ (-(9 : ℝ))) ^ 2) * ((L : ℝ) ^ 2 + (L : ℝ) ^ 4) :=
      mul_le_mul_of_nonneg_left hSum (by dsimp [N]; positivity)
    _ = 2 * (2 * (W : ℝ) ^ 3 * (N * (N ^ (-(9 : ℝ))) ^ 2) * ((L : ℝ) ^ 2 + (L : ℝ) ^ 4)) := by ring
    _ ≤ 2 * (4 / N) := mul_le_mul_of_nonneg_left h' (by norm_num)
    _ = _ := by ring

def BulkPeriodicFullEntropyLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ, ∀ hL : (∀ n, 4 ≤ L n),
    Tendsto W atTop atTop → Tendsto (fun n ↦ (W n + 1) * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n + 1) ((W n + 1) * L n)) atTop (𝓝 0) →
    ∀ z : ℕ → ℂ, (∀ n, z n ∈ bulk δ) → ∀ (k : ℕ) (q : Fin k → ℕ), Injective q →
      ∀ (r : ∀ n, Fin k → Fin (Fintype.card (Site (W n + 1) (L n)))),
        (∀ᶠ n in atTop, ∀ i, (r n i).val = q i) → ∀ left : Fin k → Bool,
          let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
          let : ∀ n, NeZero (Fintype.card (Site (W n + 1) (L n))) :=
            fun n ↦ ⟨by rw [card_site]; exact (Nat.mul_pos (Nat.succ_pos _) (NeZero.pos (L n))).ne'⟩
          let s n := Real.sqrt (((((W n + 1) * L n) : ℕ) : ℝ) * bulkMeanDensityLimit (W n + 1) (z n))
          Tendsto (fun n ↦ observationLaw (fullOrientedLineAnchorLaw (W n + 1) (L n))
            (measurable_periodicRankFullEntropyObservation left (s n) (z n) (r n))) atTop
            (𝓝 ((observationLaw MarkedPoissonSample.law measurable_poissonSampledAnchorProfileJointObservation).prod
              (independentEntropyGaussianLaw (Fin k))))

set_option maxHeartbeats 2400000 in
theorem bulkPeriodicFullEntropyLaw_of_neighborhoodLaw
    (hNeighborhood : BulkPeriodicNeighborhoodEntropyLaw)
    (hCoupling : BulkPeriodicNearestBlockProfileCoupling)
    (hLower : ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ c > 0,
      ∀ W : ℕ, 1 ≤ W → ∀ z ∈ bulk δ, c ≤ bulkMeanDensityLimit W z) :
    BulkPeriodicFullEntropyLaw := by
  intro δ hδ hδ' W L hL hW hN hScale z hz k q hq r hr left _ _ s
  let w n := W n + 1
  let N n := w n * L n
  have hw n : 0 < w n := Nat.succ_pos _
  have hLpos n : 0 < L n := NeZero.pos _
  obtain ⟨radius, hR, hS, hCollar⟩ :=
    exists_periodicRankCollarEvent_tendsto hCoupling hLower hδ hδ' (K := 9) (by norm_num)
      w L hw hL hN hScale z hz q r hr left
  let η n := (N n : ℝ) * ((N n : ℝ) ^ (-(9 : ℝ))) ^ 2
  let X := SampledAnchorProfileJointObservation
  let : MetricSpace X := metrizableSpaceMetric _
  let μ n := fullOrientedLineAnchorLaw (w n) (L n)
  let F n := periodicRankNeighborhoodEntropyObservation left (s n) (z n) (r n) (radius n)
  let G n := periodicRankFullEntropyObservation left (s n) (z n) (r n)
  have hF n : Measurable (F n) := measurable_periodicRankNeighborhoodEntropyObservation left _ _ _ _
  have hG n : Measurable (G n) := measurable_periodicRankFullEntropyObservation left _ _ _
  apply tendsto_observationLaw_of_dist_tendsto_zero μ hF hG
    (hNeighborhood δ hδ hδ' W L hL hW hN hScale z hz k q hq r hr left radius hR hS)
  intro ε hε
  have hNreal : Tendsto (fun n ↦ (N n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hErr : Tendsto (fun n ↦ 8 / (N n : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero, div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hNreal).const_mul (8 : ℝ)
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) _ hCollar
  filter_upwards [hS, hErr.eventually (gt_mem_nhds hε)] with n hSn hεn
  apply measureReal_mono _ (measure_ne_top _ _)
  intro x hFar
  by_contra hOutside
  have hVec : x ∈ periodicRankCollarEvent left (s n) (z n) (r n) (radius n) (η n) := not_not.mp hOutside
  have hNear : dist (F n x) (G n x) ≤ ε := by
    rw [Prod.dist_eq, max_le_iff]
    constructor
    · change dist (periodicSampledAnchorProfileJointObservation (s n) (z n) x)
        (periodicSampledAnchorProfileJointObservation (s n) (z n) x) ≤ ε
      rw [dist_self]
      exact hε.le
    · apply (dist_pi_le_iff hε.le).mpr
      intro i
      obtain ⟨v, hv, hV, hProj, hMax, hBall⟩ := hVec i
      have h := abs_periodicRankEntropy_sub_neighborhood_le left (s n) (z n) (r n) x i hSn hv hV hProj hMax hBall
      rw [Real.dist_eq, abs_sub_comm]
      exact h.trans ((entropyLocalizationError_le (w n) (L n) (hw n) (hLpos n)).trans hεn.le)
  exact (not_lt_of_ge hNear) hFar

end NHBandPoisson
