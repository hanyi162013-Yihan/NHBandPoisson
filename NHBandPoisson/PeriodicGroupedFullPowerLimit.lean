module

public import NHBandPoisson.PeriodicGroupedNeighborhoodPowerLimit
public import NHBandPoisson.PeriodicGroupedPowerTruncation
public import NHBandPoisson.PeriodicFullPowerMomentLimit
public import NHBandPoisson.PeriodicRankCollarEvent

/-! Multiple power orders at any finite set of spectral ranks admit
Gaussian mixture limits with the covariance of the full mass profiles. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

theorem powerGramLocalizationError_le (W L i j m : ℕ) (hW : 0 < W) (hL : 0 < L)
    (hi : i ≤ m) (hj : j ≤ m) :
    let N := ((W * L : ℕ) : ℝ)
    let K := 3 * m + 3
    (N * (N ^ (-((K : ℕ) : ℝ))) ^ 2) *
      (((L : ℝ) ^ i + (L : ℝ) ^ (2 * i)) + ((L : ℝ) ^ j + (L : ℝ) ^ (2 * j))) ≤ 4 / N := by
  intro N K
  let η := N * (N ^ (-((K : ℕ) : ℝ))) ^ 2
  let A (i : ℕ) := (L : ℝ) ^ i + (L : ℝ) ^ (2 * i)
  have hHalf (k : ℕ) (hk : k ≤ m) : η * A k ≤ 2 / N := by
    have hW₁ : (1 : ℝ) ≤ W := by exact_mod_cast hW
    have hT := powerLocalizationError_le W L k m hW hL hk
    change 2 * (W : ℝ) ^ (k + 1) * η * A k ≤ 4 / N at hT
    calc
      _ ≤ (W : ℝ) ^ (k + 1) * (η * A k) := le_mul_of_one_le_left
        (by dsimp [η, A, N]; positivity) (one_le_pow₀ hW₁)
      _ = (2 * (W : ℝ) ^ (k + 1) * η * A k) / 2 := by ring
      _ ≤ (4 / N) / 2 := div_le_div_of_nonneg_right hT (by norm_num)
      _ = _ := by ring
  change η * (A i + A j) ≤ 4 / N
  rw [mul_add]
  exact (add_le_add (hHalf i hi) (hHalf j hj)).trans_eq (by ring)

variable {I X : Type*} [Fintype I] [DecidableEq I]
variable [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

set_option maxHeartbeats 2300000 in
theorem tendsto_periodicGroupedFullPowerLaw_of_covariance
    (hRadial : BulkPeriodicSampledRadialFamilyMarkLaw)
    (hCoupling : BulkPeriodicNearestBlockProfileCoupling)
    (hLower : ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ c > 0,
      ∀ W : ℕ, 1 ≤ W → ∀ z ∈ bulk δ, c ≤ bulkMeanDensityLimit W z)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) (W L : ℕ → ℕ)
    [∀ n, NeZero (L n)] [∀ n, NeZero (Fintype.card (Site (W n + 1) (L n)))]
    (hL : ∀ n, 4 ≤ L n) (hW : Tendsto W atTop atTop)
    (hN : Tendsto (fun n ↦ (W n + 1) * L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n + 1) ((W n + 1) * L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ)
    {k : ℕ} (q : Fin k → ℕ) (hq : Injective q)
    (r : ∀ n, Fin k → Fin (Fintype.card (Site (W n + 1) (L n))))
    (hr : ∀ᶠ n in atTop, ∀ i, (r n i).val = q i)
    (p : I → ℕ) (hp : ∀ i, p i ≠ 0) (g : I → Fin k) (left : Fin k → Bool)
    {H : ∀ n, FullAnchorInput (W n + 1) (L n) → X} (hH : ∀ n, Measurable (H n))
    (hHI : ∀ n U x, H n (unitaryFamilyAnchorInput U x) = H n x)
    {Q : ProbabilityMeasure (X × GaussianCovarianceCone I)} :
    let s n := Real.sqrt (((((W n + 1) * L n) : ℕ) : ℝ) * bulkMeanDensityLimit (W n + 1) (z n))
    Tendsto (fun n ↦ observationLaw (fullOrientedLineAnchorLaw (W n + 1) (L n))
      ((hH n).prodMk (measurable_periodicRankFullPowerCovariance p g left (s n) (z n) (r n))))
      atTop (𝓝 Q) →
    Tendsto (fun n ↦ observationLaw (fullOrientedLineAnchorLaw (W n + 1) (L n))
      (measurable_periodicGroupedFullPowerObservation (hH n) p g left (s n) (z n) (r n)))
      atTop (𝓝 (gaussianCovarianceMarkedLaw Q)) := by
  intro s hCov
  let w n := W n + 1
  let N n := w n * L n
  have hw n : 0 < w n := Nat.succ_pos _
  have hLpos n : 0 < L n := NeZero.pos _
  let m := Finset.univ.sup p
  let K := 3 * m + 3
  obtain ⟨radius, hR, hS, hCollar⟩ :=
    exists_periodicRankCollarEvent_tendsto hCoupling hLower hδ hδ' (Nat.cast_nonneg K)
      w L hw hL hN hScale z hz q r hr left
  let η n := (N n : ℝ) * ((N n : ℝ) ^ (-((K : ℕ) : ℝ))) ^ 2
  let Input n := FullAnchorInput (w n) (L n)
  let μ n := fullOrientedLineAnchorLaw (w n) (L n)
  let CFull n (x : Input n) := (H n x, periodicRankFullPowerCovariance p g left (s n) (z n) (r n) x)
  let CPart n (x : Input n) := (H n x,
    periodicRankNeighborhoodPowerCovariance p g left (s n) (z n) (r n) (radius n) x)
  let RFull n := periodicGroupedFullPowerObservation (H n) p g left (s n) (z n) (r n)
  let RPart n := periodicGroupedNeighborhoodPowerObservation (H n) p g left (s n) (z n) (r n) (radius n)
  let F n (x : Input n) := (CFull n x, RFull n x)
  let G n (x : Input n) := (CPart n x, RPart n x)
  have hCF n : Measurable (CFull n) := (hH n).prodMk (measurable_periodicRankFullPowerCovariance _ _ _ _ _ _)
  have hCP n : Measurable (CPart n) := (hH n).prodMk (measurable_periodicRankNeighborhoodPowerCovariance _ _ _ _ _ _ _)
  have hRF n : Measurable (RFull n) := measurable_periodicGroupedFullPowerObservation (hH n) _ _ _ _ _ _
  have hRP n : Measurable (RPart n) := measurable_periodicGroupedNeighborhoodPowerObservation (hH n) _ _ _ _ _ _ _
  obtain ⟨Cdist, hCdist, hDist⟩ := exists_covarianceDist_le_mul_entryBound (I := I)
  let Centry := ∑ i, ∑ j, |sphericalPowerMomentCovariance p i j|
  have hCentry : 0 ≤ Centry := by dsimp [Centry]; positivity
  have hEntry i j : |sphericalPowerMomentCovariance p i j| ≤ Centry :=
    (Finset.single_le_sum (fun l _ ↦ abs_nonneg (sphericalPowerMomentCovariance p i l))
      (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun l _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg (sphericalPowerMomentCovariance p l j))
        (Finset.mem_univ i))
  have hNreal : Tendsto (fun n ↦ (N n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hInv : Tendsto (fun n ↦ 4 / (N n : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero, div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp hNreal).const_mul (4 : ℝ)
  have hRErr : Tendsto (fun n ↦ Real.sqrt (Fintype.card I : ℝ) * (4 / (N n : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hInv.const_mul (Real.sqrt (Fintype.card I : ℝ))
  have hCErr : Tendsto (fun n ↦ Cdist * (Centry * (4 / (N n : ℝ)))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (hInv.const_mul Centry).const_mul Cdist
  have hClose (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n ↦ (μ n).real {x | ε < dist (F n x) (G n x)}) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) _ hCollar
    filter_upwards [hS, hRErr.eventually (gt_mem_nhds hε), hCErr.eventually (gt_mem_nhds hε)]
      with n hSn hεR hεC
    apply measureReal_mono _ (measure_ne_top _ _)
    intro x hFar
    by_contra hOutside
    have hVec : x ∈ periodicRankCollarEvent left (s n) (z n) (r n) (radius n) (η n) :=
      not_not.mp hOutside
    have hOrder (i : I) : p i ≤ m := Finset.le_sup (f := p) (Finset.mem_univ i)
    have hN₀ : 0 ≤ 4 / (N n : ℝ) := by positivity
    have hReadout : dist (RFull n x).2 (RPart n x).2 ≤ ε := by
      apply le_trans _ hεR.le
      apply euclideanDist_le_sqrt_card_mul_entryBound _ _ hN₀
      intro i
      obtain ⟨v, hv, hV, hProj, hMax, hBall⟩ := hVec (g i)
      have h := abs_periodicGroupedPower_sub_neighborhood_le (H n) p g left (s n) (z n) (r n) x i
        (hp i) hSn hv hV hProj hMax hBall
      exact h.trans (powerLocalizationError_le (w n) (L n) (p i) m (hw n) (hLpos n) (hOrder i))
    have hCovar : dist (CFull n x).2 (CPart n x).2 ≤ ε := by
      apply le_trans _ hεC.le
      apply hDist _ _ (mul_nonneg hCentry hN₀)
      intro i j
      by_cases hG : g i = g j
      · obtain ⟨v, hv, hV, hProj, hMax, hBall⟩ := hVec (g i)
        have h := abs_periodicRankFullPowerCovariance_sub_neighborhood_apply_le p g left (s n) (z n) (r n) x i j
          hG (hp i) (hp j) hSn hv hV hProj hMax hBall
        exact h.trans (mul_le_mul (hEntry i j)
          (powerGramLocalizationError_le (w n) (L n) (p i) (p j) m (hw n) (hLpos n) (hOrder i) (hOrder j))
          (by dsimp [η, N]; positivity) hCentry)
      · simp only [CFull, CPart, periodicRankFullPowerCovariance, periodicRankNeighborhoodPowerCovariance,
          groupedPowerMomentCovariance_apply, ite_eq_right hG, sub_self, abs_zero]
        exact mul_nonneg hCentry hN₀
    have hNear : dist (F n x) (G n x) ≤ ε := by
      change max (dist (CFull n x) (CPart n x)) (dist (RFull n x) (RPart n x)) ≤ ε
      rw [max_le_iff, Prod.dist_eq, Prod.dist_eq, max_le_iff, max_le_iff]
      exact ⟨⟨by change dist (H n x) (H n x) ≤ ε; rw [dist_self]; exact hε.le, hCovar⟩,
        ⟨by change dist (H n x) (H n x) ≤ ε; rw [dist_self]; exact hε.le, hReadout⟩⟩
    exact (not_lt_of_ge hNear) hFar
  have hFarC (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n ↦ (μ n).real {x | ε < dist (CFull n x) (CPart n x)}) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ measureReal_nonneg)
      (fun n ↦ measureReal_mono ?_ (measure_ne_top _ _)) (hClose ε hε)
    intro x hx
    change ε < dist (CFull n x) (CPart n x) at hx
    change ε < max (dist (CFull n x) (CPart n x)) (dist (RFull n x) (RPart n x))
    exact hx.trans_le (le_max_left _ _)
  have hCPart : Tendsto (fun n ↦ observationLaw (μ n) (hCP n)) atTop (𝓝 Q) :=
    tendsto_observationLaw_of_dist_tendsto_zero μ hCF hCP hCov hFarC
  have hPart : Tendsto (fun n ↦ observationLaw (μ n) (hRP n)) atTop (𝓝 (gaussianCovarianceMarkedLaw Q)) :=
    tendsto_periodicGroupedNeighborhoodPowerLaw_of_covariance hRadial hδ hδ' W L hL hW hN hScale
      z hz q hq r hr p g left radius hR hS hH hHI hCPart
  apply tendsto_observationLaw_of_dist_tendsto_zero μ hRP hRF hPart
  intro ε hε
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono ?_ (measure_ne_top _ _)) (hClose ε hε)
  intro x hx
  change ε < dist (RPart n x) (RFull n x) at hx
  rw [dist_comm] at hx
  change ε < max (dist (CFull n x) (CPart n x)) (dist (RFull n x) (RPart n x))
  exact hx.trans_le (le_max_right _ _)

end NHBandPoisson
