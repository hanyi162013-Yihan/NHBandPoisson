module

public import NHBandPoisson.PeriodicGroupedFullPowerLimit
public import NHBandPoisson.PeriodicGroupedNeighborhoodScoreLimit
public import NHBandPoisson.PeriodicGroupedScoreCovarianceTruncation
public import NHBandPoisson.PeriodicGroupedScoreTruncation

/-! A bounded block score vector with a mean-square Gaussian coupling
retains its full covariance after localization and block-mass weighting. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

theorem scoreLocalizationError_le (W L i m : ℕ)
    (hW : 0 < W) (hL : 0 < L) (hi : i ≤ m) :
    let N := ((W * L : ℕ) : ℝ)
    let K := 3 * (m + 1) + 3
    let η := N * (N ^ (-((K : ℕ) : ℝ))) ^ 2
    4 * (W : ℝ) ^ (i + 2) * η * ((L : ℝ) ^ i + (L : ℝ) ^ (2 * i)) ≤ 8 / N := by
  intro N K η
  have hL₁ : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hP : (L : ℝ) ^ i + (L : ℝ) ^ (2 * i) ≤
      (L : ℝ) ^ (i + 1) + (L : ℝ) ^ (2 * (i + 1)) :=
    add_le_add (pow_le_pow_right₀ hL₁ (by omega)) (pow_le_pow_right₀ hL₁ (by omega))
  have h := powerLocalizationError_le W L (i + 1) (m + 1) hW hL (by omega)
  change 2 * (W : ℝ) ^ (i + 2) * η *
    ((L : ℝ) ^ (i + 1) + (L : ℝ) ^ (2 * (i + 1))) ≤ 4 / N at h
  calc
    _ ≤ 4 * (W : ℝ) ^ (i + 2) * η * ((L : ℝ) ^ (i + 1) + (L : ℝ) ^ (2 * (i + 1))) :=
      mul_le_mul_of_nonneg_left hP (by dsimp [η, N]; positivity)
    _ = 2 * (2 * (W : ℝ) ^ (i + 2) * η * ((L : ℝ) ^ (i + 1) + (L : ℝ) ^ (2 * (i + 1)))) := by ring
    _ ≤ 2 * (4 / N) := mul_le_mul_of_nonneg_left h (by norm_num)
    _ = _ := by ring

variable {I X : Type*} [Fintype I] [DecidableEq I]
variable [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

set_option maxHeartbeats 2300000 in
theorem tendsto_periodicGroupedFullScoreLaw_of_covariance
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
    (A : GaussianCovarianceCone I) (e : I → ℕ) (he : ∀ i, e i ≠ 0) (g : I → Fin k)
    {B : ∀ n, (Fin (n + 1) → ℝ) → EuclideanSpace ℝ I} (hB : ∀ n, Measurable (B n))
    (hBdd : ∀ n i u, (∀ j, u j ∈ Icc (0 : ℝ) 1) → |B n u i| ≤ 4 * (((n + 1 : ℕ) : ℝ)) ^ (e i + 2))
    (hLp : ∀ n i, MemLp (fun x : EuclideanSpace ℝ I ↦ x i) 2
      (observationLaw (sphericalCoordinateShareLaw (n + 1)) (hB n) : Measure (EuclideanSpace ℝ I)))
    (hMean : ∀ n i, (∫ x : EuclideanSpace ℝ I, x i ∂
      (observationLaw (sphericalCoordinateShareLaw (n + 1)) (hB n) : Measure (EuclideanSpace ℝ I))) = 0)
    (C : ℕ → ProbabilityMeasure (EuclideanSpace ℝ I × EuclideanSpace ℝ I))
    (hC₁ : ∀ n, (C n).map Prod.fst = observationLaw (sphericalCoordinateShareLaw (n + 1)) (hB n))
    (hC₂ : ∀ n, (C n).map Prod.snd = zeroMeanMultivariateGaussianLaw A.val)
    (hMoment : Tendsto (fun n ↦ ∫ x : EuclideanSpace ℝ I × EuclideanSpace ℝ I,
      ‖x.1 - x.2‖ ^ 2 ∂(C n : Measure (EuclideanSpace ℝ I × EuclideanSpace ℝ I))) atTop (𝓝 0))
    (left : Fin k → Bool)
    {H : ∀ n, FullAnchorInput (W n + 1) (L n) → X} (hH : ∀ n, Measurable (H n))
    (hHI : ∀ n U x, H n (unitaryFamilyAnchorInput U x) = H n x)
    {Q : ProbabilityMeasure (X × GaussianCovarianceCone I)} :
    let s n := Real.sqrt (((((W n + 1) * L n) : ℕ) : ℝ) * bulkMeanDensityLimit (W n + 1) (z n))
    Tendsto (fun n ↦ observationLaw (fullOrientedLineAnchorLaw (W n + 1) (L n))
      ((hH n).prodMk (measurable_periodicRankFullScoreCovariance A e g left (s n) (z n) (r n))))
      atTop (𝓝 Q) →
    Tendsto (fun n ↦ observationLaw (fullOrientedLineAnchorLaw (W n + 1) (L n))
      (measurable_periodicGroupedFullScoreObservation (hH n) e g
        (hB (W n)) left (s n) (z n) (r n)))
      atTop (𝓝 (gaussianCovarianceMarkedLaw Q)) := by
  intro s hCov
  let w n := W n + 1
  let N n := w n * L n
  have hw n : 0 < w n := Nat.succ_pos _
  have hLpos n : 0 < L n := NeZero.pos _
  let m := Finset.univ.sup e
  let K := 3 * (m + 1) + 3
  obtain ⟨radius, hR, hS, hCollar⟩ :=
    exists_periodicRankCollarEvent_tendsto hCoupling hLower hδ hδ' (Nat.cast_nonneg K)
      w L hw hL hN hScale z hz q r hr left
  let η n := (N n : ℝ) * ((N n : ℝ) ^ (-((K : ℕ) : ℝ))) ^ 2
  let Input n := FullAnchorInput (w n) (L n)
  let μ n := fullOrientedLineAnchorLaw (w n) (L n)
  let CFull n (x : Input n) := (H n x, periodicRankFullScoreCovariance A e g left (s n) (z n) (r n) x)
  let CPart n (x : Input n) := (H n x,
    periodicRankNeighborhoodScoreCovariance A e g left (s n) (z n) (r n) (radius n) x)
  let RFull n := periodicGroupedFullScoreObservation (H n) e g (B (W n)) left (s n) (z n) (r n)
  let RPart n := periodicGroupedNeighborhoodScoreObservation (H n) e g (B (W n)) left (s n) (z n) (r n) (radius n)
  let F n (x : Input n) := (CFull n x, RFull n x)
  let G n (x : Input n) := (CPart n x, RPart n x)
  have hCF n : Measurable (CFull n) := (hH n).prodMk (measurable_periodicRankFullScoreCovariance _ _ _ _ _ _ _)
  have hCP n : Measurable (CPart n) := (hH n).prodMk (measurable_periodicRankNeighborhoodScoreCovariance _ _ _ _ _ _ _ _)
  have hRF n : Measurable (RFull n) := measurable_periodicGroupedFullScoreObservation (hH n) _ _
    (hB (W n)) _ _ _ _
  have hRP n : Measurable (RPart n) := measurable_periodicGroupedNeighborhoodScoreObservation (hH n) _ _
    (hB (W n)) _ _ _ _ _
  obtain ⟨Cdist, hCdist, hDist⟩ := exists_covarianceDist_le_mul_entryBound (I := I)
  let Centry := ∑ i, ∑ j, |A.val i j|
  have hCentry : 0 ≤ Centry := by dsimp [Centry]; positivity
  have hEntry i j : |A.val i j| ≤ Centry :=
    (Finset.single_le_sum (fun l _ ↦ abs_nonneg (A.val i l))
      (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun l _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg (A.val l j))
        (Finset.mem_univ i))
  have hNreal : Tendsto (fun n ↦ (N n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hInv : Tendsto (fun n ↦ 4 / (N n : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero, div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp hNreal).const_mul (4 : ℝ)
  have hInv₈ : Tendsto (fun n ↦ 8 / (N n : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero, div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp hNreal).const_mul (8 : ℝ)
  have hRErr : Tendsto (fun n ↦ Real.sqrt (Fintype.card I : ℝ) * (8 / (N n : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hInv₈.const_mul (Real.sqrt (Fintype.card I : ℝ))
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
    have hOrder (i : I) : e i ≤ m := Finset.le_sup (f := e) (Finset.mem_univ i)
    have hN₀ : 0 ≤ 4 / (N n : ℝ) := by positivity
    have hReadout : dist (RFull n x).2 (RPart n x).2 ≤ ε := by
      apply le_trans _ hεR.le
      apply euclideanDist_le_sqrt_card_mul_entryBound _ _ (show 0 ≤ 8 / (N n : ℝ) by positivity)
      intro i
      obtain ⟨v, hv, hV, hProj, hMax, hBall⟩ := hVec (g i)
      have h := abs_periodicGroupedScore_sub_neighborhood_le (H n) e g (B (W n)) left (s n) (z n) (r n) x i
        (he i) _ (by positivity) (hBdd (W n) i) hSn hv hV hProj hMax hBall
      exact h.trans (scoreLocalizationError_le (w n) (L n) (e i) m (hw n) (hLpos n) (hOrder i))
    have hCovar : dist (CFull n x).2 (CPart n x).2 ≤ ε := by
      apply le_trans _ hεC.le
      apply hDist _ _ (mul_nonneg hCentry hN₀)
      intro i j
      by_cases hG : g i = g j
      · obtain ⟨v, hv, hV, hProj, hMax, hBall⟩ := hVec (g i)
        have h := abs_periodicRankFullScoreCovariance_sub_neighborhood_apply_le A e g left (s n) (z n) (r n) x i j
          hG (he i) (he j) hSn hv hV hProj hMax hBall
        exact h.trans (mul_le_mul (hEntry i j)
          (powerGramLocalizationError_le (w n) (L n) (e i) (e j) (m + 1) (hw n) (hLpos n)
            ((hOrder i).trans (Nat.le_succ m)) ((hOrder j).trans (Nat.le_succ m)))
          (by dsimp [η, N]; positivity) hCentry)
      · simp only [CFull, CPart, periodicRankFullScoreCovariance, periodicRankNeighborhoodScoreCovariance,
          groupedScoreCovariance_apply, ite_eq_right hG, sub_self, abs_zero]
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
    tendsto_periodicGroupedNeighborhoodScoreLaw_of_covariance hRadial hδ hδ' W L hL hW hN hScale
      z hz q hq r hr A e g hB hLp hMean C hC₁ hC₂ hMoment left radius hR hS hH hHI hCPart
  apply tendsto_observationLaw_of_dist_tendsto_zero μ hRP hRF hPart
  intro ε hε
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono ?_ (measure_ne_top _ _)) (hClose ε hε)
  intro x hx
  change ε < dist (RPart n x) (RFull n x) at hx
  rw [dist_comm] at hx
  change ε < max (dist (CFull n x) (CPart n x)) (dist (RFull n x) (RPart n x))
  exact hx.trans_le (le_max_right _ _)

end NHBandPoisson
