module

public import NHBandPoisson.PinnedRingGibbsCoordinateLimit
public import NHBandPoisson.QuadraticRingCoordinateCovarianceLimit
public import NHBandPoisson.GaussianVarianceTotalVariation
public import NHBandPoisson.RingEigenlinePolynomialTests

/-! For the actual conditional eigenline near the origin, one scaled
log-mass increment has a Gaussian limit with variance (3sqrt{3}/2).
The approximation also decouples it from the residual ring increments. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

namespace NHBandPoisson

def nearOriginRingMicroscopicVariance : ℝ := 3*Real.sqrt 3/2

theorem nearOriginRingMicroscopicVariance_pos : 0 < nearOriginRingMicroscopicVariance := by
  unfold nearOriginRingMicroscopicVariance
  positivity

theorem tvDist_prod_right_eq_of_probability {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (γ : Measure Y) [IsProbabilityMeasure γ] (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    tvDist (P.prod γ) (Q.prod γ) = tvDist P Q := by
  have h := tvDist_map_measurableEquiv (P.prod γ) (Q.prod γ) (MeasurableEquiv.prodComm : (X × Y) ≃ᵐ (Y × X))
  change tvDist ((P.prod γ).map Prod.swap) ((Q.prod γ).map Prod.swap) = _ at h
  rw [Measure.prod_swap,Measure.prod_swap,tvDist_prod_left_eq_of_probability] at h
  exact h.symm

set_option maxHeartbeats 8500000 in
theorem exists_tendsto_tvDist_rightEigenlineCoordinateProduct_near_origin_at
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n+1)
    (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    (hBulk : ∀ n, ‖z n‖^2 ≤ 1-(1/2:ℝ))
    {A₀ A : ℝ} (hA₀ : 0 < A₀)
    (hLower : ∀ᶠ n in atTop, A₀ ≤ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ))
    (hUpper : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (hEnergy : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*‖z n‖^2) atTop (𝓝 0))
    (j : ∀ n, Fin (k n+1)) :
    ∃ (v : ∀ n, RingIncrements (k n+1)) (hV : ∀ n, 0 < (v n).val (j n)),
      (∀ n, (∑ i, |(v n).val i|) ≤ 18) ∧
      (∀ n, (1:ℝ)/56 ≤ (v n).val (j n)) ∧
      (∀ n (y : RingIncrements (k n+1)), (∑ i, (v n).val i*flatScoreLinear (‖z n‖^2)
        (k n+1) y.val i) = y.val (j n)) ∧
      Tendsto (fun n ↦
        let P := (rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n) :
          Measure (RingIncrements (k n+1)))
        let T := ringCoordinateSplit (j n) (v n) (hV n).ne' (Real.sqrt ((m n+2:ℕ):ℝ))
          (Real.sqrt_pos.mpr (by positivity)).ne'
        let μ := P.map T
        tvDist μ ((gaussianReal 0 nearOriginRingMicroscopicVariance.toNNReal).prod (μ.map Prod.snd)))
        atTop (𝓝 0) := by
  let W (n : ℕ) : ℝ := (m n+2:ℕ)
  let q (n : ℕ) := ‖z n‖^2
  let M (n : ℕ) := 44+24*Real.sqrt (3*W n)*‖z n‖
  let H (n : ℕ) (y : RingIncrements (k n+1)) :=
    Real.log (ringJacobianPrefactor (m n) (k n) (z n) y).toReal
  have hW (n : ℕ) : 1 ≤ W n := by dsimp [W]; exact_mod_cast (show 1 ≤ m n+2 by omega)
  have hW₀ (n : ℕ) : 0 < W n := zero_lt_one.trans_le (hW n)
  have hq (n : ℕ) : 0 ≤ q n := sq_nonneg _
  have hqLim : Tendsto q atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall hq) (Eventually.of_forall fun n ↦ ?_) hEnergy
    have hL : (1:ℝ) ≤ ((k n+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos (k n)
    exact le_mul_of_one_le_left (hq n) hL
  have hZ (n : ℕ) : ‖z n‖ ≤ 1 := by
    nlinarith only [hBulk n,sq_nonneg (‖z n‖-1)]
  have hM (n : ℕ) : 0 ≤ M n := by unfold M; positivity
  let M₀ := 44+24*Real.sqrt (3/A₀)
  have hM₀ : 0 ≤ M₀ := by dsimp [M₀]; positivity
  have hMBound : ∀ᶠ n in atTop, M n ≤ M₀ := by
    filter_upwards [hLower,hEnergy.eventually (Iio_mem_nhds zero_lt_one)] with n hn hE
    have hWL : A₀*W n ≤ ((k n+1:ℕ):ℝ) := (le_div_iff₀ (hW₀ n)).mp hn
    have hProd := (mul_le_mul_of_nonneg_right hWL (hq n)).trans hE.le
    have hWq : W n*q n ≤ 1/A₀ := (le_div_iff₀ hA₀).mpr (by linarith only [hProd])
    have hV : (Real.sqrt (3*W n)*‖z n‖)^2 ≤ 3/A₀ := by
      rw [mul_pow,Real.sq_sqrt (by positivity [hW₀ n])]
      change 3*W n*q n ≤ _
      have h := mul_le_mul_of_nonneg_left hWq (by norm_num : (0:ℝ) ≤ 3)
      convert h using 1 <;> ring
    have hSQ := Real.le_sqrt_of_sq_le hV
    unfold M M₀
    linarith only [hSQ]
  have hH (n : ℕ) : Measurable (H n) :=
    Real.measurable_log.comp (ENNReal.measurable_toReal.comp (measurable_ringJacobianPrefactor _ _ _))
  have hLip (n : ℕ) := log_ringJacobianPrefactor_sub_le_of_sqrtEnergy (m n) (k n)
    (by have := hk n; omega) (z n) (hZ n)
  have hGibbs (n : ℕ) := ringProfileWeight_eq_gibbsWeight_jacobian (m n) (k n)
    (by have := hk n; omega) (z n) (hZ n)
  have hFin (n : ℕ) : (∫⁻ y, gibbsWeight (q n) (W n) (H n) y ∂pinnedIncrementMeasure (k n)) ≠ ∞ := by
    unfold W H q
    simpa only [← hGibbs n] using ringProfileWeight_lintegral_ne_top (m n) (k n) (hk n) (z n)
  have hLaw (n : ℕ) : rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n) =
      pinnedRingGibbsProbabilityLaw (k n) (q n) (W n) (H n) (hFin n) := by
    rw [rightEigenlineIncrementLaw_eq_profile _ _ (hk n) _ (hZ n),
      pointwisePinnedIncrementProbabilityLaw_eq_gibbs_of_weight_at_energy _ _ (hk n) _ (hZ n) (q n)
        (hH n) (hGibbs n) (hFin n)]
  have hk' (n : ℕ) : 2 ≤ k n+1 := (by decide : 2 ≤ 4).trans (hk n)
  obtain ⟨v,hV,hDir,hVnorm,hTV⟩ := exists_tendsto_tvDist_pinnedRingGibbsCoordinateProduct_zero
    q W M k hk' hq hBulk hW hWidth hM hM₀ hMBound hUpper H hH hLip hFin j
  let T (n : ℕ) := ringCoordinateSplit (j n) (v n) (hV n).ne' (Real.sqrt (W n))
    (Real.sqrt_pos.mpr (hW₀ n)).ne'
  let P (n : ℕ) := (rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n) :
    Measure (RingIncrements (k n+1)))
  let μ (n : ℕ) := (P n).map (T n)
  let γ (n : ℕ) := gaussianReal 0 ((v n).val (j n)).toNNReal
  let G := gaussianReal 0 nearOriginRingMicroscopicVariance.toNNReal
  have hTV' : Tendsto (fun n ↦ tvDist (μ n) ((γ n).prod ((μ n).map Prod.snd))) atTop (𝓝 0) := by
    apply hTV.congr
    intro n
    simp only [μ,P,T,γ,hLaw n]
  have hVar : Tendsto (fun n ↦ (v n).val (j n)) atTop (𝓝 nearOriginRingMicroscopicVariance) := by
    let u (n : ℕ) := ringIncrementCyclicShift (j n) (v n)
    have hU (n : ℕ) : (∑ i, |(u n).val i|) ≤ 18 := by
      change (∑ i, |(v n).val (i+j n)|) ≤ 18
      exact (Equiv.sum_comp (Equiv.addRight (j n)) (fun i ↦ |(v n).val i|)).trans_le (hVnorm n)
    have hRep (n : ℕ) (y : RingIncrements (k n+1)) :
        (∑ i, (u n).val i*flatScoreLinear (q n) (k n+1) y.val i) = y.val 0 :=
      ringIncrementCyclicShift_represents_zero (j n) (v n) (hDir n) y
    have h := tendsto_flatScoreDirection_zero_of_near_origin q hq hqLim k
      (fun n ↦ by have := hk' n; omega) hK u hU hRep
    simpa only [u,ringIncrementCyclicShift,zero_add,nearOriginRingMicroscopicVariance] using h
  have hG := tendsto_tvDist_gaussianReal_zero_of_variance_tendsto hV nearOriginRingMicroscopicVariance_pos hVar
  have hSmall := hTV'.add hG
  rw [add_zero] at hSmall
  have hVLo (n : ℕ) : (1:ℝ)/56 ≤ (v n).val (j n) :=
    flatScoreCoordinate_direction_variance_ge (hq n) (by norm_num : (0:ℝ)<1/2)
      (by norm_num) (hBulk n) (hk' n) (j n) (v n) (hDir n)
  refine ⟨v,hV,hVnorm,hVLo,hDir,squeeze_zero (fun _ ↦ tvDist_nonneg) (fun n ↦ ?_) hSmall⟩
  change tvDist (μ n) (G.prod ((μ n).map Prod.snd)) ≤ _
  have hP (n : ℕ) : IsProbabilityMeasure (μ n) :=
    (Measure.isProbabilityMeasure_map_iff (T n).continuous.measurable.aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure ((μ n).map Prod.snd) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr (hP n)
  refine (tvDist_triangle (μ n) ((γ n).prod ((μ n).map Prod.snd))
    (G.prod ((μ n).map Prod.snd))).trans_eq ?_
  rw [tvDist_prod_right_eq_of_probability]


theorem exists_tendsto_tvDist_rightEigenlineCoordinateProduct_near_origin
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n+1)
    (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    (hBulk : ∀ n, ‖z n‖^2 ≤ 1-(1/2:ℝ))
    {A₀ A : ℝ} (hA₀ : 0 < A₀)
    (hLower : ∀ᶠ n in atTop, A₀ ≤ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ))
    (hUpper : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (hEnergy : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*‖z n‖^2) atTop (𝓝 0)) :
    ∃ (v : ∀ n, RingIncrements (k n+1)) (hV : ∀ n, 0 < (v n).val 0),
      (∀ n, (∑ i, |(v n).val i|) ≤ 18) ∧
      (∀ n, (1:ℝ)/56 ≤ (v n).val 0) ∧
      Tendsto (fun n ↦
        let P := (rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n) :
          Measure (RingIncrements (k n+1)))
        let T := ringCoordinateSplit 0 (v n) (hV n).ne' (Real.sqrt ((m n+2:ℕ):ℝ))
          (Real.sqrt_pos.mpr (by positivity)).ne'
        let μ := P.map T
        tvDist μ ((gaussianReal 0 nearOriginRingMicroscopicVariance.toNNReal).prod (μ.map Prod.snd)))
        atTop (𝓝 0) := by
  obtain ⟨v,hV,hN,hLo,_,hTV⟩ := exists_tendsto_tvDist_rightEigenlineCoordinateProduct_near_origin_at
    m k z hk hK hWidth hBulk hA₀ hLower hUpper hEnergy (fun _ ↦ 0)
  exact ⟨v,hV,hN,hLo,hTV⟩

end NHBandPoisson
