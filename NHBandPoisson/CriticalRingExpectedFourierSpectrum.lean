module

public import NHBandPoisson.RingSignedMassSpectrum
public import NHBandPoisson.CriticalRingExpectedGridFourierMoments
public import NHBandPoisson.CriticalRingExpectedGridMoments
public import NHBandPoisson.NonnegativeTsumConvergence

/-! The entire expected discrete Fourier power spectrum converges
in the sum of absolute differences along critical profile subsequences. -/

@[expose] public noncomputable section

open AddCircle Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson

def ringWindowExpectedSignedMassPower (W L : ℕ) (left : Bool) (U : Set ℂ) (j : ℤ) : ℝ :=
  ∫ x, ringSignedMassPower x j ∂(ringWindowPhysicalBlockMassProbability W L left U : Measure (Fin L → ℝ))

theorem summable_ringWindowExpectedSignedMassPower (W L : ℕ) (left : Bool) (U : Set ℂ) :
    Summable (ringWindowExpectedSignedMassPower W L left U) := by
  refine summable_of_ne_finset_zero (s := ringSignedFrequencies L) fun j hj ↦ ?_
  simp [ringWindowExpectedSignedMassPower,ringSignedMassPower,ite_eq_right hj]

theorem ae_ringWindowScaledMassProbability_gridMean_eq_one {W : ℕ} (k : ℕ) (left : Bool) (U : Set ℂ) :
    ∀ᵐ f ∂(ringWindowScaledMassProbability (W := W) k left U : Measure C(unitInterval, ℝ)),
      ringPathSiteMean (k+1) f = 1 := by
  rw [ringWindowScaledMassProbability_eq_map,ProbabilityMeasure.toMeasure_map]
  let F := ringScaledBlockMassPath (k+1) (Real.sqrt (((k+1:ℕ):ℝ)/(W:ℝ)))
  have hF := (continuous_ringScaledBlockMassPath (Nat.succ_pos k)
    (Real.sqrt (((k+1:ℕ):ℝ)/(W:ℝ)))).measurable
  have hS : MeasurableSet {f : C(unitInterval, ℝ) | ringPathSiteMean (k+1) f = 1} :=
    measurableSet_eq_fun (ringPathSiteMean (k+1)).continuous.measurable measurable_const
  apply (ae_map_iff (f := F) hF.aemeasurable hS).mpr
  exact ae_of_all _ (ringPathSiteMean_ringScaledBlockMassPath_eq_one (Nat.succ_pos k) _)

theorem sum_sq_ringGridMassFourierCoordinate {L : ℕ} [NeZero L]
    (f : C(unitInterval, ℝ)) (hf : ringPathSiteMean L f = 1) :
    (∑ b : Fin L, ‖ringGridMassFourierCoordinate L (b.val:ℤ) f‖^2) =
      (ringBlockMassStatistics L f).1-1 := by
  simp only [ringGridMassFourierCoordinate_eq_blockMassVectorFourierCoordinate,
    sum_sq_blockMassVectorFourierCoordinate]
  let g : C(unitInterval, ℝ) := (f-1)^2
  change ((L:ℝ)⁻¹)*(∑ b : Fin L, g (quadraticRingSiteTime b)) = ringPathSiteMean L (f^2)-1
  rw [← div_eq_inv_mul,← ringPathSiteMean_apply]
  have hG : g = f^2-(2:ℝ) • f+1 := by
    ext t
    simp only [g,ContinuousMap.pow_apply,ContinuousMap.sub_apply,ContinuousMap.one_apply,
      ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul]
    ring
  rw [hG,map_add,map_sub,map_smul,hf,ringPathSiteMean_one (NeZero.pos L),smul_eq_mul]
  ring

theorem tsum_ringWindowExpectedSignedMassPower_eq_participation
    (m k : ℕ) (hk : 4 ≤ k+1) (left : Bool) {U : Set ℂ} (hU : MeasurableSet U)
    (hBulk : ∀ z ∈ U, ‖z‖ ≤ 1)
    (hCount : 0 < (expectedSpectrum (matrixLaw (m+2) (k+1))).real U) :
    (∑' j : ℤ, ringWindowExpectedSignedMassPower (m+2) (k+1) left U j) =
      ∫ f, (ringBlockMassStatistics (k+1) f).1-1
        ∂(ringWindowScaledMassProbability (W := m+2) k left U : Measure C(unitInterval, ℝ)) := by
  let L := k+1
  let : NeZero L := ⟨Nat.succ_ne_zero _⟩
  let P := ringWindowPhysicalBlockMassProbability (m+2) L left U
  let Q := ringWindowScaledMassProbability (W := m+2) k left U
  let j (b : Fin L) := (b.val:ℤ)
  let G (x : Fin L → ℂ) : ℝ := ∑ b, ‖x b‖^2
  have hG : Continuous G := continuous_finsetSum _ fun b _ ↦ (continuous_apply b).norm.fun_pow 2
  have hF : Measurable (blockMassVectorFourierFamily (L := L) j) :=
    (continuous_pi fun b ↦ continuous_blockMassVectorFourierCoordinate (j b)).measurable
  have hH : Measurable (ringGridMassFourierFamily L j) :=
    (continuous_pi fun b ↦ continuous_ringGridMassFourierCoordinate L (j b)).measurable
  have hI (j' : ℤ) : Integrable (fun x : Fin L → ℝ ↦ ‖blockMassVectorFourierCoordinate j' x‖^2)
      (P : Measure (Fin L → ℝ)) := by
    apply Integrable.of_bound ((continuous_blockMassVectorFourierCoordinate j').norm.fun_pow 2).aestronglyMeasurable 1
    filter_upwards [ae_ringWindowPhysicalBlockMassProbability_fourier_norm_le_one (m+2) L left U j'] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ (norm_nonneg _) hx 2).trans_eq (one_pow 2)
  have hTotal :
      (∑' j' : ℤ, ringWindowExpectedSignedMassPower (m+2) L left U j') =
        ∫ x, G (blockMassVectorFourierFamily j x) ∂(P : Measure (Fin L → ℝ)) := by
    rw [tsum_eq_sum (s := ringSignedFrequencies L) (fun j' hj' ↦ by
      simp [ringWindowExpectedSignedMassPower,ringSignedMassPower,ite_eq_right hj'])]
    simp only [G,blockMassVectorFourierFamily]
    rw [integral_finsetSum _ (fun b _ ↦ hI (j b))]
    unfold ringSignedFrequencies
    rw [Finset.sum_image (injective_ringSignedFrequency L).injOn]
    apply Finset.sum_congr rfl
    intro b _
    have hb : (b.val:ℤ).bmod L ∈ ringSignedFrequencies L :=
      Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩
    simp only [ringWindowExpectedSignedMassPower,ringSignedMassPower,ite_eq_left hb,
      blockMassVectorFourierCoordinate_bmod,j,P]
  rw [hTotal,← integral_map hF.aemeasurable hG.aestronglyMeasurable,
    ← ProbabilityMeasure.toMeasure_map]
  have hMap : Q.map (ringGridMassFourierFamily L j) = P.map (blockMassVectorFourierFamily j) :=
    ringWindowScaledMassProbability_map_gridFourier_eq_physical j m k hk left hU hBulk hCount
  rw [← hMap,ProbabilityMeasure.toMeasure_map,integral_map hH.aemeasurable hG.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [ae_ringWindowScaledMassProbability_gridMean_eq_one (W := m+2) k left U] with f hf
  exact sum_sq_ringGridMassFourierCoordinate f hf

set_option maxHeartbeats 1500000 in
theorem tendsto_tsum_abs_sub_ringWindowExpectedSignedMassPower_of_weakLimit
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (hRatio : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hRadius : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)*(r n)^2 ≤ B)
    (left : Bool) (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hSub : ∀ n, ∀ z ∈ U n, ‖z‖ ≤ r n)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    {R : ProbabilityMeasure C(unitInterval, ℝ)}
    (hWeak : Tendsto (fun n ↦ ringWindowScaledMassProbability (W := m n+2) (k n) left (U n))
      atTop (𝓝 R))
    {a C : ℝ} (ha : 0 < a) (hC : 0 < C)
    (hComp : ∀ S : Set C(unitInterval, ℝ), MeasurableSet S →
      (R : Measure C(unitInterval, ℝ)).real S ≤ C*Real.sqrt
        (((quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one).map
          (unitIntervalNormalizedExponentialPath a) : Measure C(unitInterval, ℝ)).real S)) :
    Tendsto (fun n ↦ ∑' j : ℤ, |ringWindowExpectedSignedMassPower (m n+2) (k n+1) left (U n) j -
      (∫ f, ‖circleMassFourierCoordinate j f‖^2 ∂(R.map ringPeriodicPath : Measure C(UnitAddCircle, ℝ)))|)
      atTop (𝓝 0) := by
  let Q (n : ℕ) := ringWindowScaledMassProbability (W := m n+2) (k n) left (U n)
  let S := R.map ringPeriodicPath
  let G (j : ℤ) := ∫ f, ‖circleMassFourierCoordinate j f‖^2 ∂(S : Measure C(UnitAddCircle, ℝ))
  have hBulk (n : ℕ) (z : ℂ) (hz : z ∈ U n) : ‖z‖ ≤ 1 := (hSub n z hz).trans (hr' n)
  have hBulk' : ∀ᶠ n in atTop, ∀ z ∈ U n, ‖z‖ ≤ 1 := Eventually.of_forall hBulk
  have hSum := (hasSum_expected_ringWindowMassFourier_of_weakLimit m k hk hK left U hU hBulk'
    hCount hWeak ha hC hComp).1
  apply tendsto_tsum_abs_sub_of_nonneg
    (fun n j ↦ integral_nonneg fun x ↦ ringSignedMassPower_nonneg x j)
    (fun j ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (fun n ↦ summable_ringWindowExpectedSignedMassPower _ _ _ _) hSum.summable
  · intro j
    have h := tendsto_integral_ringWindowPhysicalMassFourierFamily_of_weakLimit m k hk hK left U hU
      hBulk' hCount hWeak (fun _ : Unit ↦ j) ((continuous_apply ()).norm.fun_pow 2)
    refine h.congr' ?_
    filter_upwards [eventually_mem_ringSignedFrequencies
      (tendsto_atTop_mono (fun n ↦ Nat.le_succ (k n)) hK) j] with n hn
    simp only [ringSignedMassPower,ite_eq_left hn,
      blockMassVectorFourierFamily]
  · let Rμ := (R : Measure C(unitInterval, ℝ))
    let H (n : ℕ) (f : C(unitInterval, ℝ)) := (ringBlockMassStatistics (k n+1) f).1
    let J (f : C(unitInterval, ℝ)) := (unitIntervalMassStatistics f).1
    have h := tendsto_integral_ringWindowGridJointMoment_of_weakLimit m k hk hK hWidth
      hA hB hRatio r hr hr' hRadius left U hU hSub hCount hWeak ha hC hComp 0 1 0
    have hH (n : ℕ) : ringBlockMassJointMomentReadout (k n+1) 0 1 0 = H n := by
      funext f
      simp [ringBlockMassJointMomentReadout,H]
    have hJ : unitIntervalMassJointMomentReadout 0 1 0 = J := by
      funext f
      simp [unitIntervalMassJointMomentReadout,J]
    simp only [hH,hJ] at h
    have hRInt : Integrable J Rμ := by
      have hNorm := (integrable_massProfile_moments_of_normalizedBridge_comparison ha hC R hComp 2).1
      apply hNorm.mono' (continuous_unitIntervalMassStatistics.fst.aestronglyMeasurable)
      apply ae_of_all
      intro f
      change ‖unitIntervalPathMean (f^2)‖ ≤ ‖f‖^2
      have hPos : 0 ≤ unitIntervalPathMean (f^2) := by
        simpa only [map_zero] using unitIntervalPathMean_mono (f := 0) (g := f^2)
          (fun t ↦ sq_nonneg (f t))
      rw [Real.norm_of_nonneg hPos]
      have hBnd := unitIntervalPathMean_mono (f := f^2) (g := ContinuousMap.const _ (‖f‖^2))
        (fun t ↦ (sq_le_sq.mpr (by
          rw [abs_of_nonneg (norm_nonneg f),← Real.norm_eq_abs]
          exact f.norm_coe_le_norm t) : (f t)^2 ≤ ‖f‖^2))
      have he : ContinuousMap.const unitInterval (‖f‖^2) = (‖f‖^2:ℝ) • 1 := by
        ext t
        simp
      simpa only [he,map_smul,unitIntervalPathMean_one,smul_eq_mul,mul_one] using hBnd
    have he :
        (∫ f, J f ∂Rμ)-(1:ℝ) = ∑' j : ℤ, G j := by
      rw [hSum.tsum_eq]
      have hOne : (∫ _ : C(unitInterval, ℝ), (1:ℝ) ∂Rμ) = 1 := by
        rw [integral_const,probReal_univ,one_smul]
      rw [← hOne,← integral_sub hRInt (integrable_const (1:ℝ))]
      have hMean := ae_unitIntervalPathMean_eq_one_of_ac_normalizedBridge a
        (absolutelyContinuous_of_measureReal_le_sqrt hComp)
      have hLoop := ae_ringWindowScaledMassProbability_weakLimit_one_eq_zero m k left U hWeak
      refine (integral_participationGap_eq_ringMassProfileCovariance_zero R
        (integrable_massProfile_moments_of_normalizedBridge_comparison ha hC R hComp 2).1 hMean ?_)
      apply measure_map_eval_eq_of_circleEval_stationary R hLoop
      intro u
      simpa only [zero_add] using ringWindowScaledMassProbability_weakLimit_circleEval_shift
        m k hk hK left U hU hBulk' hCount hWeak (fun _ : Unit ↦ (0:UnitAddCircle)) u
    have h' := h.sub (tendsto_const_nhds (x := (1:ℝ)))
    rw [he] at h'
    obtain ⟨C',_,hI⟩ := exists_eventually_integral_ringWindowGridJointMoment_le m k hk hK hWidth
      hA hB hRatio r hr hr' hRadius U hU hSub hCount 0 1 0
    refine h'.congr' ?_
    filter_upwards [hCount,hI] with n hn hn'
    change (∫ f, H n f ∂(Q n : Measure C(unitInterval, ℝ)))-1 =
      ∑' j, ringWindowExpectedSignedMassPower (m n+2) (k n+1) left (U n) j
    rw [tsum_ringWindowExpectedSignedMassPower_eq_participation (m n) (k n) (hk n)
      left (hU n) (hBulk n) hn]
    have hInt : Integrable (H n) (Q n : Measure C(unitInterval, ℝ)) := hH n ▸ (hn' left).1
    change (∫ f, H n f ∂(Q n : Measure C(unitInterval, ℝ)))-1 =
      ∫ f, H n f-1 ∂(Q n : Measure C(unitInterval, ℝ))
    rw [integral_sub hInt (integrable_const _),integral_const,probReal_univ,one_smul]

end NHBandPoisson
