module

public import NHBandPoisson.LengthEnergyEigenlineBridge
public import NHBandPoisson.NormalizedPositiveDensityMassLimit
public import NHBandPoisson.FiniteDensityRegularity
public import NHBandPoisson.OriginEigenlineBridge

/-! At fixed width and length, the true conditional increment law is
continuous in the spectral parameter in total variation. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators ENNReal NNReal Topology Matrix ComplexConjugate

namespace NHBandPoisson

private theorem continuous_determinantMoment_of_continuous_entries
    {X I : Type*} [TopologicalSpace X] [Fintype I] [DecidableEq I]
    (A : X → I → Matrix I I ℂ) (hA : ∀ i j l, Continuous (fun x ↦ A x i j l)) :
    Continuous (fun x ↦ determinantMoment (A x)) := by
  unfold determinantMoment
  exact continuous_finsetSum _ fun σ _ ↦ continuous_finsetSum _ fun τ _ ↦
    (continuous_finsetProd _ fun i _ ↦ hA i (σ i) (τ i)).const_mul _

set_option maxHeartbeats 5800000 in
theorem continuous_ringJacobianPrefactor_spectral (m k : ℕ) (y : RingIncrements (k+1)) :
    Continuous (fun z ↦ ringJacobianPrefactor m k z y) := by
  let x := (pinnedIncrementEquiv k).symm y
  let μ := pinnedProfileMass x
  let b : Fin (k+1) := 0
  let a : Fin (m+2) := 0
  let i : Site (m+2) (k+1) := (b,a)
  let v (z : ℂ) := alignedPinnedParameter b a z μ
  have hV (z : ℂ) : pinnedVector i (v z) = alignedVector a μ :=
    pinnedVector_alignedPinnedParameter b a z μ rfl
  have hZ (z : ℂ) : v z i = z := alignedPinnedParameter_at_pin b a z μ
  have hC (r c : Site (m+2) (k+1)) (j : RowSupport r) :
      (fun z ↦ jacobianRowCoefficients i (v z) r c j) =
        fun _ ↦ jacobianRowCoefficients i (v 0) r c j := by
    funext z
    simp only [jacobianRowCoefficients,hV]
  have hM (r c : Site (m+2) (k+1)) :
      Continuous (fun z ↦ jacobianRowMean i (v z) r c) := by
    by_cases hc : c = i
    · simp only [jacobianRowMean,hc,ite_true,hV]
      exact continuous_const
    · simp only [jacobianRowMean,hc,ite_false,hV,hZ]
      by_cases hA : Adjacent r.1 c.1
      · simp only [hA,dite_true,gaussianRowLift]
        exact (continuous_id.mul_const _ |>.const_mul _).sub (by
          by_cases hr : r = c
          · simp only [hr,ite_true]
            exact continuous_id
          · simp only [hr,ite_false]
            exact continuous_const)
      · simp only [hA,dite_false]
        by_cases hr : r = c
        · simp only [hr,ite_true,zero_sub]
          exact continuous_id.neg
        · simp only [hr,ite_false,sub_zero]
          exact continuous_const
  have hA (r c d : Site (m+2) (k+1)) :
      Continuous (fun z ↦ jacobianRowSecondMoment i (v z) r c d) := by
    have hCenter :
        (fun z ↦ ∑ j : RowSupport r,
          jacobianRowCoefficients i (v z) r c j * conj (jacobianRowCoefficients i (v z) r d j)) =
        fun _ ↦ ∑ j : RowSupport r,
          jacobianRowCoefficients i (v 0) r c j * conj (jacobianRowCoefficients i (v 0) r d j) := by
      funext z
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [congrFun (hC r c j) z,congrFun (hC r d j) z]
    change Continuous (fun z ↦ (2 * ((((6 * ((m+2 : ℕ) : ℝ≥0) : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : ℂ) *
        (∑ j : RowSupport r, jacobianRowCoefficients i (v z) r c j *
          conj (jacobianRowCoefficients i (v z) r d j)) +
        jacobianRowMean i (v z) r c * conj (jacobianRowMean i (v z) r d))
    have hCenter' : Continuous (fun z ↦ ∑ j : RowSupport r,
      jacobianRowCoefficients i (v z) r c j * conj (jacobianRowCoefficients i (v z) r d j)) := by
      rw [hCenter]
      exact continuous_const
    exact (hCenter'.const_mul _).add ((hM r c).mul (Complex.continuous_conj.comp (hM r d)))
  have hJ (z : ℂ) : ringJacobianPrefactor m k z y =
      ENNReal.ofReal (determinantMoment (jacobianRowSecondMoment i (v z))).re :=
    expectedInvariantJacobian_eq_aligned_rowMoments b a z μ (pinnedProfileMass_pos x) rfl
  simp_rw [hJ]
  exact ENNReal.continuous_ofReal.comp
    (Complex.continuous_re.comp (continuous_determinantMoment_of_continuous_entries _ hA))

theorem continuousAt_ringProfileWeight_toReal_spectral (m k : ℕ) (hk : 3 ≤ k+1)
    (y : RingIncrements (k+1)) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ContinuousAt (fun w ↦ (ringProfileWeight m k w y).toReal) z := by
  have hEnergy : Continuous (fun w : ℂ ↦ periodicEnergy (‖w‖^2) y.val) := by
    unfold periodicEnergy localEnergy ratioEnergy
    fun_prop
  have hJ : ContinuousAt (fun w ↦ ringJacobianPrefactor m k w y) z :=
    (continuous_ringJacobianPrefactor_spectral m k y).continuousAt
  have hJac : ContinuousAt (fun w ↦ (ringJacobianPrefactor m k w y).toReal) z := by
    exact (ENNReal.continuousAt_toReal (ringJacobianPrefactor_pos_ne_top m k hk z hz y).2).tendsto.comp hJ
  simp_rw [ringProfileWeight,ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  exact ((Real.continuous_exp.comp (hEnergy.const_mul _)).continuousAt).mul hJac

theorem ringProfileWeight_toReal_pos (m k : ℕ) (hk : 3 ≤ k+1) (z : ℂ) (hz : ‖z‖ ≤ 1)
    (y : RingIncrements (k+1)) : 0 < (ringProfileWeight m k z y).toReal := by
  rw [ringProfileWeight_eq_gibbsWeight_jacobian m k hk z hz y,gibbsWeight,
    ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  exact Real.exp_pos _

theorem integrable_ringProfileWeight_toReal (m k : ℕ) (hk : 4 ≤ k+1) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    Integrable (fun y ↦ (ringProfileWeight m k z y).toReal) (pinnedIncrementMeasure k) := by
  have hM := ENNReal.measurable_toReal.comp (measurable_ringProfileWeight m k z)
  refine ⟨hM.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)).mpr ?_⟩
  have hFin (y : RingIncrements (k+1)) : ringProfileWeight m k z y ≠ ∞ := by
    rw [ringProfileWeight_eq_gibbsWeight_jacobian m k (by omega) z hz y,gibbsWeight]
    exact ENNReal.ofReal_ne_top
  simp_rw [ENNReal.ofReal_toReal (hFin _)]
  exact (ringProfileWeight_lintegral_ne_top m k hk z).lt_top

set_option maxHeartbeats 8500000 in
theorem rightEigenlineIncrementLaw_eq_normalizedPositiveDensity (m k : ℕ) (hk : 4 ≤ k+1)
    (z : ℂ) (hz : ‖z‖ ≤ 1) :
    let μ := pinnedIncrementMeasure k
    let f := fun y ↦ (ringProfileWeight m k z y).toReal
    rightEigenlineIncrementLaw m k hk z = normalizedPositiveDensityLaw μ f
      (ENNReal.measurable_toReal.comp (measurable_ringProfileWeight m k z))
      (integrable_ringProfileWeight_toReal m k hk z hz) (ringProfileWeight_toReal_pos m k (by omega) z hz) := by
  intro μ f
  let q := ‖z‖^2
  let H (y : RingIncrements (k+1)) := Real.log (ringJacobianPrefactor m k z y).toReal
  let G := gibbsWeight q ((m+2:ℕ):ℝ) H
  have hF : Measurable f := ENNReal.measurable_toReal.comp (measurable_ringProfileWeight m k z)
  have hP (y : RingIncrements (k+1)) : 0 < f y := ringProfileWeight_toReal_pos m k (by omega) z hz y
  have hI : Integrable f μ := integrable_ringProfileWeight_toReal m k hk z hz
  have hH : Measurable H := Real.measurable_log.comp
    (ENNReal.measurable_toReal.comp (measurable_ringJacobianPrefactor m k z))
  have hG (y : RingIncrements (k+1)) : ringProfileWeight m k z y = G y :=
    ringProfileWeight_eq_gibbsWeight_jacobian m k (by omega) z hz y
  have hFin : (∫⁻ y,G y ∂μ) ≠ ∞ := by
    simpa only [← hG] using ringProfileWeight_lintegral_ne_top m k hk z
  have he (y : RingIncrements (k+1)) : ENNReal.ofReal (f y) = G y := by
    unfold f
    rw [hG]
    exact ENNReal.ofReal_toReal ENNReal.ofReal_ne_top
  let Z := ∫ y, f y ∂μ
  have hZ : 0 < Z := integral_pos_of_measurable_pos μ hF hI hP
  let P := normalizedPositiveDensityLaw μ f hF hI hP
  rw [rightEigenlineIncrementLaw_eq_profile m k hk z hz,
    pointwisePinnedIncrementProbabilityLaw_eq_gibbs_of_weight_at_energy m k hk z hz q hH hG hFin]
  change FiniteMeasure.normalize (⟨μ.withDensity G, isFiniteMeasure_withDensity hFin⟩ :
    FiniteMeasure (RingIncrements (k+1))) = P
  apply normalize_eq_of_probability_smul (c := (ENNReal.ofReal Z)⁻¹)
  change μ.withDensity (fun y ↦ ENNReal.ofReal (f y/Z)) = (ENNReal.ofReal Z)⁻¹ • μ.withDensity G
  have hMeas : Measurable G := measurable_gibbsWeight _ _ hH
  rw [← withDensity_smul (μ := μ) _ hMeas]
  congr 1
  funext y
  rw [ENNReal.ofReal_div_of_pos hZ,he,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]

theorem continuous_pinnedProfilePartition_toReal_spectral (m k : ℕ) (hk : 4 ≤ k+1) :
    Continuous (fun z ↦ (pinnedProfilePartition (m+1) k z).toReal) := by
  let W := m+2
  let L := k+1
  let C := (((W*L:ℕ):ℝ≥0∞)⁻¹)*pinnedChartMassConstantWidth (m+1) k
  have hW : 0 < W := by dsimp [W]; omega
  have hL : 0 < L := Nat.succ_pos k
  have hN : ((W*L:ℕ):ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.mul_pos hW hL).ne'
  have hC : 0 < C.toReal := ENNReal.toReal_pos
    (mul_ne_zero (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
      (pinnedChartMassConstantWidth_ne_zero _ _))
    (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hN) (pinnedChartMassConstantWidth_ne_top _ _))
  have he (z : ℂ) : (pinnedProfilePartition (m+1) k z).toReal =
      (finiteRingDensity W L z).toReal/C.toReal := by
    have h := ringKacRiceDensity_eq_profilePartition (m+1) k (by omega) z
    rw [ringKacRiceDensity_eq_finiteRingDensity hW hk] at h
    have hs : (finiteRingDensity W L z).toReal =
        C.toReal*(pinnedProfilePartition (m+1) k z).toReal := by
      rw [← ENNReal.toReal_mul]
      exact congrArg ENNReal.toReal h
    rw [hs,mul_div_cancel_left₀ _ hC.ne']
  simp_rw [he]
  exact (continuous_finiteRingDensity_toReal hW hL).div_const _

theorem integral_ringProfileWeight_toReal_eq_partition_ratio (m k : ℕ) (hk : 4 ≤ k+1)
    (z : ℂ) (hz : ‖z‖ ≤ 1) :
    (∫ y, (ringProfileWeight m k z y).toReal ∂pinnedIncrementMeasure k) =
      (pinnedProfilePartition (m+1) k z).toReal/(profileSpectralWeight m k z).toReal := by
  let c := profileSpectralWeight m k z
  have hc : 0 < c.toReal := by
    unfold c profileSpectralWeight
    rw [ENNReal.toReal_ofReal (by positivity [Real.pi_pos])]
    positivity [Real.pi_pos]
  have hEq : pinnedProfilePartition (m+1) k z =
      c*(∫⁻ y,ringProfileWeight m k z y ∂pinnedIncrementMeasure k) := by
    unfold pinnedProfilePartition
    simp_rw [show ∀ x : Fin k → ℝ, logProfileWeightWidth (m+1) k (z,x) = logProfileWeight m k (z,x) from
      fun _ ↦ rfl,logProfileWeight_eq_ringProfileWeight]
    change (∫⁻ x : Fin k → ℝ, c * (ringProfileWeight m k z ∘ pinnedIncrementEquiv k) x) = _
    rw [lintegral_const_mul _ ((measurable_ringProfileWeight m k z).comp (pinnedIncrementEquiv k).continuous.measurable),
      lintegral_pinnedIncrementMeasure (measurable_ringProfileWeight m k z)]
    rfl
  have hF (y : RingIncrements (k+1)) : ∞ ≠ ringProfileWeight m k z y := by
    rw [ringProfileWeight_eq_gibbsWeight_jacobian m k (by omega) z hz y,gibbsWeight]
    exact ENNReal.ofReal_ne_top.symm
  have hI := ofReal_integral_eq_lintegral_ofReal (integrable_ringProfileWeight_toReal m k hk z hz)
    (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)
  simp_rw [ENNReal.ofReal_toReal (hF _).symm] at hI
  rw [hEq,← hI,ENNReal.toReal_mul,ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg),
    mul_div_cancel_left₀ _ hc.ne']

theorem continuousOn_integral_ringProfileWeight_toReal_spectral (m k : ℕ) (hk : 4 ≤ k+1) :
    ContinuousOn (fun z ↦ ∫ y, (ringProfileWeight m k z y).toReal ∂pinnedIncrementMeasure k)
      {z : ℂ | ‖z‖ ≤ 1} := by
  let D (z : ℂ) := ((((m+2:ℕ):ℝ)/Real.pi*Real.exp (-‖z‖^2))^((m+2)*(k+1)))
  have hDpos (z : ℂ) : 0 < D z := by dsimp [D]; positivity [Real.pi_pos]
  have he (z : ℂ) : (profileSpectralWeight m k z).toReal = D z :=
    ENNReal.toReal_ofReal (hDpos z).le
  have hc : Continuous D := by dsimp [D]; fun_prop
  have hD : Continuous (fun z ↦ (profileSpectralWeight m k z).toReal) := by
    simp_rw [he]
    exact hc
  have hD₀ (z : ℂ) : (profileSpectralWeight m k z).toReal ≠ 0 := by rw [he]; exact (hDpos z).ne'
  have h := (continuous_pinnedProfilePartition_toReal_spectral m k hk).div hD hD₀
  exact h.continuousOn.congr fun z hz ↦ integral_ringProfileWeight_toReal_eq_partition_ratio m k hk z hz

set_option maxHeartbeats 7300000 in
theorem tendsto_tvDist_rightEigenlineIncrementLaw_spectral_sequence
    (m k : ℕ) (hk : 4 ≤ k+1)
    (z : ℕ → ℂ) (z₀ : ℂ) (hz : ∀ n, ‖z n‖ ≤ 1) (hz₀ : ‖z₀‖ ≤ 1)
    (h : Tendsto z atTop (𝓝 z₀)) :
    Tendsto (fun n ↦ tvDist (rightEigenlineIncrementLaw m k hk (z n) : Measure (RingIncrements (k+1)))
      (rightEigenlineIncrementLaw m k hk z₀ : Measure (RingIncrements (k+1)))) atTop (𝓝 0) := by
  let μ := pinnedIncrementMeasure k
  let f (w : ℂ) (y : RingIncrements (k+1)) := (ringProfileWeight m k w y).toReal
  have hF (w : ℂ) : Measurable (f w) := ENNReal.measurable_toReal.comp (measurable_ringProfileWeight m k w)
  have hI (w : ℂ) (hw : ‖w‖ ≤ 1) : Integrable (f w) μ :=
    integrable_ringProfileWeight_toReal m k hk w hw
  have hP (w : ℂ) (hw : ‖w‖ ≤ 1) (y : RingIncrements (k+1)) : 0 < f w y :=
    ringProfileWeight_toReal_pos m k (by omega) w hw y
  have hWithin : Tendsto z atTop (𝓝[{w : ℂ | ‖w‖ ≤ 1}] z₀) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within z h (Eventually.of_forall hz)
  have hMass := ((continuousOn_integral_ringProfileWeight_toReal_spectral m k hk) z₀ hz₀).tendsto.comp hWithin
  have hT := tendsto_tvDist_normalizedPositiveDensityLaw_of_integral_tendsto μ
    (fun n ↦ f (z n)) (f z₀) (fun n ↦ hF (z n)) (hF z₀)
    (fun n ↦ hI (z n) (hz n)) (hI z₀ hz₀) (fun n ↦ hP (z n) (hz n)) (hP z₀ hz₀) hMass
    (fun y ↦ (continuousAt_ringProfileWeight_toReal_spectral m k (by omega) y z₀ hz₀).tendsto.comp h)
  refine hT.congr fun n ↦ ?_
  rw [rightEigenlineIncrementLaw_eq_normalizedPositiveDensity m k hk (z n) (hz n),
    rightEigenlineIncrementLaw_eq_normalizedPositiveDensity m k hk z₀ hz₀]

theorem exists_rightEigenlineIncrementLaw_spectral_tv_bound
    (m k : ℕ) (hk : 4 ≤ k+1) (z₀ : ℂ) (hz₀ : ‖z₀‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ d > 0, ∀ z : ℂ, ‖z‖ ≤ 1 → dist z z₀ ≤ d →
      tvDist (rightEigenlineIncrementLaw m k hk z : Measure (RingIncrements (k+1)))
        (rightEigenlineIncrementLaw m k hk z₀ : Measure (RingIncrements (k+1))) ≤ ε := by
  let S := {z : ℂ // ‖z‖ ≤ 1}
  let s₀ : S := ⟨z₀,hz₀⟩
  let f (s : S) := tvDist (rightEigenlineIncrementLaw m k hk s.val : Measure (RingIncrements (k+1)))
    (rightEigenlineIncrementLaw m k hk z₀ : Measure (RingIncrements (k+1)))
  have h : Tendsto f (𝓝 s₀) (𝓝 0) := by
    apply tendsto_nhds_iff_seq_tendsto.mpr
    intro s hs
    exact tendsto_tvDist_rightEigenlineIncrementLaw_spectral_sequence m k hk
      (fun n ↦ (s n).val) z₀ (fun n ↦ (s n).property) hz₀
      (continuous_subtype_val.continuousAt.tendsto.comp hs)
  have hE : {s : S | f s < ε} ∈ 𝓝 s₀ := h.eventually (Iio_mem_nhds hε)
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hE
  refine ⟨δ/2,half_pos hδ,fun z hz hD ↦ ?_⟩
  let s : S := ⟨z,hz⟩
  have hs : s ∈ ball s₀ δ := by
    change dist z z₀ < δ
    exact hD.trans_lt (half_lt_self hδ)
  exact (hball hs).le

end NHBandPoisson
