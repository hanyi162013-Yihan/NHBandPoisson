module

public import NHBandPoisson.RingProfileSpatialGaussianTests

/-! The empirical tests converge in probability even when the scaling
profile is sampled from the same eigenvector. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace NHBandPoisson

local notation "Path" => C(unitInterval, ℝ)

set_option maxHeartbeats 11500000 in
theorem tendsto_measureReal_profileSpatialMassLinearizationTest_sub_gaussian
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A₀ A : ℝ} (hA₀ : 0 < A₀)
    (hLower : ∀ᶠ n in atTop, A₀ ≤ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ))
    (hUpper : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hRadius : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(r n)^2) atTop (𝓝 0))
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hSub : ∀ n, ∀ z ∈ U n, ‖z‖ ≤ r n)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    (left : ℕ → Bool) {H : unitInterval × ℝ → ℝ} (hH : Continuous H)
    {B : ℝ} (hB : ∀ p, |H p| ≤ B) (w : Path) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦
      let P := (ringWindowScaledMassProbability (W := m n+2) (k n) (left n) (U n) : Measure Path)
      P.real {f | ε < |ringProfileSpatialMassLinearizationTest (k n) ((m n+2:ℕ):ℝ) H w f-
        ringSpatialGaussianMassLimit hH hB w|}) atTop (𝓝 0) := by
  let G := ringSpatialMassTest H w
  let b := ringSpatialGaussianMassLimit hH hB w
  let W (n : ℕ) : ℝ := (m n+2:ℕ)
  let L (n : ℕ) := k n+1
  let P (n : ℕ) := (ringWindowPhysicalBlockMassProbability (m n+2) (L n) (left n) (U n) :
    Measure (Fin (L n) → ℝ))
  let _ : ∀ n, IsProbabilityMeasure (P n) := fun n ↦ inferInstanceAs
    (IsProbabilityMeasure (ringWindowPhysicalBlockMassProbability (m n+2) (L n) (left n) (U n) :
      Measure (Fin (L n) → ℝ)))
  let X (n : ℕ) (x : Fin (L n) → ℝ) := ringSpatialLogEdgeAverage (W n) G x-b
  have hG : Continuous G := continuous_ringSpatialMassTest hH w
  have hX (n : ℕ) : Measurable (X n) := (measurable_ringSpatialLogEdgeAverage _ hG.measurable).sub_const _
  have hT : Tendsto (fun n ↦ ∫ x, (X n x)^2 ∂P n) atTop (𝓝 0) :=
    tendsto_integral_sq_ringWindowSpatialLogEdge_sub_gaussianTest
      m k hk hK hWidth hA₀ hLower hUpper r hr hRadius U hU hSub hCount left hG (fun _ ↦ hB _)
  have hb : |b| ≤ B := by
    unfold b ringSpatialGaussianMassLimit
    rw [unitIntervalPathMean_eq_integral]
    exact abs_integral_le_bound_of_forall_abs_le unitIntervalUniformReal (fun t ↦
      abs_integral_le_bound_of_forall_abs_le (gaussianReal 0 nearOriginRingMicroscopicVariance.toNNReal)
        (fun _ ↦ hB _))
  have hI (n : ℕ) : Integrable (fun x ↦ (X n x)^2) (P n) := by
    refine integrable_of_measurable_abs_le (M := (2*B)^2) ((hX n).pow_const 2) fun x ↦ ?_
    rw [abs_of_nonneg (sq_nonneg _),← sq_abs (X n x)]
    have hAvg : |ringSpatialLogEdgeAverage (W n) G x| ≤ B := by
      simpa only [ringSpatialLogEdgeAverage,one_mul] using abs_finWeightedAverage_le
        (Nat.succ_pos (k n)) (fun _ ↦ 1)
        (fun j ↦ G (quadraticRingSiteTime j,ringScaledLogMassEdge (W n) j x))
        zero_le_one (fun _ ↦ by rw [abs_one]) (fun _ ↦ hB _)
    have hLe : |X n x| ≤ 2*B := (abs_sub _ _).trans ((add_le_add hAvg hb).trans_eq (by ring))
    exact pow_le_pow_left₀ (abs_nonneg _) hLe 2
  have hProb := tendsto_measureReal_abs_gt_of_tendsto_integral_sq P X (Eventually.of_forall hI) hT hε
  refine hProb.congr' ?_
  filter_upwards [hCount] with n hn
  let V (f : Path) (j : Fin (L n)) := f (quadraticRingSiteTime j)
  let Q := (ringWindowScaledMassProbability (W := m n+2) (k n) (left n) (U n) : Measure Path)
  have hV : Measurable V := Measurable.of_eval fun j ↦ ContinuousMap.measurable_eval _
  have hSet : MeasurableSet {x | ε < |X n x|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (hX n))
  have hMap : Q.map V = P n := congrArg ProbabilityMeasure.toMeasure
    (ringWindowScaledMassProbability_map_siteEval_eq_physical (m n) (k n) (hk n) (left n) (hU n)
      (fun z hz ↦ (hSub n z hz).trans (hr' n)) hn)
  change (P n).real {x | ε < |X n x|} = _
  rw [← hMap,map_measureReal_apply hV hSet]
  rfl

set_option maxHeartbeats 12500000 in
theorem tendsto_measureReal_profileSpatialMassLinearizationTest_random_sub_gaussian
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A₀ A : ℝ} (hA₀ : 0 < A₀) (hA : 0 < A)
    (hLower : ∀ᶠ n in atTop, A₀ ≤ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ))
    (hUpper : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hRadius : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(r n)^2) atTop (𝓝 0))
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hSub : ∀ n, ∀ z ∈ U n, ‖z‖ ≤ r n)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    (left : ℕ → Bool) {Q : ProbabilityMeasure Path}
    (hQ : Tendsto (fun n ↦ ringWindowScaledMassProbability (W := m n+2) (k n) (left n) (U n))
      atTop (𝓝 Q)) {H : unitInterval × ℝ → ℝ} {K : ℝ≥0} (hH : LipschitzWith K H)
    {B : ℝ} (hB : ∀ p, |H p| ≤ B) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦
      let P := (ringWindowScaledMassProbability (W := m n+2) (k n) (left n) (U n) : Measure Path)
      P.real {f | ε < |ringProfileSpatialMassLinearizationTest (k n) ((m n+2:ℕ):ℝ) H f f-
        ringSpatialGaussianMassLimit hH.continuous hB f|}) atTop (𝓝 0) := by
  let μ (n : ℕ) := ringWindowScaledMassProbability (W := m n+2) (k n) (left n) (U n)
  let P (n : ℕ) := (μ n : Measure Path)
  let _ : ∀ n, IsProbabilityMeasure (P n) := fun n ↦ inferInstanceAs (IsProbabilityMeasure (μ n : Measure Path))
  let W (n : ℕ) : ℝ := (m n+2:ℕ)
  let σ := nearOriginRingMicroscopicVariance
  let E (n : ℕ) (f : Path) := ringProfileSpatialLogEnergy (k n) (W n) 1 f
  let D (n : ℕ) (f w : Path) :=
    ringProfileSpatialMassLinearizationTest (k n) (W n) H w f-ringSpatialGaussianMassLimit hH.continuous hB w
  let V (n : ℕ) : Set Path := {f | E n f ≤ σ+1}
  let C := (K:ℝ)*(3+2*σ)
  have hσ : 0 ≤ σ := nearOriginRingMicroscopicVariance_pos.le
  have hC : 0 ≤ C := mul_nonneg K.coe_nonneg (by positivity)
  have hGood : Tendsto (fun n ↦ (P n).real (V n)ᶜ) atTop (𝓝 0) := by
    have h := tendsto_measureReal_spatialLogEnergy_profile_sub_limit
      m k hk hK hWidth hA₀ hA hLower hUpper r hr hr' hRadius U hU hSub hCount left 1 zero_lt_one
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono ?_) h
    intro f hf
    have hN := lt_of_not_ge (show ¬ E n f ≤ σ+1 from hf)
    have hOne : 1 < E n f-σ := by linarith only [hN]
    change 1 < |E n f-σ*unitIntervalPathMean 1|
    rw [unitIntervalPathMean_one_eq_one,mul_one]
    exact hOne.trans_le (le_abs_self _)
  have hLip (n : ℕ) (f : Path) (hf : f ∈ V n) (w v : Path) : |D n f w-D n f v| ≤ C*dist w v := by
    let E' := ringProfileSpatialMassLinearizationTest (k n) (W n) H
    let A' := ringSpatialGaussianMassLimit hH.continuous hB
    have hEq : D n f w-D n f v = (E' w f-E' v f)-(A' w-A' v) := by dsimp [D,E',A']; ring
    rw [hEq,dist_eq_norm]
    refine (abs_sub _ _).trans ((add_le_add
      (abs_ringProfileSpatialMassLinearizationTest_sub_le (k n) (W n) hH w v f)
      (abs_ringSpatialGaussianMassLimit_sub_le hH hB w v)).trans ?_)
    change E n f ≤ σ+1 at hf
    have h := mul_le_mul_of_nonneg_left hf (mul_nonneg K.coe_nonneg (norm_nonneg (w-v)))
    dsimp [C]
    change ((K:ℝ)*‖w-v‖)*(1+E n f)+((K:ℝ)*‖w-v‖)*(1+σ) ≤ (K:ℝ)*(3+2*σ)*‖w-v‖
    nlinarith only [h]
  have hCompact : IsCompact (closure (range μ)) := hQ.isCompact_insert_range.of_isClosed_subset isClosed_closure
    (closure_minimal (subset_insert _ _) hQ.isCompact_insert_range.isClosed)
  have hTight := isTightMeasureSet_of_isCompact_closure hCompact
  have hPathTight (η : ℝ) (hη : 0 < η) :
      ∃ K : Set Path, IsCompact K ∧ ∀ᶠ n in atTop, (P n).real {f | f ∉ K} ≤ η := by
    obtain ⟨K',hK',hOut⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hTight
      (ENNReal.ofReal η) (ENNReal.ofReal_pos.mpr hη)
    refine ⟨K',hK',Eventually.of_forall fun n ↦ ?_⟩
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hOut _ ⟨μ n,mem_range_self n,rfl⟩)).trans_eq
      (ENNReal.toReal_ofReal hη.le)
  exact tendsto_measureReal_randomTest_abs_gt_of_compact P D (fun _ ↦ id) V hC hLip hGood hPathTight
    (fun v _ hv ↦ tendsto_measureReal_profileSpatialMassLinearizationTest_sub_gaussian
      m k hk hK hWidth hA₀ hLower hUpper r hr hr' hRadius U hU hSub hCount left hH.continuous hB v hv) hε

end NHBandPoisson
