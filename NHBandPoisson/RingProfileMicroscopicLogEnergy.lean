module

public import NHBandPoisson.CriticalRingMicroscopicSpatialEnergy
public import NHBandPoisson.CriticalRingWindowMassIncrements
public import NHBandPoisson.CompactRandomTestConvergence

/-! The microscopic spatial log energy is read directly from the
finite continuous mass profile at the lattice sites. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology

namespace NHBandPoisson

local notation "Path" => C(unitInterval, ℝ)

def ringProfileSpatialLogEnergy (k : ℕ) (W : ℝ) (w f : Path) : ℝ :=
  ringScaledLogEdgeWeightedAverage W (fun j : Fin (k+1) ↦ w (quadraticRingSiteTime j)) (fun z ↦ z^2)
    (fun j ↦ f (quadraticRingSiteTime j))

theorem measurable_ringProfileSpatialLogEnergy (k : ℕ) (W : ℝ)
    {w : Path → Path} (hw : Measurable w) :
    Measurable (fun f ↦ ringProfileSpatialLogEnergy k W (w f) f) := by
  let G (f : Path) (j : Fin (k+1)) := f (quadraticRingSiteTime j)
  have hG : Measurable G := measurable_pi_iff.mpr fun j ↦ ContinuousMap.measurable_eval _
  unfold ringProfileSpatialLogEnergy ringScaledLogEdgeWeightedAverage
  refine (Finset.measurable_sum _ (fun j _ ↦ ?_)).const_mul _
  exact ((ContinuousMap.measurable_eval _).comp hw).mul
    (((measurable_ringScaledLogMassEdge W j).comp hG).pow_const 2)

theorem ringProfileSpatialLogEnergy_one_nonneg (k : ℕ) (W : ℝ) (f : Path) :
    0 ≤ ringProfileSpatialLogEnergy k W 1 f := by
  unfold ringProfileSpatialLogEnergy ringScaledLogEdgeWeightedAverage
  simp only [ContinuousMap.one_apply,one_mul]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem abs_ringProfileSpatialLogEnergy_sub_le (k : ℕ) (W : ℝ) (w v f : Path) :
    |ringProfileSpatialLogEnergy k W w f-ringProfileSpatialLogEnergy k W v f| ≤
      ‖w-v‖*ringProfileSpatialLogEnergy k W 1 f := by
  let L := k+1
  let E (j : Fin L) := (ringScaledLogMassEdge W j (fun i ↦ f (quadraticRingSiteTime i)))^2
  let e (j : Fin L) := (w-v) (quadraticRingSiteTime j)
  have hInv : 0 ≤ ((L:ℝ)⁻¹) := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hEq : ringProfileSpatialLogEnergy k W w f-ringProfileSpatialLogEnergy k W v f =
      ((L:ℝ)⁻¹)*(∑ j, e j*E j) := by
    unfold ringProfileSpatialLogEnergy ringScaledLogEdgeWeightedAverage
    rw [← mul_sub,← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    exact (sub_mul _ _ _).symm
  rw [hEq,abs_mul,abs_of_nonneg hInv]
  calc
    _ ≤ ((L:ℝ)⁻¹)*(∑ j : Fin L, |e j*E j|) :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hInv
    _ ≤ ((L:ℝ)⁻¹)*(∑ j : Fin L, ‖w-v‖*E j) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) hInv
      rw [abs_mul,abs_of_nonneg (show 0 ≤ E j from sq_nonneg _)]
      have h : |e j| ≤ ‖w-v‖ := by simpa only [Real.norm_eq_abs] using (w-v).norm_coe_le_norm (quadraticRingSiteTime j)
      exact mul_le_mul_of_nonneg_right h (show 0 ≤ E j from sq_nonneg _)
    _ = _ := by
      rw [← Finset.mul_sum]
      unfold ringProfileSpatialLogEnergy ringScaledLogEdgeWeightedAverage
      simp only [ContinuousMap.one_apply,one_mul]
      change ((L:ℝ)⁻¹)*(‖w-v‖*(∑ j, E j)) = ‖w-v‖*(((L:ℝ)⁻¹)*(∑ j, E j))
      ring

theorem unitIntervalPathMean_one_eq_one : unitIntervalPathMean (1:Path) = 1 := by
  rw [unitIntervalPathMean_eq_integral]
  simp

theorem abs_unitIntervalPathMean_sub_le (f g : Path) :
    |unitIntervalPathMean f-unitIntervalPathMean g| ≤ ‖f-g‖ := by
  rw [← map_sub,← Real.norm_eq_abs]
  have h := norm_unitIntervalPathProductIntegral_le (f-g) (1:Path)
  simpa only [unitIntervalPathMean,unitIntervalWeightedPathIntegralCLM_apply,norm_one,one_mul] using h

set_option maxHeartbeats 10500000 in
theorem tendsto_measureReal_spatialLogEnergy_profile_sub_limit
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
    (left : ℕ → Bool) (v : Path) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦
      let P := (ringWindowScaledMassProbability (W := m n+2) (k n) (left n) (U n) : Measure Path)
      P.real {f | ε < |ringProfileSpatialLogEnergy (k n) ((m n+2:ℕ):ℝ) v f-
        nearOriginRingMicroscopicVariance*unitIntervalPathMean v|}) atTop (𝓝 0) := by
  let L (n : ℕ) := k n+1
  let W (n : ℕ) : ℝ := (m n+2:ℕ)
  let σ := nearOriginRingMicroscopicVariance
  let P (n : ℕ) := (ringWindowPhysicalBlockMassProbability (m n+2) (L n) (left n) (U n) :
    Measure (Fin (L n) → ℝ))
  let _ : ∀ n, IsProbabilityMeasure (P n) := fun n ↦ inferInstanceAs
    (IsProbabilityMeasure (ringWindowPhysicalBlockMassProbability (m n+2) (L n) (left n) (U n) :
      Measure (Fin (L n) → ℝ)))
  let w (n : ℕ) (j : Fin (L n)) := v (quadraticRingSiteTime j)
  let E (n : ℕ) := ringScaledLogEdgeWeightedAverage (W n) (w n) (fun z ↦ z^2)
  let F (n : ℕ) (x : Fin (L n) → ℝ) := E n x-σ*unitIntervalPathMean v
  have hB (z : ℝ) : |z^2| ≤ 1*(1+|z|^2) := by
    rw [abs_of_nonneg (sq_nonneg _),sq_abs,one_mul]
    linarith
  have hC : Continuous (fun z : ℝ ↦ z^2) := continuous_id.fun_pow 2
  have hw (n : ℕ) (j : Fin (L n)) : |w n j| ≤ ‖v‖ := by
    simpa only [Real.norm_eq_abs] using v.norm_coe_le_norm (quadraticRingSiteTime j)
  have hI₀ := (eventually_integrable_and_tendsto_sq_ringWindowWeightedLogEdge_polynomialGrowth
    m k hk hK hWidth hA₀ hA hLower hUpper r hr hr' hRadius U hU hSub hCount left
    hC 2 zero_le_one hB w (norm_nonneg _) hw).1
  have hM (n : ℕ) : Measurable (E n) :=
    measurable_ringScaledLogEdgeWeightedAverage _ _ (continuous_id.fun_pow 2).measurable
  have hI : ∀ᶠ n in atTop, Integrable (fun x ↦ (F n x)^2) (P n) := by
    filter_upwards [hI₀] with n hn
    exact integrable_sq_sub_const_of_integrable_sq_sub_const (hM n) hn
  have hMean : (∫ z, z^2 ∂(centeredGaussianProbability σ.toNNReal : Measure ℝ)) = σ := by
    change (∫ z, z^2 ∂gaussianReal 0 σ.toNNReal) = σ
    rw [integral_sq_gaussianReal_zero,Real.coe_toNNReal _ nearOriginRingMicroscopicVariance_pos.le]
  have hLim := tendsto_integral_sq_ringWindowSpatialLogEdge_sub_product
    m k hk hK hWidth hA₀ hA hLower hUpper r hr hr' hRadius U hU hSub hCount left v
    hC 2 zero_le_one hB
  simp only [hMean,σ] at hLim
  have hT : Tendsto (fun n ↦ ∫ x, (F n x)^2 ∂P n) atTop (𝓝 0) := hLim
  have hProb := tendsto_measureReal_abs_gt_of_tendsto_integral_sq P F hI hT hε
  refine hProb.congr' ?_
  filter_upwards [hCount] with n hn
  let G (f : Path) (j : Fin (L n)) := f (quadraticRingSiteTime j)
  let Q := (ringWindowScaledMassProbability (W := m n+2) (k n) (left n) (U n) : Measure Path)
  have hG : Measurable G := measurable_pi_iff.mpr fun j ↦ ContinuousMap.measurable_eval _
  have hS : MeasurableSet {x | ε < |F n x|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp ((hM n).sub_const _))
  have hMap : Q.map G = P n := congrArg ProbabilityMeasure.toMeasure
    (ringWindowScaledMassProbability_map_siteEval_eq_physical (m n) (k n) (hk n) (left n) (hU n)
      (fun z hz ↦ (hSub n z hz).trans (hr' n)) hn)
  change (P n).real {x | ε < |F n x|} = _
  rw [← hMap,map_measureReal_apply hG hS]
  rfl

end NHBandPoisson
