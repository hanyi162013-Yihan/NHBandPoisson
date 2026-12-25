module

public import NHBandPoisson.DyadicBrownianQuadraticVariation

/-! The independent Brownian increments on each dyadic grid rule
out a bounded sequence of increments divided by the square-root mesh. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal ENNReal

namespace NHBandPoisson

open PlanarPoissonSample

private theorem gaussianReal_Icc_neg_lt_one {v : ℝ≥0} (hv : v ≠ 0) (b : ℝ) :
    gaussianReal 0 v (Icc (-b) b) < 1 := by
  let S := Icc (-b) b
  let T := Ioo (b+1) (b+2)
  have hT : gaussianReal 0 v T ≠ 0 := by
    intro h
    have he := gaussianReal_absolutelyContinuous' 0 hv h
    rw [show T = Ioo (b+1) (b+2) from rfl, Real.volume_Ioo] at he
    exact (ne_of_gt (ENNReal.ofReal_pos.mpr (by linarith))) he
  have hSub : T ⊆ Sᶜ := by
    intro x hx hx'
    have hx₁ : b+1 < x := hx.1
    have hx₂ : x ≤ b := hx'.2
    linarith
  have hPos : 0 < gaussianReal 0 v Sᶜ := (pos_of_ne_zero hT).trans_le (measure_mono hSub)
  rw [measure_compl measurableSet_Icc (measure_ne_top _ _),measure_univ] at hPos
  exact lt_of_not_ge fun h ↦ hPos.ne' (tsub_eq_zero_of_le h)

theorem measure_switchBrownian_all_dyadicIncrements_le (m : ℕ) (b : ℝ) :
    (poissonSwitchBrownianPathLaw : Measure C(unitInterval, ℝ))
      {f | ∀ i : Fin (2^m), |unitDyadicPathIncrements m f i| ≤ b*Real.sqrt (((2:ℝ)^m)⁻¹)} =
      (gaussianReal 0 poissonSwitchVarianceRate.toNNReal (Icc (-b) b))^(2^m) := by
  let N := 2^m
  let d := ((2:ℝ)^m)⁻¹
  let c := Real.sqrt d
  let v : ℝ≥0 := (poissonSwitchVarianceRate / (N:ℝ)).toNNReal
  let V := poissonSwitchVarianceRate.toNNReal
  have hd : 0 < d := by dsimp [d]; positivity
  have hc : 0 < c := Real.sqrt_pos.mpr hd
  let S := Icc (-(b*c)) (b*c)
  have hS : MeasurableSet S := measurableSet_Icc
  have hMap : (gaussianReal 0 V).map (fun x : ℝ ↦ c*x) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul, mul_zero]
    congr 1
    apply Subtype.ext
    change c^2*(V:ℝ) = (v:ℝ)
    rw [show c^2 = d from Real.sq_sqrt hd.le,Real.coe_toNNReal _ poissonSwitchVarianceRate_nonneg,
      Real.coe_toNNReal _ (div_nonneg poissonSwitchVarianceRate_nonneg (by positivity))]
    simp only [N,d,Nat.cast_pow,Nat.cast_ofNat,div_eq_mul_inv,mul_comm]
  have hPre : (fun x : ℝ ↦ c*x) ⁻¹' S = Icc (-b) b := by
    ext x
    change -(b*c) ≤ c*x ∧ c*x ≤ b*c ↔ -b ≤ x ∧ x ≤ b
    rw [mul_comm c x,← neg_mul, mul_le_mul_iff_left₀ hc, mul_le_mul_iff_left₀ hc]
  have hGs : gaussianReal 0 v S = gaussianReal 0 V (Icc (-b) b) := by
    have hM : Measurable (fun x : ℝ ↦ c*x) := (continuous_const.mul continuous_id).measurable
    rw [← hMap,Measure.map_apply hM hS,hPre]
  let G := Set.pi (univ : Set (Fin N)) (fun _ : Fin N ↦ S)
  have hG : MeasurableSet G := MeasurableSet.univ_pi (fun _ ↦ hS)
  have hE : unitDyadicPathIncrements m ⁻¹' G =
      {f | ∀ i : Fin (2^m), |unitDyadicPathIncrements m f i| ≤ b*Real.sqrt (((2:ℝ)^m)⁻¹)} := by
    ext f
    simp only [G,S,d,c,N,mem_preimage,Set.mem_pi,mem_univ,true_implies,mem_Icc,mem_ofPred_eq,abs_le]
  rw [← hE,← Measure.map_apply (continuous_unitDyadicPathIncrements m).measurable hG,
    poissonSwitchBrownianPathLaw_map_unitDyadicPathIncrements]
  change (Measure.pi (fun _ : Fin N ↦ gaussianReal 0 v)) (Set.pi univ (fun _ ↦ S)) = _
  rw [Measure.pi_pi]
  simp only [hGs,Finset.prod_const,Finset.card_univ,Fintype.card_fin,V,N]

theorem ae_unbounded_switchBrownian_dyadicIncrements_over_sqrt_mesh :
    ∀ᵐ f ∂(poissonSwitchBrownianPathLaw : Measure C(unitInterval, ℝ)),
      ∀ b : ℝ, ∃ (m : ℕ) (i : Fin (2^m)),
        b*Real.sqrt (((2:ℝ)^m)⁻¹) < |unitDyadicPathIncrements m f i| := by
  let μ := (poissonSwitchBrownianPathLaw : Measure C(unitInterval, ℝ))
  have hNat (b : ℕ) : ∀ᵐ f ∂μ, ∃ (m : ℕ) (i : Fin (2^m)),
      (b:ℝ)*Real.sqrt (((2:ℝ)^m)⁻¹) < |unitDyadicPathIncrements m f i| := by
    let S (m : ℕ) := {f : C(unitInterval, ℝ) | ∀ i : Fin (2^m),
      |unitDyadicPathIncrements m f i| ≤ (b:ℝ)*Real.sqrt (((2:ℝ)^m)⁻¹)}
    let p := gaussianReal 0 poissonSwitchVarianceRate.toNNReal (Icc (-(b:ℝ)) b)
    have hp : p < 1 := gaussianReal_Icc_neg_lt_one
      ((Real.toNNReal_pos.mpr poissonSwitchVarianceRate_pos).ne') _
    have hT : Tendsto (fun m : ℕ ↦ μ (S m)) atTop (𝓝 0) := by
      refine ((ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hp).comp
        (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ)<2))).congr ?_
      exact fun m ↦ (measure_switchBrownian_all_dyadicIncrements_le m (b:ℝ)).symm
    have hZero : μ (⋂ m, S m) = 0 := nonpos_iff_eq_zero.mp
      (ge_of_tendsto hT (Eventually.of_forall fun m ↦ measure_mono (iInter_subset S m)))
    rw [ae_iff]
    apply le_antisymm _ zero_le
    refine (measure_mono ?_).trans_eq hZero
    intro f hf
    simp only [mem_ofPred_eq, not_exists, not_lt] at hf
    exact mem_iInter.mpr hf
  filter_upwards [ae_all_iff.mpr hNat] with f hf
  intro b
  obtain ⟨n,hn⟩ := exists_nat_gt b
  obtain ⟨m,i,hi⟩ := hf n
  exact ⟨m,i,(mul_le_mul_of_nonneg_right hn.le (Real.sqrt_nonneg _)).trans_lt hi⟩

private theorem unitDyadicPathIncrements_bridge_sub (m : ℕ) (f : C(unitInterval, ℝ))
    (i : Fin (2^m)) : unitDyadicPathIncrements m f i =
      unitDyadicPathIncrements m (unitIntervalBridge f) i + ((2:ℝ)^m)⁻¹*f 1 := by
  unfold unitDyadicPathIncrements
  simp only [unitIntervalBridge_apply]
  have h := unitDyadicGrid_adjacent_sub m i
  push_cast at h
  rw [show (unitDyadicGrid m i.succ:ℝ) = unitDyadicGrid m i.castSucc + ((2:ℝ)^m)⁻¹ by linarith only [h]]
  ring

private theorem measurableSet_unbounded_dyadicIncrements_over_sqrt_mesh :
    MeasurableSet {f : C(unitInterval, ℝ) | ∀ b : ℕ, ∃ (m : ℕ) (i : Fin (2^m)),
        (b:ℝ)*Real.sqrt (((2:ℝ)^m)⁻¹) < |unitDyadicPathIncrements m f i|} := by
  simp only [Set.ofPred_forall,Set.ofPred_exists]
  exact MeasurableSet.iInter fun b ↦ MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun i ↦
    measurableSet_lt measurable_const
      (((continuous_apply i).comp (continuous_unitDyadicPathIncrements m)).abs.measurable)

theorem ae_unbounded_switchBridge_dyadicIncrements_over_sqrt_mesh :
    ∀ᵐ f ∂(poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)),
      ∀ b : ℝ, ∃ (m : ℕ) (i : Fin (2^m)),
        b*Real.sqrt (((2:ℝ)^m)⁻¹) < |unitDyadicPathIncrements m f i| := by
  have hNat : ∀ᵐ f ∂(poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)),
      ∀ b : ℕ, ∃ (m : ℕ) (i : Fin (2^m)),
        (b:ℝ)*Real.sqrt (((2:ℝ)^m)⁻¹) < |unitDyadicPathIncrements m f i| := by
    unfold poissonSwitchBrownianBridgePathLaw
    rw [ProbabilityMeasure.toMeasure_map]
    apply (ae_map_iff continuous_unitIntervalBridge.measurable.aemeasurable
      measurableSet_unbounded_dyadicIncrements_over_sqrt_mesh).mpr
    filter_upwards [ae_unbounded_switchBrownian_dyadicIncrements_over_sqrt_mesh] with f hf
    intro b
    obtain ⟨m,i,hi⟩ := hf ((b:ℝ)+|f 1|)
    let d := ((2:ℝ)^m)⁻¹
    have hd : 0 ≤ d := by dsimp [d]; positivity
    have hd' : d ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
    have hs : d ≤ Real.sqrt d := by
      calc
        d = Real.sqrt d * Real.sqrt d := (Real.mul_self_sqrt hd).symm
        _ ≤ Real.sqrt d :=
          mul_le_of_le_one_left (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr hd')
    refine ⟨m,i,?_⟩
    rw [unitDyadicPathIncrements_bridge_sub m f i] at hi
    have hAbs := abs_add_le (unitDyadicPathIncrements m (unitIntervalBridge f) i) (d*f 1)
    rw [abs_mul,abs_of_nonneg hd] at hAbs
    have hD := mul_le_mul_of_nonneg_right hs (abs_nonneg (f 1))
    change ((b:ℝ)+|f 1|)*Real.sqrt d <
      |unitDyadicPathIncrements m (unitIntervalBridge f) i+d*f 1| at hi
    change (b:ℝ)*Real.sqrt d < |unitDyadicPathIncrements m (unitIntervalBridge f) i|
    nlinarith only [hi,hAbs,hD]
  filter_upwards [hNat] with f hf
  intro b
  obtain ⟨n,hn⟩ := exists_nat_gt b
  obtain ⟨m,i,hi⟩ := hf n
  exact ⟨m,i,(mul_le_mul_of_nonneg_right hn.le (Real.sqrt_nonneg _)).trans_lt hi⟩

theorem ae_unbounded_quadraticRingBridge_dyadicIncrements_over_sqrt_mesh
    {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) :
    ∀ᵐ f ∂(quadraticRingBrownianBridgePathLaw q hq hq' : Measure C(unitInterval, ℝ)),
      ∀ b : ℝ, ∃ (m : ℕ) (i : Fin (2^m)),
        b*Real.sqrt (((2:ℝ)^m)⁻¹) < |unitDyadicPathIncrements m f i| := by
  let c := quadraticRingBridgeScale q
  have hc : 0 < c := quadraticRingBridgeScale_pos hq'
  have hNat : ∀ᵐ f ∂(quadraticRingBrownianBridgePathLaw q hq hq' : Measure C(unitInterval, ℝ)),
      ∀ b : ℕ, ∃ (m : ℕ) (i : Fin (2^m)),
        (b:ℝ)*Real.sqrt (((2:ℝ)^m)⁻¹) < |unitDyadicPathIncrements m f i| := by
    rw [quadraticRingBrownianBridgePathLaw_eq_scaled_switchBridge,ProbabilityMeasure.toMeasure_map]
    apply (ae_map_iff (continuous_id.const_smul c).measurable.aemeasurable
      measurableSet_unbounded_dyadicIncrements_over_sqrt_mesh).mpr
    filter_upwards [ae_unbounded_switchBridge_dyadicIncrements_over_sqrt_mesh] with f hf
    intro b
    obtain ⟨m,i,hi⟩ := hf ((b:ℝ)/c)
    refine ⟨m,i,?_⟩
    change _ < |unitDyadicPathIncrements m (c • f) i|
    simp only [unitDyadicPathIncrements,ContinuousMap.smul_apply,smul_eq_mul,← mul_sub,
      abs_mul,abs_of_pos hc]
    have h := mul_lt_mul_of_pos_left hi hc
    rwa [← mul_assoc,mul_div_cancel₀ _ hc.ne'] at h
  filter_upwards [hNat] with f hf
  intro b
  obtain ⟨n,hn⟩ := exists_nat_gt b
  obtain ⟨m,i,hi⟩ := hf n
  exact ⟨m,i,(mul_le_mul_of_nonneg_right hn.le (Real.sqrt_nonneg _)).trans_lt hi⟩

end NHBandPoisson
