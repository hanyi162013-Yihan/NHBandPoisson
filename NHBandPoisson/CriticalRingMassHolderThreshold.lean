module

public import NHBandPoisson.CriticalRingMassHolder
public import NHBandPoisson.CriticalRingMassQuadraticVariationLower
public import NHBandPoisson.DyadicBrownianHalfHolder

/-! A single full-probability set of critical mass profiles has all
Hölder exponents below one half, and no exponent at or above one half. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

namespace NHBandPoisson

theorem ae_unbounded_mass_dyadicIncrements_over_sqrt_mesh_of_absolutelyContinuous
    {a : ℝ} (ha : 0 < a) (R : Measure C(unitInterval, ℝ))
    (hAC : R ≪ ((quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one).map
      (unitIntervalNormalizedExponentialPath a) : Measure C(unitInterval, ℝ))) :
    ∀ᵐ f ∂R, ∀ b : ℝ, ∃ (m : ℕ) (i : Fin (2^m)),
      b*Real.sqrt (((2:ℝ)^m)⁻¹) < |unitDyadicPathIncrements m f i| := by
  let G := unitIntervalNormalizedExponentialPath a
  let S := {f : C(unitInterval, ℝ) | ∀ b : ℕ, ∃ (m : ℕ) (i : Fin (2^m)),
      (b:ℝ)*Real.sqrt (((2:ℝ)^m)⁻¹) < |unitDyadicPathIncrements m f i|}
  have hS : MeasurableSet S := by
    unfold S
    simp only [Set.ofPred_forall,Set.ofPred_exists]
    exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun i ↦
      measurableSet_lt measurable_const
        (((continuous_apply i).comp (continuous_unitDyadicPathIncrements m)).abs.measurable)
  have hNat : ∀ᵐ f ∂R, f ∈ S := by
    apply hAC.ae_le
    rw [ProbabilityMeasure.toMeasure_map]
    apply (ae_map_iff (continuous_unitIntervalNormalizedExponentialPath a).measurable.aemeasurable hS).mpr
    filter_upwards [ae_unbounded_quadraticRingBridge_dyadicIncrements_over_sqrt_mesh le_rfl zero_lt_one]
      with f hf
    change ∀ b : ℕ, ∃ (m : ℕ) (i : Fin (2^m)),
      (b:ℝ)*Real.sqrt (((2:ℝ)^m)⁻¹) < |unitDyadicPathIncrements m (G f) i|
    intro b
    obtain ⟨t,_,ht⟩ := isCompact_univ.exists_isMinOn (univ_nonempty : (univ : Set unitInterval).Nonempty)
      (G f).continuous.continuousOn
    let d := G f t
    have hd : 0 < d := unitIntervalNormalizedExponentialPath_pos a f t
    have hMin (s : unitInterval) : d ≤ G f s := ht (mem_univ s)
    obtain ⟨m,i,hi⟩ := hf ((b:ℝ)/(d*a))
    refine ⟨m,i,?_⟩
    have he := mul_abs_log_sub_log_le hd (hMin (unitDyadicGrid m i.succ))
      (hMin (unitDyadicGrid m i.castSucc))
    change d*|Real.log (unitIntervalNormalizedExponentialPath a f (unitDyadicGrid m i.succ)) -
      Real.log (unitIntervalNormalizedExponentialPath a f (unitDyadicGrid m i.castSucc))| ≤
        |unitDyadicPathIncrements m (G f) i| at he
    rw [log_unitIntervalNormalizedExponentialPath_sub,abs_mul,abs_of_pos ha,← mul_assoc] at he
    have hx := mul_lt_mul_of_pos_left hi (mul_pos hd ha)
    rw [← mul_assoc,mul_div_cancel₀ _ (mul_pos hd ha).ne'] at hx
    exact hx.trans_le he
  filter_upwards [hNat] with f hf
  intro b
  obtain ⟨n,hn⟩ := exists_nat_gt b
  obtain ⟨m,i,hi⟩ := hf n
  exact ⟨m,i,(mul_le_mul_of_nonneg_right hn.le (Real.sqrt_nonneg _)).trans_lt hi⟩

theorem holderWith_unitInterval_of_exponent_le {K u v : ℝ≥0} {f : unitInterval → ℝ}
    (hf : HolderWith K u f) (hv : v ≤ u) : HolderWith K v f := by
  apply holderOnWith_univ.mp
  have hBound (s : unitInterval) (_ : s ∈ univ) (t : unitInterval) (_ : t ∈ univ) :
      edist s t ≤ ((1:ℝ≥0):ℝ≥0∞) := by
    change edist s t ≤ (1:ℝ≥0∞)
    rw [edist_dist,← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (dist_unitInterval_le_one s t)
  simpa only [NNReal.one_rpow,mul_one] using (hf.holderOnWith univ).of_le hBound hv

theorem ae_exists_holderWith_iff_lt_half_of_reference_comparison
    {a C : ℝ} (ha : 0 < a) (hC : 0 < C) (R : ProbabilityMeasure C(unitInterval, ℝ))
    (hComp : ∀ E : Set C(unitInterval, ℝ), MeasurableSet E →
      (R : Measure C(unitInterval, ℝ)).real E ≤ C*Real.sqrt
        (((quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one).map
          (unitIntervalNormalizedExponentialPath a) : Measure C(unitInterval, ℝ)).real E)) :
    ∀ᵐ f : C(unitInterval, ℝ) ∂(R : Measure C(unitInterval, ℝ)), ∀ β : ℝ≥0,
      (∃ K : ℝ≥0, HolderWith K β f) ↔ β < 1/2 := by
  let q (n : ℕ) : ℝ≥0 := ((1/2:ℝ)-1/((n:ℝ)+3)).toNNReal
  have hqR (n : ℕ) : 0 < (1/2:ℝ)-1/((n:ℝ)+3) := by
    exact sub_pos.mpr ((div_lt_iff₀ (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have hq (n : ℕ) : 0 < q n := Real.toNNReal_pos.mpr (hqR n)
  have hq' (n : ℕ) : q n < 1/2 := by
    rw [← NNReal.coe_lt_coe,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat,
      Real.coe_toNNReal _ (hqR n).le]
    exact sub_lt_self _ (by positivity)
  have hLower := ae_all_iff.mpr fun n ↦ ae_exists_holderWith_of_reference_comparison ha hC R hComp (hq n) (hq' n)
  have hUpper := ae_unbounded_mass_dyadicIncrements_over_sqrt_mesh_of_absolutelyContinuous ha
    (R : Measure C(unitInterval, ℝ)) (absolutelyContinuous_of_measureReal_le_sqrt hComp)
  filter_upwards [hLower,hUpper] with f hf hBad
  intro β
  constructor
  · rintro ⟨K,hK⟩
    by_contra! hβ
    have hHalf := holderWith_unitInterval_of_exponent_le hK hβ
    obtain ⟨m,i,hi⟩ := hBad (K:ℝ)
    have h := hHalf.dist_le (unitDyadicGrid m i.succ) (unitDyadicGrid m i.castSucc)
    rw [dist_unitDyadicGrid_adjacent,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat,← Real.sqrt_eq_rpow,
      Real.dist_eq] at h
    exact (not_lt_of_ge h) hi
  · intro hβ
    have hβ' : (β:ℝ) < 1/2 := by exact_mod_cast hβ
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hβ')
    have hN : 1/((n:ℝ)+3) < (1/2:ℝ)-β :=
      (one_div_le_one_div_of_le (by positivity : 0 < (n:ℝ)+1) (by linarith)).trans_lt hn
    have hLe : β ≤ q n := by
      rw [← NNReal.coe_le_coe,Real.coe_toNNReal _ (hqR n).le]
      linarith only [hN]
    obtain ⟨K,hK⟩ := hf n
    exact ⟨K, holderWith_unitInterval_of_exponent_le hK hLe⟩

end NHBandPoisson
