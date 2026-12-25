module

public import NHBandPoisson.RingCriticalQuadraticVariation
public import NHBandPoisson.UnitIntervalNormalizedMassGaps

/-! The positive log-mass quadratic variation gives an eventual
positive lower bound on the mean mass quadratic variation. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson

theorem mul_abs_log_sub_log_le {x y d : ℝ} (hd : 0 < d) (hx : d ≤ x) (hy : d ≤ y) :
    d*|Real.log x-Real.log y| ≤ |x-y| := by
  have hx₀ := hd.trans_le hx
  have hy₀ := hd.trans_le hy
  rcases le_total y x with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hy₀ h)),abs_of_nonneg (sub_nonneg.mpr h)]
    have hl := Real.log_le_sub_one_of_pos (div_pos hx₀ hy₀)
    rw [Real.log_div hx₀.ne' hy₀.ne',div_sub_one hy₀.ne'] at hl
    have hl' := (le_div_iff₀ hy₀).mp hl
    exact (mul_le_mul_of_nonneg_right hy (sub_nonneg.mpr (Real.log_le_log hy₀ h))).trans
      (by simpa only [mul_comm] using hl')
  · rw [abs_sub_comm (Real.log x) _,abs_sub_comm x _]
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hx₀ h)),abs_of_nonneg (sub_nonneg.mpr h)]
    have hl := Real.log_le_sub_one_of_pos (div_pos hy₀ hx₀)
    rw [Real.log_div hy₀.ne' hx₀.ne',div_sub_one hx₀.ne'] at hl
    have hl' := (le_div_iff₀ hx₀).mp hl
    exact (mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr (Real.log_le_log hx₀ h))).trans
      (by simpa only [mul_comm] using hl')

theorem sq_mul_unitDyadicLogQuadraticVariation_le {f : C(unitInterval, ℝ)} {d : ℝ}
    (hd : 0 < d) (hf : ∀ t, d ≤ f t) (m : ℕ) :
    d^2*unitDyadicLogQuadraticVariation m f ≤ unitDyadicQuadraticVariation m f := by
  simp only [unitDyadicLogQuadraticVariation,unitDyadicQuadraticVariation,unitDyadicPathIncrements,
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have h := pow_le_pow_left₀ (mul_nonneg hd.le (abs_nonneg _))
    (mul_abs_log_sub_log_le hd (hf (unitDyadicGrid m i.succ)) (hf (unitDyadicGrid m i.castSucc))) 2
  simpa only [mul_pow,sq_abs] using h

theorem integrable_unitDyadicQuadraticVariation
    (R : ProbabilityMeasure C(unitInterval, ℝ))
    (hN : Integrable (fun f ↦ ‖f‖^2) (R : Measure C(unitInterval, ℝ))) (m : ℕ) :
    Integrable (unitDyadicQuadraticVariation m) (R : Measure C(unitInterval, ℝ)) := by
  refine (hN.const_mul (4*((2^m:ℕ):ℝ))).mono'
    (continuous_unitDyadicQuadraticVariation m).aestronglyMeasurable (ae_of_all _ fun f ↦ ?_)
  have h₀ : 0 ≤ unitDyadicQuadraticVariation m f := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [Real.norm_of_nonneg h₀]
  unfold unitDyadicQuadraticVariation unitDyadicPathIncrements
  calc
    _ ≤ ∑ _ : Fin (2^m), 4*‖f‖^2 := by
      apply Finset.sum_le_sum
      intro i _
      have h := norm_sub_le (f (unitDyadicGrid m i.succ)) (f (unitDyadicGrid m i.castSucc))
      have h' := h.trans (add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _))
      have hSq := pow_le_pow_left₀ (norm_nonneg _) h' 2
      rw [Real.norm_eq_abs,sq_abs] at hSq
      exact hSq.trans_eq (by ring)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

def sequenceLowerBoundSet {X : Type*} (F : ℕ → X → ℝ) (n : ℕ) : Set X :=
  {f | ∀ m, n ≤ m → 1/((n:ℝ)+1) ≤ F m f}

theorem measurableSet_sequenceLowerBoundSet {X : Type*} [MeasurableSpace X]
    {F : ℕ → X → ℝ} (hF : ∀ m, Measurable (F m)) (n : ℕ) :
    MeasurableSet (sequenceLowerBoundSet F n) := by
  unfold sequenceLowerBoundSet
  rw [ofPred_forall]
  apply MeasurableSet.iInter
  intro m
  by_cases hm : n ≤ m
  · simp only [hm,true_implies]
    exact measurableSet_le measurable_const (hF m)
  · simp [hm]

theorem exists_pos_eventually_integral_lower_of_ae_mem_sequenceLowerBoundSet
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {F : ℕ → X → ℝ} (hF : ∀ m, Measurable (F m))
    (hI : ∀ m, Integrable (F m) μ) (h₀ : ∀ m x, 0 ≤ F m x)
    (hAE : ∀ᵐ x ∂μ, ∃ n, x ∈ sequenceLowerBoundSet F n) :
    ∃ c > (0:ℝ), ∀ᶠ m in atTop, c ≤ ∫ x, F m x ∂μ := by
  let A (n : ℕ) := sequenceLowerBoundSet F n
  have hA (n : ℕ) : MeasurableSet (A n) := measurableSet_sequenceLowerBoundSet hF n
  have hU : MeasurableSet (⋃ n, A n) := MeasurableSet.iUnion hA
  have hBig : μ (⋃ n, A n) = 1 := by
    have hAE' : ∀ᵐ f ∂μ, f ∈ ⋃ n, A n := by simpa only [mem_iUnion] using hAE
    simpa only [measure_univ] using (ae_mem_iff_measure_eq hU.nullMeasurableSet).mp hAE'
  obtain ⟨n,hn⟩ : ∃ n, 0 < μ (A n) := by
    by_contra! h
    have hz := (measure_iUnion_null_iff (μ := μ)).mpr (fun n ↦ (h n).antisymm zero_le)
    rw [hBig] at hz
    exact one_ne_zero hz
  let c := μ.real (A n)*(1/((n:ℝ)+1))
  have hc : 0 < c := mul_pos (ENNReal.toReal_pos hn.ne' (measure_ne_top _ _)) (by positivity)
  refine ⟨c,hc,(eventually_ge_atTop n).mono fun m hm ↦ ?_⟩
  have h := integral_mono ((integrable_const (1/((n:ℝ)+1))).indicator (hA n))
    (hI m) (fun f ↦ by
      by_cases hf : f ∈ A n
      · rw [indicator_of_mem hf]
        exact hf m hm
      · rw [indicator_of_notMem hf]
        exact h₀ m f)
  rw [integral_indicator (hA n),setIntegral_const,smul_eq_mul] at h
  exact h

theorem ae_mem_sequenceLowerBoundSet_unitDyadicQuadraticVariation
    (R : ProbabilityMeasure C(unitInterval, ℝ)) {a : ℝ} (ha : 0 < a)
    (hAC : (R : Measure C(unitInterval, ℝ)) ≪ ((quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one).map
      (unitIntervalNormalizedExponentialPath a) : Measure C(unitInterval, ℝ))) :
    ∀ᵐ f ∂(R : Measure C(unitInterval, ℝ)), ∃ n, f ∈ sequenceLowerBoundSet unitDyadicQuadraticVariation n := by
  let X := C(unitInterval, ℝ)
  let G := unitIntervalNormalizedExponentialPath a
  let A (n : ℕ) := sequenceLowerBoundSet unitDyadicQuadraticVariation n
  have hU : MeasurableSet (⋃ n, A n) := MeasurableSet.iUnion fun n ↦
    measurableSet_sequenceLowerBoundSet (fun m ↦ (continuous_unitDyadicQuadraticVariation m).measurable) n
  have hAE : ∀ᵐ f ∂(R : Measure X), f ∈ ⋃ n, A n := by
    apply hAC.ae_le
    rw [ProbabilityMeasure.toMeasure_map]
    apply (ae_map_iff (continuous_unitIntervalNormalizedExponentialPath a).measurable.aemeasurable hU).mpr
    filter_upwards [ae_tendsto_quadraticRingBrownianBridge_dyadicQuadraticVariation le_rfl zero_lt_one] with f hf
    have hG : ∀ t, 0 < G f t := unitIntervalNormalizedExponentialPath_pos a f
    obtain ⟨t,_,ht⟩ := isCompact_univ.exists_isMinOn (univ_nonempty : (univ : Set unitInterval).Nonempty)
      (G f).continuous.continuousOn
    let d := G f t
    have hd : 0 < d := hG t
    have hb (s : unitInterval) : d ≤ G f s := ht (mem_univ s)
    let e : ℝ := d^2*a^2*(3/4)
    have he : 0 < e := by dsimp [e]; positivity
    have hF : ∀ᶠ m in atTop, (3/4:ℝ) ≤ unitDyadicQuadraticVariation m f := by
      apply (hf.eventually (Ioi_mem_nhds (by norm_num : (3/4:ℝ) < 1/(2*(1-0)/3)))).mono
      exact fun _ hm ↦ hm.le
    obtain ⟨N,hN'⟩ := eventually_atTop.mp hF
    obtain ⟨p,hp⟩ := exists_nat_one_div_lt he
    let n := max N p
    refine mem_iUnion.mpr ⟨n,?_⟩
    intro m hm
    have hnp : (p:ℝ)+1 ≤ (n:ℝ)+1 := by exact_mod_cast Nat.succ_le_succ (le_max_right N p)
    have hth := (one_div_le_one_div_of_le (by positivity) hnp).trans hp.le
    have hQuad := sq_mul_unitDyadicLogQuadraticVariation_le hd hb m
    rw [show G f = unitIntervalNormalizedExponentialPath a f from rfl,
      unitDyadicLogQuadraticVariation_normalizedExponentialPath] at hQuad
    exact hth.trans ((mul_le_mul_of_nonneg_left (hN' m ((le_max_left N p).trans hm))
      (by positivity : 0 ≤ d^2*a^2)).trans (by rwa [mul_assoc]))
  simpa only [mem_iUnion] using hAE

theorem exists_pos_eventually_integral_unitDyadicQuadraticVariation_lower
    (R : ProbabilityMeasure C(unitInterval, ℝ)) {a : ℝ} (ha : 0 < a)
    (hAC : (R : Measure C(unitInterval, ℝ)) ≪ ((quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one).map
      (unitIntervalNormalizedExponentialPath a) : Measure C(unitInterval, ℝ)))
    (hN : Integrable (fun f ↦ ‖f‖^2) (R : Measure C(unitInterval, ℝ))) :
    ∃ c > (0:ℝ), ∀ᶠ m in atTop, c ≤ ∫ f, unitDyadicQuadraticVariation m f ∂(R : Measure C(unitInterval, ℝ)) := by
  exact exists_pos_eventually_integral_lower_of_ae_mem_sequenceLowerBoundSet
    (R : Measure C(unitInterval, ℝ)) (fun m ↦ (continuous_unitDyadicQuadraticVariation m).measurable)
    (integrable_unitDyadicQuadraticVariation R hN) (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (ae_mem_sequenceLowerBoundSet_unitDyadicQuadraticVariation R ha hAC)

end NHBandPoisson
