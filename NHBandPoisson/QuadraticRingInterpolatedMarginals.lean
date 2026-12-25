module

public import NHBandPoisson.QuadraticRingInterpolatedTightness
public import NHBandPoisson.QuadraticRingBridgeFiniteDimensional
public import NHBandPoisson.SphericalMaximumGumbel

/-! Interpolation preserves the finite-dimensional Gaussian limit
at arbitrary fixed times, including the endpoint of the ring. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace NHBandPoisson

def quadraticRingSiteTime {ℓ : ℕ} (j : Fin ℓ) : unitInterval :=
  ⟨(j.val : ℝ)/(ℓ : ℝ), div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    (div_le_one (Nat.cast_pos.mpr j.pos)).mpr (by exact_mod_cast j.isLt.le)⟩

def quadraticRingLowerSite (ℓ : ℕ) (hℓ : 0 < ℓ) (t : unitInterval) : Fin ℓ :=
  ⟨min ⌊(ℓ : ℝ)*(t : ℝ)⌋₊ (ℓ-1),(min_le_right _ _).trans_lt (by omega)⟩

theorem dist_quadraticRingLowerSiteTime_le (ℓ : ℕ) (hℓ : 0 < ℓ) (t : unitInterval) :
    dist (quadraticRingSiteTime (quadraticRingLowerSite ℓ hℓ t)) t ≤ (ℓ : ℝ)⁻¹ := by
  let a : ℝ := ℓ
  let x : ℝ := a*(t:ℝ)
  let k := ⌊x⌋₊
  let j := min k (ℓ-1)
  have ha : 0 < a := Nat.cast_pos.mpr hℓ
  have hx₀ : 0 ≤ x := mul_nonneg ha.le t.property.1
  have hx₁ : x ≤ a := (mul_le_mul_of_nonneg_left t.property.2 ha.le).trans_eq (mul_one _)
  have hj₀ : (j : ℝ) ≤ x := ((Nat.cast_le (α:=ℝ)).mpr (min_le_left _ _)).trans (Nat.floor_le hx₀)
  have hj₁ : x ≤ (j : ℝ)+1 := by
    by_cases h : k ≤ ℓ-1
    · rw [show j = k from min_eq_left h]
      exact (Nat.lt_floor_add_one x).le
    · rw [show j = ℓ-1 from min_eq_right (le_of_not_ge h)]
      have he : ((ℓ-1:ℕ):ℝ)+1 = a := by
        have hn : ℓ-1+1 = ℓ := by omega
        unfold a
        exact_mod_cast hn
      rwa [he]
  change dist ((j:ℝ)/a) (t:ℝ) ≤ a⁻¹
  have hOrd : (j:ℝ)/a ≤ (t:ℝ) := (div_le_iff₀ ha).mpr (by simpa only [x,mul_comm] using hj₀)
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hOrd),neg_sub,← one_div]
  apply (le_div_iff₀ ha).mpr
  rw [sub_mul,div_mul_cancel₀ _ ha.ne']
  unfold x at hj₁
  linarith only [hj₁]

theorem quadraticRingInterpolatedPath_at_site {ℓ : ℕ} (c : ℝ) (j : Fin ℓ)
    (x : EuclideanSpace ℝ (Fin ℓ)) :
    quadraticRingInterpolatedPath ℓ c x (quadraticRingSiteTime j) = c*quadraticRingPrefix j x := by
  rw [quadraticRingInterpolatedPath_apply,quadraticRingPrefix_eq_inner,PiLp.inner_apply]
  simp only [quadraticRingSiteTime,quadraticRingCenteredPrefixWeight_at_site,
    RCLike.inner_apply,RCLike.conj_to_real]

set_option maxHeartbeats 5000000 in
theorem tendsto_quadraticRingInterpolatedPathLaw_eval {q δ : ℝ} (hq : 0 ≤ q)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hBulk : q ≤ 1-δ)
    (L : ℕ → ℕ) (hL₀ : ∀ n, 0 < L n) (hL : Tendsto L atTop atTop)
    (W : ℕ → ℝ) (hW : ∀ n, 0 < W n)
    {I : Type*} [Fintype I] [DecidableEq I] (t : I → unitInterval) :
    Tendsto (fun n ↦ (quadraticRingInterpolatedPathLaw q (W n) (L n)).map (fun f i ↦ f (t i)))
      atTop (𝓝 ((zeroMeanMultivariateGaussianLaw
        (Matrix.of fun i k ↦ unitIntervalBridgeCovarianceKernel (t i:ℝ) (t k:ℝ)/(2*(1-q)/3))).map
            (fun x : EuclideanSpace ℝ I ↦ x.ofLp))) := by
  let P (n : ℕ) := quadraticRingInterpolatedPathLaw q (W n) (L n)
  let μ (n : ℕ) := (P n : Measure C(unitInterval, ℝ))
  let _ (n : ℕ) : IsProbabilityMeasure (μ n) := by
    change IsProbabilityMeasure ((P n : ProbabilityMeasure C(unitInterval, ℝ)) : Measure C(unitInterval, ℝ))
    infer_instance
  let j (n : ℕ) (i : I) := quadraticRingLowerSite (L n) (hL₀ n) (t i)
  let s (n : ℕ) (i : I) := quadraticRingSiteTime (j n i)
  let F (n : ℕ) (f : C(unitInterval, ℝ)) (i : I) := f (s n i)
  let G (f : C(unitInterval, ℝ)) (i : I) := f (t i)
  have hF (n : ℕ) : Measurable (F n) := (continuous_pi fun i ↦ continuous_eval_const (s n i)).measurable
  have hG : Measurable G := (continuous_pi fun i ↦ continuous_eval_const (t i)).measurable
  have hCast : Tendsto (fun n ↦ (L n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hL
  have hInv : Tendsto (fun n ↦ ((L n : ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hCast
  have hj (i : I) : Tendsto (fun n ↦ ((j n i).val : ℝ)/(L n : ℝ)) atTop (𝓝 (t i:ℝ)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hInv.eventually (Iio_mem_nhds hε)] with n hn
    exact (dist_quadraticRingLowerSiteTime_le (L n) (hL₀ n) (t i)).trans_lt hn
  have hR := tendsto_quadraticRingPrefixReadoutLaw_bridge hq hδ hδ' hBulk L hL W hW j
    (fun i ↦ (t i:ℝ)) hj
  have hOf : Continuous (fun x : EuclideanSpace ℝ I ↦ x.ofLp) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I ↦ ℝ)).continuous
  let Q := (zeroMeanMultivariateGaussianLaw
    (Matrix.of fun i k ↦ unitIntervalBridgeCovarianceKernel (t i:ℝ) (t k:ℝ)/(2*(1-q)/3))).map
        (fun x : EuclideanSpace ℝ I ↦ x.ofLp)
  have hFLaw : Tendsto (fun n ↦ observationLaw (μ n) (hF n)) atTop (𝓝 Q) := by
    refine ((ProbabilityMeasure.continuous_map hOf).continuousAt.tendsto.comp hR).congr fun n ↦ ?_
    let c := Real.sqrt (W n/(L n:ℝ))
    let ν := quadraticRingReferenceGaussian q (W n) (L n)
    let T := quadraticRingInterpolatedPath (L n) c
    let R := quadraticRingPrefixReadout (j n) c
    apply ProbabilityMeasure.toMeasure_injective
    change (ν.map R).map (fun x : EuclideanSpace ℝ I ↦ x.ofLp) = (ν.map T).map (F n)
    rw [Measure.map_map hOf.measurable R.continuous.measurable,Measure.map_map (hF n) T.continuous.measurable]
    congr 1
    funext x i
    change R x i = T x (s n i)
    exact (quadraticRingPrefixReadout_apply (j n) c x i).trans (quadraticRingInterpolatedPath_at_site c _ x).symm
  apply tendsto_observationLaw_of_dist_tendsto_zero μ hF (fun _ ↦ hG) hFLaw
  intro ε hε
  let B := 3/(2*δ/9)^2
  let E (n : ℕ) (i : I) := {f : C(unitInterval, ℝ) | ε < dist (F n f i) (G f i)}
  have hB : 0 ≤ B := by unfold B; positivity
  have hOne (n : ℕ) (i : I) : (μ n).real (E n i) ≤ (B/ε^4)*(((L n : ℝ))⁻¹)^2 := by
    let d (f : C(unitInterval, ℝ)) := dist (F n f i) (G f i)
    have hM := fourth_increment_quadraticRingInterpolatedPathLaw hq hδ hδ' hBulk (hW n) (hL₀ n)
      (s n i) (t i)
    have hInt : Integrable (fun f ↦ (d f)^4) (μ n) := hM.1
    have hBound : (∫ f, (d f)^4 ∂μ n) ≤ B*dist (s n i) (t i)^2 := hM.2
    have hMark := mul_meas_ge_le_integral_of_nonneg (ae_of_all (μ n) fun f ↦ pow_nonneg (dist_nonneg) 4)
      hInt (ε^4)
    have hSub : E n i ⊆ {f | ε^4 ≤ (d f)^4} :=
      fun _ hf ↦ pow_le_pow_left₀ hε.le (show ε < d _ from hf).le 4
    have hD := pow_le_pow_left₀ dist_nonneg (dist_quadraticRingLowerSiteTime_le (L n) (hL₀ n) (t i)) 2
    have h := (mul_le_mul_of_nonneg_left (measureReal_mono hSub) (pow_nonneg hε.le 4)).trans
      (hMark.trans (hBound.trans (mul_le_mul_of_nonneg_left hD hB)))
    have h' : (μ n).real (E n i) ≤ B*(((L n : ℝ))⁻¹)^2/ε^4 :=
      (le_div_iff₀ (pow_pos hε 4)).mpr (by rw [mul_comm]; exact h)
    exact h'.trans_eq (by ring)
  have hSub (n : ℕ) : {f | ε < dist (F n f) (G f)} ⊆ ⋃ i, E n i := by
    intro f hf
    by_contra h
    have hd : dist (F n f) (G f) ≤ ε := (dist_pi_le_iff hε.le).mpr fun i ↦
      le_of_not_gt fun hi ↦ h (mem_iUnion.mpr ⟨i,hi⟩)
    exact (show ε < dist (F n f) (G f) from hf).not_ge hd
  have hUpper (n : ℕ) : (μ n).real {f | ε < dist (F n f) (G f)} ≤
      (Fintype.card I : ℝ)*(B/ε^4)*(((L n : ℝ))⁻¹)^2 := by
    refine ((measureReal_mono (hSub n)).trans (measureReal_iUnion_fintype_le _)).trans ?_
    calc
      _ ≤ ∑ _ : I, (B/ε^4)*(((L n : ℝ))⁻¹)^2 := Finset.sum_le_sum fun i _ ↦ hOne n i
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring
  exact squeeze_zero (fun _ ↦ measureReal_nonneg) hUpper
    (by simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] using
      (hInv.pow 2).const_mul ((Fintype.card I : ℝ)*(B/ε^4)))

end NHBandPoisson
