module

public import NHBandPoisson.PoissonSwitchBridgeEnergyRawLaws
public import NHBandPoisson.PoissonSwitchBridgeEnergyDerivativeChainLimit
public import NHBandPoisson.RealDensityIndependentSum
public import NHBandPoisson.IntegratedScaledCorrectionLimit

/-! A signed threshold identity with a small nonnegative comparison
remainder gives the same density derivative in the uniform and L¹ limits. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson.PlanarPoissonSample

set_option maxHeartbeats 3900000 in
theorem exists_switchBridgeEnergy_density_derivativeChains_of_nonnegative_remainder (m : ℕ)
    (R : ℕ → ProbabilityMeasure ℝ)
    (hR₀ : ∀ N, ∀ᵐ x ∂(R N : Measure ℝ), 0 ≤ x)
    (hRI : ∀ N, Integrable id (R N : Measure ℝ)) :
    ∃ D : RealDensityDerivativeChain (poissonSwitchBridgeEnergyRawLaw : Measure ℝ) m,
      ∀ N : ℕ, 4+2*m ≤ N → ∃ DN : RealDensityDerivativeChain
        (poissonSwitchBridgeEnergyPartialRawLaw N : Measure ℝ) m,
        ∀ j ≤ m,
          let J := (DN.add_independentProbabilityLaw (R N)).value j
          let e := D.bound j*(poissonSwitchBridgeEnergyOmittedMean N+∫ y, y ∂(R N : Measure ℝ))
          (∀ t, |J t-D.value j t| ≤ e) ∧ (∫ t, |J t-D.value j t|) ≤ e := by
  obtain ⟨D₀,hD⟩ := exists_poissonSwitchBridgeEnergy_density_derivativeChains m
  let D : RealDensityDerivativeChain (poissonSwitchBridgeEnergyRawLaw : Measure ℝ) m := D₀
  refine ⟨D,fun N hN ↦ ?_⟩
  obtain ⟨DN₀,hDN⟩ := hD N hN
  let DN : RealDensityDerivativeChain (poissonSwitchBridgeEnergyPartialRawLaw N : Measure ℝ) m := DN₀
  refine ⟨DN,fun j hj ↦ ?_⟩
  intro J e
  obtain ⟨hK,hU,hI⟩ := hDN j hj
  let RN := DN.add_independentProbabilityLaw (R N)
  let K := D.bound j
  have hShift := DN.add_independentProbabilityLaw_sub_le_mean (R N) (hR₀ N) (hRI N) hj
  change DN.bound j = K at hK
  have h₁ : ∀ t, |J t-DN.value j t| ≤ K*(∫ y, y ∂(R N : Measure ℝ)) := by
    simpa only [← hK] using hShift.1
  have h₂ : (∫ t, |J t-DN.value j t|) ≤ K*(∫ y, y ∂(R N : Measure ℝ)) := by
    simpa only [← hK] using hShift.2
  constructor
  · intro t
    exact (abs_sub_le _ (DN.value j t) _).trans ((add_le_add (h₁ t) (hU t)).trans_eq (by unfold e K; ring))
  · have hA₁ : Integrable (fun t ↦ |J t-DN.value j t|) :=
      ((RN.bounds j hj).translation.integrable.sub (DN.bounds j hj).translation.integrable).abs
    have hA₂ : Integrable (fun t ↦ |DN.value j t-D.value j t|) :=
      ((DN.bounds j hj).translation.integrable.sub (D.bounds j hj).translation.integrable).abs
    have hInt : Integrable (fun t ↦ |J t-D.value j t|) :=
      ((RN.bounds j hj).translation.integrable.sub (D.bounds j hj).translation.integrable).abs
    calc
      _ ≤ ∫ t, |J t-DN.value j t|+|DN.value j t-D.value j t| :=
        integral_mono hInt (hA₁.add hA₂) (fun t ↦ abs_sub_le _ (DN.value j t) _)
      _ ≤ e := by
        rw [integral_add hA₁ hA₂]
        exact (add_le_add h₂ hI).trans_eq (by unfold e K; ring)

set_option maxHeartbeats 4400000 in
theorem exists_scaled_switchBridgeEnergy_tail_profiles_of_exact_comparison
    (m p : ℕ) {c b : ℝ} (hc : 0 < c)
    (R : ℕ → ProbabilityMeasure ℝ) (F : ℕ → ℝ → ℝ) (q : ℕ → ℝ)
    (hR₀ : ∀ N, ∀ᵐ x ∂(R N : Measure ℝ), 0 ≤ x)
    (hRI : ∀ N, Integrable id (R N : Measure ℝ))
    (hMean : Tendsto (fun N ↦ ∫ x, x ∂(R N : Measure ℝ)) atTop (𝓝 0))
    (hA : Tendsto (fun N : ℕ ↦ (N:ℝ)^p*q N) atTop (𝓝 b))
    (hExact : ∀ N (D : RealDensityDerivativeChain (poissonSwitchBridgeEnergyRawLaw : Measure ℝ) m)
      (DN : RealDensityDerivativeChain (poissonSwitchBridgeEnergyPartialRawLaw N : Measure ℝ) m) (x : ℝ),
      F N x = q N*(DN.add_independentProbabilityLaw (R N)).value m (x/c)) :
    ∃ D : RealDensityDerivativeChain (poissonSwitchBridgeEnergyRawLaw : Measure ℝ) m,
      TendstoUniformly (fun (N : ℕ) x ↦ (N:ℝ)^p*F N x) (fun x ↦ b*D.value m (x/c)) atTop ∧
      Tendsto (fun N : ℕ ↦ ∫ x, |(N:ℝ)^p*F N x-b*D.value m (x/c)|) atTop (𝓝 0) := by
  obtain ⟨D,hD⟩ := exists_switchBridgeEnergy_density_derivativeChains_of_nonnegative_remainder m R hR₀ hRI
  let J := D.value m
  let K := D.bound m
  let e (N : ℕ) := K*(poissonSwitchBridgeEnergyOmittedMean N+∫ y, y ∂(R N : Measure ℝ))
  let A (N : ℕ) := (N:ℝ)^p*q N
  have hB : DensityDerivativeBounds J K := D.bounds m le_rfl
  have he : Tendsto e atTop (𝓝 0) := by
    have h := (tendsto_poissonSwitchBridgeEnergyOmittedMean.add hMean).const_mul K
    simpa only [e,K,add_zero,mul_zero] using h
  have hApprox (N : ℕ) (hN : 4+2*m ≤ N) : ∃ JN : ℝ → ℝ,
      Integrable JN ∧ (∀ t, |JN t-J t| ≤ e N) ∧ (∫ t, |JN t-J t|) ≤ e N ∧
        ∀ x, F N x = q N*JN (x/c) := by
    obtain ⟨DN,hDN⟩ := hD N hN
    let RN := DN.add_independentProbabilityLaw (R N)
    let JN := RN.value m
    obtain ⟨hU,hI⟩ := hDN m le_rfl
    exact ⟨JN,(RN.bounds m le_rfl).translation.integrable,hU,hI,hExact N D DN⟩
  refine ⟨D,?_,?_⟩
  · let E (N : ℕ) := |A N| * e N+|A N-b| * K
    have hE : Tendsto E atTop (𝓝 0) := by
      have h := (hA.abs.mul he).add ((hA.sub_const b).abs.mul_const K)
      simpa only [E,sub_self,abs_zero,mul_zero,zero_mul,add_zero] using h
    apply Metric.tendstoUniformly_iff.mpr
    intro δ hδ
    filter_upwards [eventually_ge_atTop (4+2*m),hE.eventually (gt_mem_nhds hδ)] with N hN hs x
    obtain ⟨JN,_,hU,_,hF⟩ := hApprox N hN
    let t := x/c
    rw [Real.dist_eq,abs_sub_comm,hF]
    change |(N:ℝ)^p*(q N*JN t)-b*J t| < δ
    rw [show (N:ℝ)^p*(q N*JN t)-b*J t = A N*(JN t-J t)+(A N-b)*J t by unfold A; ring]
    exact ((abs_add_le _ _).trans (by
      rw [abs_mul (A N) (JN t-J t),abs_mul (A N-b) (J t)]
      exact add_le_add (mul_le_mul_of_nonneg_left (hU t) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (hB.pointwise t) (abs_nonneg _)))).trans_lt hs
  · let U (N : ℕ) (t : ℝ) := F N (c*t)
    have h0 : Tendsto (fun N : ℕ ↦ (N:ℝ)^p*(0:ℝ)) atTop (𝓝 0) := by simp
    have hL := tendsto_integral_abs_scaled_of_integrable_correction (ι:=Fin 1) p (F:=U)
      (D:=fun _ ↦ J) (c:=fun N _ ↦ q N) (b:=fun _ ↦ b) (fun _ ↦ hB.translation.integrable)
      (fun _ ↦ hA) he h0 ?_
    · have h := hL.const_mul c
      simp only [Fin.sum_univ_one,mul_zero] at h
      refine h.congr fun N ↦ ?_
      let H (t : ℝ) := |(N:ℝ)^p*U N t-b*J t|
      have hEq (x : ℝ) : H (x/c) = |(N:ℝ)^p*F N x-b*J (x/c)| := by
        unfold H U
        rw [← mul_div_assoc,mul_div_cancel_left₀ x hc.ne']
      calc
        c*(∫ t, H t) = ∫ x, H (x/c) := by rw [Measure.integral_comp_div H c,abs_of_pos hc,smul_eq_mul]
        _ = _ := integral_congr_ae (ae_of_all _ hEq)
    · filter_upwards [eventually_ge_atTop (4+2*m)] with N hN
      obtain ⟨JN,hI,_,hJN,hF⟩ := hApprox N hN
      refine ⟨fun _ ↦ JN,fun _ ↦ ⟨hI,hJN⟩,?_⟩
      have hEq (t : ℝ) : U N t = q N*JN t := by
        unfold U
        rw [hF,mul_comm c t,mul_div_cancel_right₀ t hc.ne']
      simp only [Fin.sum_univ_one]
      have hz : (fun t ↦ U N t-q N*JN t) = 0 := by funext t; rw [hEq,sub_self]; rfl
      refine ⟨by rw [hz]; exact integrable_zero _ _ _,?_⟩
      have ha (t : ℝ) : |U N t-q N*JN t| = 0 := by rw [hEq,sub_self,abs_zero]
      simp_rw [ha]
      simp

end NHBandPoisson.PlanarPoissonSample
