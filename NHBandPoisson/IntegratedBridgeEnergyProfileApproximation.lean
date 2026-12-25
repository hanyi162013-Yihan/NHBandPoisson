module

public import NHBandPoisson.IntegratedBridgeEnergyTailCorrection
public import NHBandPoisson.IntegratedScaledCorrectionLimit
public import NHBandPoisson.PoissonSwitchBridgeEnergyPartialSumThirdDerivative

/-! The integrated moment correction uses the partial-sum derivatives
translated by the omitted mean. These converge in L¹ to the full derivatives. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology BigOperators

namespace NHBandPoisson

theorem tendsto_lower_power_mul_of_scaled_tendsto {p q : ℕ} (hpq : p < q)
    {f : ℕ → ℝ} {a : ℝ}
    (h : Tendsto (fun N : ℕ ↦ (N:ℝ)^q*f N) atTop (𝓝 a)) :
    Tendsto (fun N : ℕ ↦ (N:ℝ)^p*f N) atTop (𝓝 0) := by
  have hInv : Tendsto (fun N : ℕ ↦ (N:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hInvPow := hInv.pow (q-p)
  rw [zero_pow (Nat.sub_ne_zero_of_lt hpq)] at hInvPow
  have hProd := h.mul hInvPow
  rw [mul_zero] at hProd
  refine hProd.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  change (N:ℝ)^q*f N*((N:ℝ)⁻¹)^(q-p) = (N:ℝ)^p*f N
  calc
    _ = (N:ℝ)^p*((N:ℝ)^(q-p)*((N:ℝ)⁻¹)^(q-p))*f N := by
      conv_lhs => rw [← pow_mul_pow_sub (N:ℝ) hpq.le]
      ring
    _ = _ := by rw [← mul_pow,mul_inv_cancel₀ hn,one_pow,mul_one]

theorem integrable_translate_and_integral_abs_sub_le {f g : ℝ → ℝ} {L m : ℝ}
    (hf : IntegrableTranslationBound f L) (hg : Integrable g) (hm : 0 ≤ m)
    (hfg : (∫ x, |f x-g x|) ≤ L*m) :
    Integrable (fun x ↦ f (x-m)) ∧ (∫ x, |f (x-m)-g x|) ≤ 2*L*m := by
  have hT := integrable_translate_real hf.integrable m
  have hA := hT.sub hf.integrable
  have hB := hf.integrable.sub hg
  have hShift := hf.bound m 0
  simp only [sub_zero,abs_of_nonneg hm] at hShift
  refine ⟨hT,?_⟩
  calc
    _ ≤ ∫ x, |f (x-m)-f x|+|f x-g x| :=
      integral_mono (hT.sub hg).abs (hA.abs.add hB.abs) fun x ↦ abs_sub_le _ _ _
    _ = (∫ x, |f (x-m)-f x|)+(∫ x, |f x-g x|) := integral_add hA.abs hB.abs
    _ ≤ L*m+L*m := add_le_add hShift hfg
    _ = _ := by ring

namespace PlanarPoissonSample

def bridgeEnergyTailCorrectionCoefficients (N : ℕ) (V C W : ℝ) : Fin 3 → ℝ :=
  let v := poissonSwitchBridgeEnergyOmittedVariance N
  ![-(v-V)/2, (8*poissonSwitchBridgeSineVariancePowerTail 3 N-C)/6,
    -(3*v^2+48*poissonSwitchBridgeSineVariancePowerTail 4 N-W)/24]

set_option maxHeartbeats 3200000 in
theorem exists_integrable_bridgeEnergy_profile_approximations :
    ∃ L : ℝ, 0 ≤ L ∧ ∃ g D H J : ℝ → ℝ,
      (∀ x, HasDerivAt g (D x) x) ∧ (∀ x, HasDerivAt D (H x) x) ∧
      (∀ x, HasDerivAt H (J x) x) ∧ Continuous J ∧
      (∀ s t : ℝ, ((poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).map
        unitIntervalPathEnergy).real (Ioi s) -
        ((poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).map
          unitIntervalPathEnergy).real (Ioi t) = ∫ u in s..t, g u) ∧
      (∀ i : Fin 3, Integrable (![D,H,J] i)) ∧
      ∀ (N : ℕ), 10 ≤ N →
        ∃ DN : Fin 3 → ℝ → ℝ,
          (∀ i, Integrable (DN i) ∧ (∫ u, |DN i u-![D,H,J] i u|) ≤
            2*L*poissonSwitchBridgeEnergyOmittedMean N) ∧
          ∀ (R : ProbabilityMeasure ℝ) (V C W : ℝ),
            let m := poissonSwitchBridgeEnergyOmittedMean N
            let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
            let ν := (R : Measure ℝ)
            let c := (4/Real.pi)⁻¹
            let F (u : ℝ) :=
              (poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ).real (Ioi (c*u)) -
              (poissonCountNormalizedSwitchBridgeEnergyWithRemainderLaw N R : Measure ℝ).real (Ioi (c*u)) -
              ∑ i, bridgeEnergyTailCorrectionCoefficients N V C W i*DN i u
            Integrable (fun y ↦ (y-m)^4) ν → Integrable (fun y ↦ |y-m|^5) ν →
            (∫ y, y-m ∂ν) = 0 → (∫ y, (y-m)^2 ∂ν) = V →
            (∫ y, (y-m)^3 ∂ν) = C → (∫ y, (y-m)^4 ∂ν) = W →
            Integrable F ∧ (∫ u, |F u|) ≤
              L*((∫ f, |unitIntervalPathEnergy f-poissonSwitchBridgeEnergyPartialSum N f-m|^5 ∂μ) +
                (∫ y, |y-m|^5 ∂ν)) := by
  obtain ⟨M,K,L,hM,hK,hL,g,D,H,J,hD,hH,hJ,_,hLip,⟨_,hDL,hHL,hJL⟩,hTail,hN⟩ :=
    exists_thrice_smooth_density_poissonSwitchBridgeEnergy_and_partialSums_with_translationBounds
  have hJcont {J : ℝ → ℝ} (hLip : ∀ s t, |J s-J t| ≤ K*|s-t|) : Continuous J := by
    apply (show LipschitzWith K.toNNReal J from ?_).continuous
    apply LipschitzWith.of_dist_le_mul
    simpa only [Real.dist_eq,Real.coe_toNNReal _ hK] using hLip
  refine ⟨L,hL,g,D,H,J,hD,hH,hJ,hJcont (fun s t ↦ (hLip s t).2.2),hTail,?_,?_⟩
  · intro i
    fin_cases i
    · exact hDL.integrable
    · exact hHL.integrable
    · exact hJL.integrable
  · intro N hn
    obtain ⟨gN,DN,HN,JN,hDN,hHN,hJN,_,hLipN,⟨_,hDNL,hHNL,hJNL⟩,hTailN,_,hD₁,hH₁,hJ₁⟩ := hN N hn
    let m := poissonSwitchBridgeEnergyOmittedMean N
    let DN' (i : Fin 3) (x : ℝ) := ![DN,HN,JN] i (x-m)
    have hm : 0 ≤ m := by
      unfold m
      rw [poissonSwitchBridgeEnergyOmittedMean_eq_first_powerTail]
      exact (poissonSwitchBridgeSineVariancePowerTail_pos (q:=1) (by decide) N).le
    refine ⟨DN',?_,?_⟩
    · intro i
      fin_cases i
      · exact integrable_translate_and_integral_abs_sub_le hDNL hDL.integrable hm hD₁
      · exact integrable_translate_and_integral_abs_sub_le hHNL hHL.integrable hm hH₁
      · exact integrable_translate_and_integral_abs_sub_le hJNL hJL.integrable hm hJ₁
    · intro R V C W m' μ ν c F hY₄ hY₅ hMean hV hC hW
      obtain ⟨G,hG⟩ := integrable_and_integral_abs_bridgeEnergy_tail_correction N R hL hDN hHN hJN
        (hJcont (fun s t ↦ (hLipN s t).2.2)) hJNL hTailN hY₄ hY₅ hMean hV hC hW
      let v := poissonSwitchBridgeEnergyOmittedVariance N
      let S := poissonSwitchBridgeSineVariancePowerTail
      let G' (t : ℝ) :=
        (poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ).real (Ioi (c*(t+m))) -
        (poissonCountNormalizedSwitchBridgeEnergyWithRemainderLaw N R : Measure ℝ).real (Ioi (c*(t+m))) +
        (v-V)*DN t/2-(8*S 3 N-C)*HN t/6+(3*v^2+48*S 4 N-W)*JN t/24
      have hE (u : ℝ) : F u = G' (u-m) := by
        simp only [F,G',DN',bridgeEnergyTailCorrectionCoefficients,Fin.sum_univ_succ,
          Matrix.cons_val_zero,Matrix.cons_val_succ,sub_add_cancel,v,S]
        ring
      change Integrable G' at G
      change (∫ t, |G' t|) ≤ _ at hG
      refine ⟨(integrable_translate_real G m).congr (ae_of_all _ fun u ↦ (hE u).symm),?_⟩
      simp_rw [hE]
      rw [integral_translate_real (fun t ↦ |G' t|) m]
      exact hG

end PlanarPoissonSample

end NHBandPoisson
