module

public import NHBandPoisson.CriticalRingLocalMixedMoments
public import NHBandPoisson.GaussianRealCenteredOrdinaryMoments

/-! The scalar local limit has excess kurtosis whenever the local
mass is nonconstant. Its variance mixture is visible in the exact
second and fourth moments. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology ProbabilityTheory

namespace NHBandPoisson

local notation "Profile" => C(UnitAddCircle, ℝ)

theorem variance_sq_pos_of_nonneg {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {F : X → ℝ} (hF : Measurable F)
    (hPos : ∀ᵐ x ∂μ, 0 ≤ F x) (hFourth : Integrable (fun x ↦ (F x)^4) μ)
    (hVar : 0 < variance F μ) : 0 < variance (fun x ↦ (F x)^2) μ := by
  have hL : MemLp (fun x ↦ (F x)^2) 2 μ := by
    apply (memLp_two_iff_integrable_sq (hF.pow_const 2).aestronglyMeasurable).mpr
    simpa only [← pow_mul,show (2:ℕ)*2 = 4 by decide] using hFourth
  by_contra! hZero
  have h := ae_eq_integral_of_variance_eq_zero hL (hZero.antisymm (variance_nonneg _ _))
  let z := Real.sqrt (∫ x, (F x)^2 ∂μ)
  have hAE : F =ᵐ[μ] fun _ ↦ z := by
    filter_upwards [h,hPos] with x hx hp
    unfold z
    rw [← hx,Real.sqrt_sq hp]
  have hC : variance (fun _ : X ↦ z) μ = 0 := by
    rw [variance_eq_integral measurable_const.aemeasurable,integral_const,probReal_univ,one_smul]
    simp
  rw [variance_congr hAE,hC] at hVar
  exact lt_irrefl _ hVar

theorem mean_and_even_moments_circleMassTangent
    (P : ProbabilityMeasure Profile) (a : ℝ) (t : UnitAddCircle)
    (hNorm : Integrable (fun f : Profile ↦ ‖f‖^4) (P : Measure Profile)) :
    let c := a*Real.sqrt (3/2)
    let S := ((circleMassTangentJointLaw P a t).map Prod.snd : Measure ℝ)
    (∫ z, z ∂S) = 0 ∧
      (∫ z, z^2 ∂S) = c^2*(∫ f, (f t)^2 ∂(P : Measure Profile)) ∧
      (∫ z, z^4 ∂S) = 3*c^4*(∫ f, (f t)^4 ∂(P : Measure Profile)) := by
  intro c S
  let μ := (P : Measure Profile)
  let ν := gaussianReal 0 1
  let V := (circleMassTangentJointLaw P a t : Measure (Profile × ℝ))
  let B (p : Profile × ℝ) := (p.1,circleMassTangent a t p)
  let F (f : Profile) := f t
  have hB : Measurable B := (continuous_fst.prodMk (continuous_circleMassTangent a t)).measurable
  have hN₂ : Integrable (fun f : Profile ↦ ‖f‖^2) μ := by
    refine ((integrable_const (1:ℝ)).add hNorm).mono'
      (continuous_norm.fun_pow 2).aestronglyMeasurable (ae_of_all _ fun f ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _),Pi.add_apply]
    nlinarith only [sq_nonneg (‖f‖^2-1)]
  have hG := gaussianReal_centered_ordinary_moments 0 1
  have hGauss₂ : (∫ z, z^2 ∂ν) = 1 := by simpa only [sub_zero,NNReal.coe_one] using hG.2.2.1
  have hGauss₄ : (∫ z, z^4 ∂ν) = 3 := by
    simpa only [sub_zero,NNReal.coe_one,one_pow,mul_one] using hG.2.2.2.2
  have hL (p : ℕ) (hN : Integrable (fun f : Profile ↦ ‖f‖^(2*p)) μ) :
      (∫ z, z^(2*p) ∂S) = c^(2*p)*(∫ f, (F f)^(2*p) ∂μ)*(∫ z, z^(2*p) ∂ν) := by
    have h := (integrable_and_integral_circleMassTangentJointLaw_abs_pow_mul P a t (2*p)
      (1 : BoundedContinuousFunction Profile ℝ) hN).2
    have hAbs (x : ℝ) : |x|^(2*p) = x^(2*p) := by rw [pow_mul,pow_mul,sq_abs]
    have hOne (f : Profile) : (1 : BoundedContinuousFunction Profile ℝ) f = 1 := rfl
    simp only [hOne,one_mul,hAbs] at h
    change (∫ z, z^(2*p) ∂V.map Prod.snd) = _
    have hMeas : Measurable (fun z : ℝ ↦ z^(2*p)) := measurable_id.pow_const _
    rw [integral_map measurable_snd.aemeasurable hMeas.aestronglyMeasurable]
    change (∫ w, w.2^(2*p) ∂V) = _
    change (∫ w, w.2^(2*p) ∂V) = _ at h
    rw [h]
    change ((∫ f, (c*F f)^(2*p) ∂μ)*(∫ z, z^(2*p) ∂ν)) = _
    simp only [mul_pow,integral_const_mul]
  refine ⟨?_,?_,?_⟩
  · change (∫ z, z ∂((μ.prod ν).map B).map Prod.snd) = 0
    rw [Measure.map_map measurable_snd hB]
    have hMeas : Measurable (fun z : ℝ ↦ z) := measurable_id
    rw [integral_map (measurable_snd.comp hB).aemeasurable hMeas.aestronglyMeasurable]
    have hE : (fun p : Profile × ℝ ↦ (Prod.snd ∘ B) p) = fun p ↦ (c*F p.1)*p.2 := by
      funext p
      unfold F c
      change p.1 t*(a*(Real.sqrt (3/2)*p.2)) = _
      ring
    rw [hE,integral_prod_mul (μ := μ) (ν := ν) (fun f : Profile ↦ c*F f) (fun z : ℝ ↦ z),
      integral_id_gaussianReal,mul_zero]
  · simpa only [Nat.mul_one,hGauss₂,mul_one] using hL 1 (by simpa only [Nat.mul_one] using hN₂)
  · have h := hL 2 hNorm
    rw [hGauss₄] at h
    exact h.trans (by ring)

theorem circleMassTangent_excessKurtosis_and_not_isGaussian
    (P : ProbabilityMeasure Profile) {a : ℝ} (ha : 0 < a) (t : UnitAddCircle)
    (hNorm : Integrable (fun f : Profile ↦ ‖f‖^4) (P : Measure Profile))
    (hPos : ∀ᵐ f ∂(P : Measure Profile), 0 ≤ f t)
    (hVar : 0 < variance (fun f : Profile ↦ f t) (P : Measure Profile)) :
    let S := ((circleMassTangentJointLaw P a t).map Prod.snd : Measure ℝ)
    3*(∫ z, z^2 ∂S)^2 < ∫ z, z^4 ∂S ∧ ¬IsGaussian S := by
  intro S
  let μ := (P : Measure Profile)
  let c := a*Real.sqrt (3/2)
  let F (f : Profile) := f t
  have hF : Measurable F := (continuous_eval_const t).measurable
  have hFourth : Integrable (fun f ↦ (F f)^4) μ := by
    refine hNorm.mono' (hF.pow_const 4).aestronglyMeasurable (ae_of_all _ fun f ↦ ?_)
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (f.norm_coe_le_norm t) 4
  have h := variance_sq_pos_of_nonneg μ hF hPos hFourth hVar
  have hL : MemLp (fun f ↦ (F f)^2) 2 μ := by
    apply (memLp_two_iff_integrable_sq (hF.pow_const 2).aestronglyMeasurable).mpr
    simpa only [← pow_mul,show (2:ℕ)*2 = 4 by decide] using hFourth
  rw [← covariance_self hL.aemeasurable,covariance_eq_sub hL hL] at h
  have hE : (fun f ↦ (F f)^2) * (fun f ↦ (F f)^2) = fun f ↦ (F f)^4 := by
    funext f
    rw [Pi.mul_apply,← pow_add]
  rw [hE,← pow_two] at h
  obtain ⟨hZero,h₂,h₄⟩ := mean_and_even_moments_circleMassTangent P a t hNorm
  change (∫ z, z ∂S) = 0 at hZero
  change (∫ z, z^2 ∂S) = c^2*(∫ f, (F f)^2 ∂μ) at h₂
  change (∫ z, z^4 ∂S) = 3*c^4*(∫ f, (F f)^4 ∂μ) at h₄
  have hLt : 3*(∫ z, z^2 ∂S)^2 < ∫ z, z^4 ∂S := by
    rw [h₂,h₄]
    have hc : 0 < c := by dsimp [c]; positivity
    have hS := mul_pos (show 0 < 3*c^4 by positivity) h
    nlinarith only [hS]
  refine ⟨hLt,fun hG ↦ ?_⟩
  let _ : IsGaussian S := hG
  have hMap := (IsGaussian.hasGaussianLaw_id (μ := S)).map_eq_gaussianReal
  have hS : S = gaussianReal 0 (variance (id : ℝ → ℝ) S).toNNReal := by
    rw [Measure.map_id] at hMap
    change S = gaussianReal (∫ z, z ∂S) _ at hMap
    rwa [hZero] at hMap
  rw [hS] at hLt
  let v := (variance (id : ℝ → ℝ) S).toNNReal
  have hGm := gaussianReal_centered_ordinary_moments 0 v
  change 3*(∫ z, z^2 ∂gaussianReal 0 v)^2 < ∫ z, z^4 ∂gaussianReal 0 v at hLt
  have h₂' : (∫ z, z^2 ∂gaussianReal 0 v) = (v:ℝ) := by simpa only [sub_zero] using hGm.2.2.1
  have h₄' : (∫ z, z^4 ∂gaussianReal 0 v) = 3*(v:ℝ)^2 := by simpa only [sub_zero] using hGm.2.2.2.2
  rw [h₂',h₄'] at hLt
  exact lt_irrefl _ hLt

theorem circleMassTangent_excessKurtosis_of_critical_weakLimit
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hRatio : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ)) atTop (𝓝 ρ))
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hRadius : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(r n)^2) atTop (𝓝 0))
    (left : Bool) (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hSub : ∀ n, ∀ z ∈ U n, ‖z‖ ≤ r n)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    {R : ProbabilityMeasure C(unitInterval, ℝ)}
    (hWeak : Tendsto (fun n ↦ ringWindowScaledMassProbability (W := m n+2) (k n) left (U n))
      atTop (𝓝 R)) (t : UnitAddCircle) :
    let S := ((circleMassTangentJointLaw (R.map ringPeriodicPath) (Real.sqrt ρ) t).map Prod.snd : Measure ℝ)
    3*(∫ z, z^2 ∂S)^2 < ∫ z, z^4 ∂S ∧ ¬IsGaussian S := by
  obtain ⟨C,hC,hAC,_,hComp⟩ := exists_comparison_ringWindowScaledMassProbability_of_weakLimit
    m k hk hK hWidth hρ.le hRatio r hr hr' hRadius left U hU hSub hCount hWeak
  let a := Real.sqrt ρ
  let μ := (R : Measure C(unitInterval, ℝ))
  let P := R.map ringPeriodicPath
  let ν := (P : Measure Profile)
  let F (f : Profile) := f t
  let E (f : C(unitInterval, ℝ)) := f 0
  have hF : Measurable F := (continuous_eval_const t).measurable
  have hE : Measurable E := (continuous_eval_const (0:unitInterval)).measurable
  have hComparison (E : Set C(unitInterval, ℝ)) (hE : MeasurableSet E) := (hComp E hE).1
  have hBulk : ∀ᶠ n in atTop, ∀ z ∈ U n, ‖z‖ ≤ 1 :=
    Eventually.of_forall fun n z hz ↦ (hSub n z hz).trans (hr' n)
  have ha : 0 < a := Real.sqrt_pos.mpr hρ
  have hLoop := ae_ringWindowScaledMassProbability_weakLimit_one_eq_zero m k left U hWeak
  have hNorm (p : ℕ) := (integrable_massProfile_moments_of_normalizedBridge_comparison
    ha hC R hComparison p).1
  have hVar : 0 < variance E μ := by
    have hK₀ := (ringMassProfileCovariance_signs_of_windowWeakLimit m k hk hK left U hU
      hBulk hCount hWeak hρ hC hComparison).1
    have hMean := integral_eval_ringWindowScaledMassProbability_weakLimit_eq_one
      m k hk hK left U hU hBulk hCount hWeak ha hC hComparison (0:unitInterval)
    have he := ringMassProfileCovariance_apply R (hNorm 2) (0:unitInterval)
    rw [variance_eq_integral hE.aemeasurable,show (∫ f, E f ∂μ) = 1 from hMean]
    simpa only [E,he,pow_two] using hK₀
  let v : Ico (0:ℝ) (0+1) := AddCircle.equivIco 1 0 t
  let u : unitInterval := ⟨v.1,v.2.1,by simpa only [zero_add] using v.2.2.le⟩
  have hu : ((u:ℝ):UnitAddCircle) = t := AddCircle.coe_equivIco
  let e (f : C(unitInterval, ℝ)) := f u
  have hMarg (s : unitInterval) : μ.map (fun f ↦ f s) = μ.map E := by
    apply measure_map_eval_eq_of_circleEval_stationary R hLoop
    intro v
    simpa only [zero_add] using ringWindowScaledMassProbability_weakLimit_circleEval_shift
      m k hk hK left U hU hBulk hCount hWeak (fun _ : Unit ↦ (0:UnitAddCircle)) v
  have hEq : ν.map F = μ.map E := by
    change (μ.map ringPeriodicPath).map F = _
    rw [Measure.map_map hF continuous_ringPeriodicPath.measurable,← hMarg u]
    apply Measure.map_congr
    filter_upwards [hLoop] with f hf
    change ringPeriodicPath f t = f u
    rw [← hu,ringPeriodicPath_apply_coe_of_loop f hf u]
  have hVar' : 0 < variance F ν := by
    have hF' : variance (id : ℝ → ℝ) (ν.map F) = variance F ν :=
      variance_map measurable_id.aemeasurable hF.aemeasurable
    have hE' : variance (id : ℝ → ℝ) (μ.map E) = variance E μ :=
      variance_map measurable_id.aemeasurable hE.aemeasurable
    rw [hEq,hE'] at hF'
    exact hF' ▸ hVar
  have hPos : ∀ᵐ f ∂μ, E f ∈ Ici (0:ℝ) := by
    apply hAC.ae_le
    rw [ProbabilityMeasure.toMeasure_map]
    let G := unitIntervalNormalizedExponentialPath a
    have hG : Measurable G := (continuous_unitIntervalNormalizedExponentialPath a).measurable
    exact (ae_map_iff hG.aemeasurable (measurableSet_Ici.preimage hE)).mpr
      (ae_of_all _ fun f ↦ (unitIntervalNormalizedExponentialPath_pos a f 0).le)
  have hPos' : ∀ᵐ f ∂ν, 0 ≤ F f := by
    have h := (ae_map_iff hE.aemeasurable (measurableSet_Ici (a := (0:ℝ)))).mpr hPos
    rw [← hEq] at h
    exact (ae_map_iff hF.aemeasurable measurableSet_Ici).mp h
  exact circleMassTangent_excessKurtosis_and_not_isGaussian P ha t
    (integrable_norm_pow_map_ringPeriodicPath R 4 (hNorm 4)) hPos' hVar'

end NHBandPoisson
