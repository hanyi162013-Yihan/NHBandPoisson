module

public import NHBandPoisson.CrossoverSpatialAngularAbsoluteTransport
public import NHBandPoisson.CrossoverSpatialAngularCutoffCover
public import NHBandPoisson.CrossoverSpatialAngularTangentNormalization
public import NHBandPoisson.CrossoverCriticalPhysicalSchurIntegral
public import NHBandPoisson.CrossoverSpatialAngularEnergyTransfer
public import NHBandPoisson.CrossoverCriticalAngularEnergy

/-! The exact centered ordinary angular mass on the retained chart
is uniformly bounded in additive tangent units at positive critical time. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set Matrix
open scoped BigOperators ENNReal Topology Matrix.Norms.Operator

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "Ω[" k "," l "]" => (Fin (l+1) → G[k])

def crossoverCompactRetainedAngularMass (k l W : ℕ) (q G : ℝ) : ℝ≥0∞ :=
  ∫⁻ u : Ω[k+1,l] in {v | ∀ i, ginibreAngularStepEnergy (v i) < q},
    ENNReal.ofReal (∏ i, ‖(crossoverCompactAngularSiteOfIncrements u i).det‖^(W-(k+1))) *
      ENNReal.ofReal (Real.exp (G*ginibreTotalStepEnergy u))
    ∂ginibreClosedHaarIncrementMeasure (k+1) l

set_option maxHeartbeats 12000000 in
theorem exists_crossoverCompactRetainedAngularMass_le_tangent (k : ℕ)
    {τ G : ℝ} (hτ : 0 < τ) (hG : 0 ≤ G) (L W : ℕ → ℕ) (hL : Tendsto L atTop atTop)
    (hWide : Tendsto W atTop atTop) (hW : ∀ n, k+1 ≤ W n)
    (hRatio : Tendsto (fun n ↦ (L n+2:ℝ)/(W n:ℝ)) atTop (𝓝 τ)) :
    ∃ q C : ℝ, 0 < q ∧ 0 < C ∧ ∀ᶠ n in atTop,
      crossoverCompactRetainedAngularMass k (1+L n) (W n) q G ≤
        ENNReal.ofReal C*crossoverCompactAngularTangentVolume k (1+L n) (W n) := by
  let l n := 1+L n
  let w n := (W n:ℝ)
  let t n := (3/2:ℝ)*(w n)⁻¹
  let T := (3/2:ℝ)*τ
  have hW₀ n : 0 < W n := (Nat.succ_pos k).trans_le (hW n)
  have hw n : 0 < w n := Nat.cast_pos.mpr (hW₀ n)
  have ht n : 0 < t n := mul_pos (by norm_num) (inv_pos.mpr (hw n))
  have hT : 0 < T := by unfold T; positivity
  have ht₀ : Tendsto t atTop (𝓝 0) := by
    simpa only [t,w,mul_zero,Function.comp_def] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hWide : Tendsto w atTop atTop)).const_mul (3/2:ℝ)
  have hTime : Tendsto (fun n ↦ (L n+2:ℝ)*t n) atTop (𝓝 T) := by
    refine (hRatio.const_mul (3/2:ℝ)).congr fun n ↦ ?_
    unfold t w
    ring
  have hTime' : Tendsto (fun n ↦ (l n+1:ℝ)*t n) atTop (𝓝 T) :=
    hTime.congr fun n ↦ by unfold l; push_cast; ring
  have hl : Tendsto l atTop atTop := tendsto_atTop_mono (fun n ↦ by unfold l; omega) hL
  have hWidth : Tendsto (fun n ↦ w n*t n) atTop (𝓝 (3/2:ℝ)) := by
    refine tendsto_const_nhds.congr fun n ↦ ?_
    unfold t
    field_simp [(hw n).ne']
  have hScale (n : ℕ) : w n*(1-(0:ℝ))/3=(2*t n)⁻¹ := by
    unfold t
    field_simp [(hw n).ne'] <;> norm_num
  have hHeatTime (n : ℕ) : t n=1/(w n*(2*(1-(0:ℝ))/3)) := by
    unfold t
    field_simp [(hw n).ne']
    <;> ring
  have hq : (0:ℝ) ∈ Icc 0 0 := ⟨le_rfl,le_rfl⟩
  obtain ⟨R,hR,_,Htransport⟩ := exists_crossoverSpatialAngularAbsoluteTransport k zero_lt_one
  obtain ⟨a,ζ,ha,hζ,hHerm,hLog,_,X,hX,hTr,hSize,hPhysical,m,A,hm,hm',hA,hMem,_,_⟩ :=
    exists_tendsto_crossoverCompactBridge_logLikelihood_on_radius (k+1) (Nat.succ_pos k) hT
      le_rfl zero_lt_one (half_pos hR) L t w (fun _ ↦ 0) ht ht₀ (fun n ↦ (hw n).le)
      hTime hL hWidth hScale tendsto_const_nhds (fun _ ↦ hq) hq
  obtain ⟨e,B,he,hea,hB,Hmoment⟩ := exists_eventually_integral_sq_crossoverCompactChartLikelihood_le
    (k+1) (Nat.succ_pos k) hT le_rfl zero_lt_one hm.le hm' hA ha l t w (fun _ ↦ 0)
      ht ht₀ hw hTime' hl hWidth hScale (fun _ ↦ hq) ζ hζ hHerm hLog X hX hTr hMem
  obtain ⟨t₀,e₀,K,htSmall,he₀,he₀a,hK,Hpositive⟩ := exists_crossoverCompactChartLogAmplitude_envelope
    (Nat.succ_pos k) le_rfl zero_lt_one hm.le hm' hA ha ζ hHerm hLog
  obtain ⟨e₁,D,he₁,_,hD,Henergy⟩ := exists_crossoverSpatialAngularEnergyTransfer
    (k+1) (Nat.succ_pos k) ha hm.le hm' hA ζ (fun u hu ↦ (hLog u hu).1)
  obtain ⟨tE,C,hTE,hC,Hexp⟩ := exists_ginibreSpectralHeatBridge_total_energy_fixed_exp_le
    (k+1) (Nat.succ_pos k) (A:=2*(G*D)) (half_pos hT) (show T/2 ≤ T+1 by linarith) (by positivity)
  let ε := min e (min e₀ e₁)
  have hε : 0 < ε := lt_min he (lt_min he₀ he₁)
  obtain ⟨q,hq',Hcover⟩ := exists_crossoverSpatialAngularCutoffCover (k+1) hR hε
  obtain ⟨_,hMoment⟩ := Hmoment ε hε (min_le_left _ _)
  let F := max 1 (crossoverCompactTangentReturnFactor (k+1) T+1)
  have hF : 0 < F := zero_lt_one.trans_le (le_max_left _ _)
  have hReturn := tendsto_crossoverCompactTangentReturnFactor (k+1) hT (fun n ↦ (l n+1:ℝ)*t n) hTime'
  have hReturnBound := hReturn.eventually_le_const
    (show crossoverCompactTangentReturnFactor (k+1) T < F from
      (lt_add_one _).trans_le (le_max_right _ _))
  refine ⟨q,F*(Real.sqrt B*Real.sqrt C),hq',by positivity,?_⟩
  filter_upwards [ht₀.eventually_le_const htSmall,hMoment,hReturnBound,ht₀.eventually_le_const hTE,
    hTime'.eventually_const_le (show T/2<T by linarith),hTime'.eventually_le_const (lt_add_one T)]
    with n hn hMn hFn htEn hTLo hTHi
  let cut := ginibreAngularHeatCutoff (k:=k+1) (I:=Fin (l n+1)) ε
  let μ := ginibreClosedHaarIncrementMeasure (k+1) (l n)
  let ν := ginibreSpectralHeatBridge (k+1) (t n) (l n)
  let E := @ginibreProductExponential (k+1) (Fin (l n+1)) _
  let d := crossoverCompactCyclicLinearJacobian (k+1) (l n) 0*(ginibreHeatGaussianPrefactor (k+1) (t n))^(l n+1)
  let Z (u : Ω[k+1,l n]) := crossoverCompactChartLogAmplitude (t n) (w n) 0 (X n u) (ζ ∘ u) u
  let P := ginibreSpectralHeatKernel (k+1) ((l n+1:ℝ)*t n) 1
  let Θ := crossoverCompactAngularTangentVolume k (l n) (W n)
  let ρ := ginibreAngularAbsoluteLikelihood cut Z
  let g (u : Ω[k+1,l n]) := ENNReal.ofReal (Real.exp (G*ginibreTotalStepEnergy u))
  let gHeat (u : Ω[k+1,l n]) := ENNReal.ofReal (Real.exp ((G*D)*ginibreTotalStepEnergy u))
  have hg : Measurable g := ((measurable_ginibreTotalStepEnergy _ _).const_mul _).exp.ennreal_ofReal
  have hgHeat : Measurable gHeat := ((measurable_ginibreTotalStepEnergy _ _).const_mul _).exp.ennreal_ofReal
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_ginibreSpectralHeatBridge _ (ht n) _
  have hCut₀ u : 0 ≤ cut u := (ginibreAngularHeatCutoff_mem_Icc ε u).1
  have hZero u (hu : ∃ i, ε ≤ ginibreAngularStepEnergy (u i)) : cut u = 0 := by
    obtain ⟨i,hi⟩ := hu
    exact ginibreAngularHeatCutoff_eq_zero hε u i hi
  have hPos u (hu : cut u ≠ 0) : 0 < crossoverCompactCyclicHaarJacobian 0 (X n u) ∧
      ∀ i, 0 < ginibreUnitaryHeatReal (k+1) (t n) (u i) := by
    have hSmall i : ginibreAngularStepEnergy (u i) < e₀ :=
      (lt_of_not_ge fun h ↦ hu (hZero u ⟨i,h⟩)).trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have h := Hpositive (l n) (ht n) hn (hw n).le hq (hScale n) (X n u) u hSmall (hTr n u) (hMem n u)
    exact ⟨h.1,h.2.1⟩
  obtain ⟨f,hf,_,hOn,hMap⟩ := Htransport (l n) (W n) (hW n) (ht n) ζ (X n)
    hζ (hX n) hHerm (fun u hu ↦ (hLog u (hu.trans_le ((min_le_left _ _).trans hea))).2)
    (hSize n) (hTr n) (hPhysical n) cut (continuous_ginibreAngularHeatCutoff ε) hCut₀ hZero hPos
  have hZ : Measurable Z := measurable_crossoverCompactChartLogAmplitude_comp (t n) (w n) 0 (X n)
    (fun u ↦ ζ ∘ u) id (hX n) (measurable_pi_iff.mpr fun i ↦ hζ.comp (measurable_pi_apply i)) measurable_id (hTr n)
  have hρ : Measurable ρ := measurable_ginibreAngularAbsoluteLikelihood cut Z
    (continuous_ginibreAngularHeatCutoff ε).measurable hZ
  have hSq : (∫⁻ u, (ρ u)^2 ∂ν) ≤ ENNReal.ofReal B :=
    lintegral_ginibreAngularAbsoluteLikelihood_sq_le_of_clipped ν hε Z hMn.1 hMn.2
  have hMomentE : (∫⁻ u, gHeat u^2 ∂ν) ≤ ENNReal.ofReal C := by
    have h := Hexp (ht n) htEn (l n) (by unfold l; omega) hTLo hTHi
    refine (lintegral_congr fun u ↦ ?_).le.trans h
    dsimp only [gHeat]
    rw [← ENNReal.ofReal_pow (Real.exp_nonneg _),← Real.exp_nat_mul]
    norm_num [mul_assoc]
  have hWeighted :
      (∫⁻ u, g (E (X n u)) ∂ν.withDensity ρ) ≤ ENNReal.ofReal (Real.sqrt B*Real.sqrt C) := by
    have hClipped : Measurable (fun u ↦ g (E (X n u))) :=
      hg.comp (continuous_ginibreProductExponential.measurable.comp (hX n))
    rw [lintegral_withDensity_eq_lintegral_mul ν hρ hClipped]
    have hDom : (∫⁻ u, ρ u*g (E (X n u)) ∂ν) ≤ ∫⁻ u, ρ u*gHeat u ∂ν := by
      apply lintegral_mono
      intro u
      by_cases hu : cut u = 0
      · simp [ρ,ginibreAngularAbsoluteLikelihood,hu]
      · have hCut' i : ginibreAngularStepEnergy (u i) < e₁ :=
          (lt_of_not_ge fun h ↦ hu (hZero u ⟨i,h⟩)).trans_le ((min_le_right _ _).trans (min_le_right _ _))
        have hE := Henergy u (X n u) hCut' (hMem n u)
        have h : G*ginibreTotalStepEnergy (E (X n u)) ≤ (G*D)*ginibreTotalStepEnergy u := by
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hE hG
        exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr h))
    have hCS := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two hρ.aemeasurable hgHeat.aemeasurable
    have hp (v : ℝ≥0∞) : v^(2:ℝ)=v^2 := ENNReal.rpow_natCast _ 2
    simp only [Pi.mul_apply,hp,one_div] at hCS
    refine (hDom.trans hCS).trans ((mul_le_mul'
      (ENNReal.rpow_le_rpow hSq (by norm_num)) (ENNReal.rpow_le_rpow hMomentE (by norm_num))).trans_eq ?_)
    rw [ENNReal.ofReal_mul (Real.sqrt_nonneg B),Real.sqrt_eq_rpow,Real.sqrt_eq_rpow]
    simp only [one_div,ENNReal.ofReal_rpow_of_nonneg hB.le (by positivity : 0 ≤ (2:ℝ)⁻¹),
      ENNReal.ofReal_rpow_of_nonneg hC.le (by positivity : 0 ≤ (2:ℝ)⁻¹)]
  have hForm : P*ENNReal.ofReal d⁻¹ = Θ*ENNReal.ofReal (crossoverCompactTangentReturnFactor (k+1) ((l n+1:ℝ)*t n)) := by
    let s := (l n+1:ℝ)*t n
    have hs : 0 < s := mul_pos (by positivity) (ht n)
    have hd : 0 < d := mul_pos (crossoverCompactCyclicLinearJacobian_pos le_rfl zero_lt_one)
      (pow_pos (ginibreHeatGaussianPrefactor_pos _ _ (ht n)) _)
    have h₀ := ginibreUnitarySpectralHeatPeak_pos (k+1) s hs
    have h₁ := ginibreHeatGaussianPrefactor_pos (k+1) s hs
    change ginibreSpectralHeatKernel (k+1) s 1*ENNReal.ofReal d⁻¹ =
      crossoverCompactAngularTangentVolume k (l n) (W n)*ENNReal.ofReal (crossoverCompactTangentReturnFactor (k+1) s)
    rw [ginibreSpectralHeatKernel_one _ hs, crossoverCompactAngularTangentVolume_eq_ofReal_gaussianVolume k _ _ (hW₀ n),
      ginibreAngularGaussianVolume_eq_heatPrefactors _ _ le_rfl zero_lt_one (hw n) (hHeatTime n),
      crossoverCompactTangentReturnFactor_eq_heatRatio _ hs,← ENNReal.ofReal_mul h₀.le,← ENNReal.ofReal_mul (by positivity)]
    congr 1
    change _ * _ = (ginibreHeatGaussianPrefactor (k+1) s/d)*_
    field_simp [h₁.ne',hd.ne']
  have hSet : MeasurableSet {u : Ω[k+1,l n] | ∀ i, ginibreAngularStepEnergy (u i) < q} := by
    rw [show {u : Ω[k+1,l n] | ∀ i, ginibreAngularStepEnergy (u i) < q} =
      ⋂ i, {u | ginibreAngularStepEnergy (u i) < q} by ext u; simp]
    exact MeasurableSet.iInter fun i ↦ measurableSet_lt
      (measurable_ginibreAngularStepEnergy.comp (measurable_pi_apply i)) measurable_const
  calc
    _ ≤ ∫⁻ u, ENNReal.ofReal (f u)*g u ∂μ := by
      unfold crossoverCompactRetainedAngularMass
      have hSub : {u : Ω[k+1,l n] | ∀ i, ginibreAngularStepEnergy (u i) < q} ⊆ univ := subset_univ _
      have hDom := lintegral_mono_set (μ := μ) (f := fun u ↦ ENNReal.ofReal (f u)*g u) hSub
      rw [Measure.restrict_univ] at hDom
      refine (setLIntegral_mono' hSet fun u hu ↦ ?_).trans hDom
      obtain ⟨v,hv,hEv,hCut⟩ := Hcover (l n) u hu
      change _*g u ≤ _*g u
      rw [← hEv,hOn v hv]
      unfold cut
      rw [hCut,one_mul]
    _ = ∫⁻ u, g u ∂μ.withDensity (fun u ↦ ENNReal.ofReal (f u)) :=
      (lintegral_withDensity_eq_lintegral_mul μ hf.measurable.ennreal_ofReal hg).symm
    _ = (P*ENNReal.ofReal d⁻¹)*(∫⁻ u, g (E (X n u)) ∂ν.withDensity ρ) := by
      rw [hMap,lintegral_smul_measure,lintegral_map hg
        (continuous_ginibreProductExponential.measurable.comp (hX n))]
      rfl
    _ ≤ ENNReal.ofReal (F*(Real.sqrt B*Real.sqrt C))*Θ := by
      rw [hForm]
      refine (mul_le_mul' (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hFn)) hWeighted).trans_eq ?_
      rw [mul_assoc Θ, ← ENNReal.ofReal_mul hF.le]
      ac_rfl

end NHBandPoisson
