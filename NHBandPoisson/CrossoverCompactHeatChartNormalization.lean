module

public import NHBandPoisson.CrossoverCompactHeatChartFirstOrder

/-! The first-order difference of the compact heat density has
vanishing integral because the chart omits only second-order heat mass. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "H[" k "]" => complexUnitaryHaar (Fin k)
local notation "V[" k "]" => (Fin k×Fin k→ℝ)

theorem exists_norm_integral_crossoverCompactHeatChartFirstOrder_le (k : ℕ) (hk : 0<k) :
    ∃ r₀>0,∀ {r : ℝ},0<r → r≤r₀ → ∃ T C : ℝ,0<T ∧ 0<C ∧ ∀ {t : ℝ},0<t → t≤T →
      let γ := Measure.pi (fun _ : Fin k×Fin k ↦ gaussianReal 0 1)
      Integrable (crossoverCompactHeatChartFirstOrder t r) γ →
      ‖∫ x : V[k],crossoverCompactHeatChartFirstOrder t r x ∂γ‖≤C*t := by
  obtain ⟨r₀,hr₀,hLaw⟩ := exists_lintegral_crossoverCompactHeatStep_eq_gaussian_chart k
  obtain ⟨S,s,A,hS,hs,hA,hLog⟩ := exists_crossoverCompactHeatGaussianDensity_log_le k
  refine ⟨min r₀ s,lt_min hr₀ hs,?_⟩
  intro r hr hr'
  obtain ⟨T,C,hT,hC,hTail⟩ := exists_crossoverCompactHeatChart_tail_le k hk hr
  refine ⟨min S T,C,lt_min hS hT,hC,?_⟩
  intro t ht ht' γ hFInt
  let D := crossoverCompactHeatGaussianChart (k:=k) t r
  let F := crossoverCompactHeatChartFirstOrder (k:=k) t r
  let A₀ := {x : V[k] | t*(∑ p,x p^2)<r}
  let e := ginibreHermitianCoordinateExp ∘ crossoverCompactHeatCoordinates (k:=k) t
  let η := H[k].withDensity (ginibreSpectralHeatKernel k t)
  let : IsProbabilityMeasure η := isProbabilityMeasure_ginibreSpectralHeatStep k t ht
  obtain ⟨hSet,_,hI⟩ := hLaw r (hr'.trans (min_le_left _ _)) t ht
  have hD₀ (x : V[k]) : 0≤D x := by
    dsimp only [D,crossoverCompactHeatGaussianChart]
    split_ifs with hx
    · exact (hLog t ht (ht'.trans (min_le_left _ _)) x (hx.trans_le (hr'.trans (min_le_right _ _)))).1.le
    · exact le_rfl
  have hD : D=fun x ↦ t*F x+1 := by
    funext x
    change D x=t*((D x-1)/t)+1
    field_simp [ht.ne']
    ring
  have hDInt : Integrable D γ := hD.symm ▸ (hFInt.const_mul t).add (integrable_const 1)
  have hA₀ : MeasurableSet A₀ := by
    change MeasurableSet {x : V[k] | t*(∑ p,x p^2)<r}
    refine measurableSet_lt ?_ measurable_const
    exact (Finset.measurable_fun_sum _ fun p _ ↦ (measurable_pi_apply p).pow_const 2).const_mul t
  have heq (x : V[k]) : ENNReal.ofReal (D x)=
      A₀.indicator (fun z ↦ ENNReal.ofReal (crossoverCompactHeatGaussianDensity t z)) x := by
    by_cases h : x∈A₀
    · rw [indicator_of_mem h]
      exact congrArg ENNReal.ofReal (ite_eq_left h)
    · rw [indicator_of_notMem h]
      exact (congrArg ENNReal.ofReal (ite_eq_right h)).trans ENNReal.ofReal_zero
  have hMass : (∫ x,D x ∂γ)=η.real (e '' A₀) := by
    have h := hI (fun _ ↦ (1:ℝ≥0∞)) measurable_const
    have hl : (∫⁻ x,ENNReal.ofReal (D x) ∂γ)=η (e '' A₀) := by
      change (∫⁻ _u in e '' A₀,(1:ℝ≥0∞) ∂η)=
        ∫⁻ x in A₀,ENNReal.ofReal (crossoverCompactHeatGaussianDensity t x)*1 ∂γ at h
      rw [lintegral_const,one_mul,Measure.restrict_apply_univ] at h
      simp only [mul_one] at h
      simp_rw [heq]
      rw [lintegral_indicator hA₀,← h]
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hD₀) hDInt.aestronglyMeasurable,hl]
    rfl
  have hTail' : η.real ((e '' A₀)ᶜ)≤C*t^2 := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hTail ht (ht'.trans (min_le_right _ _)))
    rwa [ENNReal.toReal_ofReal (by positivity)] at h
  have hF : (∫ x,F x ∂γ)= -η.real ((e '' A₀)ᶜ)/t := by
    change (∫ x,(D x-1)/t ∂γ)=_
    rw [integral_div,integral_sub hDInt (integrable_const _),integral_const,probReal_univ,one_smul,
      hMass,probReal_compl_eq_one_sub hSet]
    ring
  rw [hF,Real.norm_eq_abs,abs_div,abs_of_pos ht,abs_neg,abs_of_nonneg measureReal_nonneg]
  exact (div_le_iff₀ ht).mpr (hTail'.trans_eq (by ring))

theorem integrable_and_integral_crossoverCompactStandardHaarQuadratic_gaussian (k : ℕ) (hk : 0<k) :
    let γ := Measure.pi (fun _ : Fin k×Fin k ↦ gaussianReal 0 1)
    Integrable (crossoverCompactStandardHaarQuadratic k) γ ∧
    (∫ x,crossoverCompactStandardHaarQuadratic k x ∂γ)= -2*crossoverCompactHeatTimeCoefficient k := by
  intro γ
  let E (x : V[k]) := ∑ p,x p^2
  have hE (x : V[k]) : 0≤E x := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hELp : MemLp E 2 γ := by
    have h (i : Fin k×Fin k) : MemLp (fun x : V[k] ↦ x i^2) 2 γ :=
      (memLp_sq_gaussianReal_zero 1).comp_measurePreserving (measurePreserving_eval _ i)
    simpa only [E,Finset.sum_apply] using memLp_finsetSum (s:=Finset.univ) (fun i _ ↦ h i)
  have hEInt := hELp.integrable (by norm_num : (1:ℝ≥0∞)≤2)
  let Q := crossoverCompactStandardHaarQuadratic k
  let D := iteratedFDeriv ℝ 2 (Real.log ∘ @ginibreExponentialChartDensity k) (0:V[k])
  have hQ : Continuous Q := by
    have hU : Continuous (fun x : V[k] ↦ fun _ : Fin 2 ↦ crossoverCompactHeatCoordinates 1 x) :=
      continuous_pi fun _ ↦ continuous_crossoverCompactHeatCoordinates 1
    exact continuous_const.mul (D.cont.comp hU)
  have hQInt : Integrable Q γ := by
    refine (hEInt.const_mul (‖D‖/2)).mono' hQ.measurable.aestronglyMeasurable ?_
    exact ae_of_all _ fun x ↦ by
      have h := pow_le_pow_left₀ (norm_nonneg _) (norm_crossoverCompactHeatCoordinates_le (1:ℝ) x) 2
      rw [Real.sqrt_one,one_mul,Real.sq_sqrt (hE x)] at h
      rw [Real.norm_eq_abs]
      exact (abs_crossoverCompactHaarLogQuadratic_le (crossoverCompactHeatCoordinates 1 x)).trans
        (mul_le_mul_of_nonneg_left h (by positivity))
  refine ⟨hQInt,?_⟩
  obtain ⟨T,r₀,C,hT,hr₀,hC,hBound⟩ := exists_ae_bound_crossoverCompactHeatChartFirstOrder k
  obtain ⟨r₁,hr₁,hMass⟩ := exists_norm_integral_crossoverCompactHeatChartFirstOrder_le k hk
  let r := min r₀ r₁
  have hr : 0<r := lt_min hr₀ hr₁
  obtain ⟨S,B,hS,hB,hZero⟩ := hMass hr (min_le_right _ _)
  let t (n : ℕ) : ℝ := 1/(n+1:ℝ)
  have ht (n : ℕ) : 0<t n := by unfold t; positivity
  have ht₀ : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let F n := crossoverCompactHeatChartFirstOrder (k:=k) (t n) r
  let L (x : V[k]) := crossoverCompactHeatTimeCoefficient k+crossoverCompactStandardHeatQuadratic k x+Q x
  let M (x : V[k]) := (2*C+r⁻¹)*(1+E x)
  have hM : Integrable M γ := ((integrable_const 1).add hEInt).const_mul _
  have hFMeas (n : ℕ) : AEStronglyMeasurable (F n) γ :=
    (measurable_crossoverCompactHeatChartFirstOrder _ _).aestronglyMeasurable
  have hUp : ∀ᶠ n in atTop,∀ᵐ x ∂γ,‖F n x‖≤M x := by
    filter_upwards [ht₀.eventually_le_const hT] with n hn
    exact ae_of_all _ fun x ↦ hBound (ht n) hn hr (min_le_left _ _) x
  have hLim : Tendsto (fun n ↦ ∫ x,F n x ∂γ) atTop (𝓝 (∫ x,L x ∂γ)) :=
    tendsto_integral_filter_of_dominated_convergence M (Eventually.of_forall hFMeas) hUp hM
      (ae_of_all _ fun x ↦ tendsto_crossoverCompactHeatChartFirstOrder x t ht ht₀ hr)
  have hToZero : Tendsto (fun n ↦ ∫ x,F n x ∂γ) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (show Tendsto (fun n ↦ B*t n) atTop (𝓝 0) from by
      simpa only [mul_zero] using ht₀.const_mul B)
    filter_upwards [ht₀.eventually_le_const hS,hUp] with n hn hUn
    exact hZero (ht n) hn (hM.mono' (hFMeas n) hUn)
  have hMean := tendsto_nhds_unique hLim hToZero
  obtain ⟨hHeatLp,hHeatMean⟩ := memLp_and_integral_crossoverCompactStandardHeatQuadratic_gaussian k
  have hHeatInt : Integrable (crossoverCompactStandardHeatQuadratic k) γ :=
    hHeatLp.integrable (by norm_num : (1:ℝ≥0∞)≤2)
  have hTimeInt : Integrable (fun _ : V[k] ↦ crossoverCompactHeatTimeCoefficient k) γ := integrable_const _
  have hSumInt : Integrable (fun x ↦ crossoverCompactHeatTimeCoefficient k+crossoverCompactStandardHeatQuadratic k x) γ :=
    hTimeInt.add hHeatInt
  change (∫ x,crossoverCompactStandardHeatQuadratic k x ∂γ)=crossoverCompactHeatTimeCoefficient k at hHeatMean
  dsimp only [L] at hMean
  rw [integral_add hSumInt hQInt,integral_add hTimeInt hHeatInt,
    integral_const,probReal_univ,one_smul,hHeatMean] at hMean
  change (∫ x,Q x ∂γ)=_
  linarith only [hMean]

end NHBandPoisson
