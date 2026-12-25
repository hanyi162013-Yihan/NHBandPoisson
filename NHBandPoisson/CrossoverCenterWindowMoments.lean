module

public import NHBandPoisson.CrossoverCenterPointProcess
public import NHBandPoisson.ProbabilityVariationMomentLimit
public import NHBandPoisson.PlanarVagueBorelMass
public import NHBandPoisson.OriginExpectedDiskCount
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! Bounded-window total variation and the uniform exponential count
bound also give convergence of polynomially bounded observables. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

private theorem pow_natCast_le_factorial_mul_five_pow (j k : ℕ) :
    (k:ℝ)^j≤(j.factorial:ℝ)*(5:ℝ)^k := by
  have hExp : Real.exp (k:ℝ)≤(5:ℝ)^k := by
    rw [← mul_one (k:ℝ),Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_nonneg _) (Real.exp_one_lt_d9.le.trans (by norm_num)) _
  have h := (div_le_iff₀ (show 0<(j.factorial:ℝ) by positivity)).mp
    (Real.pow_div_factorial_le_exp (k:ℝ) (Nat.cast_nonneg k) j)
  exact (h.trans (mul_le_mul_of_nonneg_right hExp (by positivity))).trans_eq (mul_comm _ _)

theorem IsCrossoverCenterPointProcess.integrable_sq_and_tendsto_integral_window
    {τ : ℝ} (hτ : 0<τ) {ν : ProbabilityMeasure PlanarVagueMeasure} (hν : IsCrossoverCenterPointProcess τ ν)
    (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(((1+k n:ℕ):ℝ))) atTop (𝓝 τ))
    {B : Set ℂ} (hB : MeasurableSet B) (hBound : Bornology.IsBounded B)
    {f : PlanarVagueMeasure→ℝ} (hf : Measurable f) (hf₀ : ∀ p,0≤f p)
    (j : ℕ) {M : ℝ}
    (hF : ∀ p : WindowConfigurationState,f (FinitePlanarPoisson.configuration p)≤M*(p.1:ℝ)^j) :
    let U (p : PlanarVagueMeasure) := p.restrict B
    Integrable (fun p ↦ f p^2) ((ν:Measure PlanarVagueMeasure).map U) ∧
      Tendsto (fun n ↦ ∫ p,f p ∂(crossoverCenterSpectralLaw (l n) (k n):Measure PlanarVagueMeasure).map U)
        atTop (𝓝 (∫ p,f p ∂(ν:Measure PlanarVagueMeasure).map U)) := by
  intro U
  let μ n := bandWindowStateLaw (matrixLaw (1+k n) (l n+1)) (Real.sqrt ((l n+1:ℝ)*(1+k n:ℕ))) 0 B
  let : ∀ n,IsProbabilityMeasure (μ n) := fun n ↦ bandWindowStateLaw_isProbabilityMeasure _ _ _ hB
  let P n := (μ n).map FinitePlanarPoisson.configuration
  let Q := (ν:Measure PlanarVagueMeasure).map U
  have hMap (n : ℕ) : (crossoverCenterSpectralLaw (l n) (k n):Measure PlanarVagueMeasure).map U=P n :=
    crossoverCenterSpectralLaw_map_restrict _ _ hB
  have hTV := (hν l k hl hk hRatio).2 hB hBound
  change Tendsto (fun n ↦ tvDist ((crossoverCenterSpectralLaw (l n) (k n):Measure PlanarVagueMeasure).map U) Q)
    atTop (𝓝 0) at hTV
  simp_rw [hMap] at hTV ⊢
  obtain ⟨_,_,_,C,hCount⟩ := crossoverCenterWindowFactorialData l k hl hk hτ hRatio hB hBound
  let R := M^2*((2*j).factorial:ℝ)
  let g (p : WindowConfigurationState) := f (FinitePlanarPoisson.configuration p)^2
  let h (p : WindowConfigurationState) := (5:ℝ)^p.1
  have hMeas : Measurable g := (hf.comp FinitePlanarPoisson.continuous_configuration.measurable).pow_const 2
  have hPoint (p : WindowConfigurationState) : g p≤R*h p := by
    calc
      _ ≤ (M*(p.1:ℝ)^j)^2 := pow_le_pow_left₀ (hf₀ _) (hF p) 2
      _ = M^2*(p.1:ℝ)^(2*j) := by rw [mul_pow,pow_mul']
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_left (pow_natCast_le_factorial_mul_five_pow (2*j) p.1) (sq_nonneg M)
        unfold R h
        simpa only [mul_assoc] using hh
  have hInt (n : ℕ) : Integrable g (μ n) := ((hCount n).1.const_mul R).mono'
    hMeas.aestronglyMeasurable (.of_forall fun p ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hPoint p)
  have hSq (n : ℕ) : Integrable (fun p ↦ f p^2) (P n) :=
    (integrable_map_measure (hf.pow_const 2).aestronglyMeasurable
      FinitePlanarPoisson.continuous_configuration.measurable.aemeasurable).mpr (hInt n)
  have hBound (n : ℕ) :
      (∫ p,f p^2 ∂P n)≤R*C := by
    unfold P
    rw [integral_map FinitePlanarPoisson.continuous_configuration.measurable.aemeasurable
      (hf.pow_const 2).aestronglyMeasurable]
    refine (integral_mono (hInt n) ((hCount n).1.const_mul R) hPoint).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hCount n).2 (by unfold R; positivity)
  have hLim := integrable_sq_and_tendsto_integral_of_tvDist_of_square_bound P Q hTV hf hf₀ hSq hBound
  exact ⟨hLim.1,hLim.2.2⟩

theorem crossoverConfiguration_real_univ (p : WindowConfigurationState) :
    (FinitePlanarPoisson.configuration p).measure.real univ=(p.1:ℝ) := by
  unfold Measure.real
  rw [FinitePlanarPoisson.measure_configuration,Measure.finsetSum_apply _ _ _]
  simp

theorem integral_crossoverCenterSpectralLaw_restrict_mass (l k : ℕ)
    {B : Set ℂ} (hB : MeasurableSet B) :
    let s := Real.sqrt ((l+1:ℝ)*(1+k:ℕ))
    (∫ p : PlanarVagueMeasure,p.measure.real univ
      ∂(crossoverCenterSpectralLaw l k:Measure PlanarVagueMeasure).map (fun p ↦ p.restrict B)) =
        (expectedSpectrum (matrixLaw (1+k) (l+1))).real ((fun z : ℂ ↦ (s:ℂ)*(z-0)) ⁻¹' B) := by
  intro s
  let f (p : PlanarVagueMeasure) := p.measure.real univ
  have hf : Measurable f := ENNReal.measurable_toReal.comp
    (PlanarVagueMeasure.measurable_borelMass MeasurableSet.univ)
  have hZ := measurable_scaledBandEigenvalues (W:=1+k) (L:=l+1) s 0
  let Y (A : BandMatrix (1+k) (l+1)) : WindowConfigurationState :=
    FinitePlanarPoisson.windowState B (fun j ↦ (s:ℂ)*(orderedEigenvalues A j-0))
  have hY : Measurable Y := (FinitePlanarPoisson.measurable_windowState hB).comp hZ
  have hn : Measurable (fun q : WindowConfigurationState ↦ (q.1:ℝ)) :=
    (measurable_of_countable (fun n : ℕ ↦ (n:ℝ))).comp measurable_fst
  change (∫ p,f p ∂(crossoverCenterSpectralLaw l k:Measure PlanarVagueMeasure).map (fun p ↦ p.restrict B))=_
  rw [crossoverCenterSpectralLaw_map_restrict l k hB,
    integral_map FinitePlanarPoisson.continuous_configuration.measurable.aemeasurable hf.aestronglyMeasurable]
  change (∫ p : WindowConfigurationState,(FinitePlanarPoisson.configuration p).measure.real univ
    ∂bandWindowStateLaw (matrixLaw (1+k) (l+1)) s 0 B)=_
  simp_rw [crossoverConfiguration_real_univ]
  change (∫ p : WindowConfigurationState,(p.1:ℝ) ∂(matrixLaw (1+k) (l+1)).map Y)=_
  let D := (fun z : ℂ ↦ (s:ℂ)*(z-0)) ⁻¹' B
  have hD : MeasurableSet D := (measurable_const.mul (measurable_id.sub_const 0)) hB
  change _=(expectedSpectrum (matrixLaw (1+k) (l+1))).real D
  rw [integral_map hY.aemeasurable hn.aestronglyMeasurable,
    expectedSpectrum_real_eq_integral_eigenvalueCountIn D hD]
  apply integral_congr_ae
  exact .of_forall fun A ↦ by
    change ((Y A).1:ℝ)=_
    unfold Y
    rw [FinitePlanarPoisson.windowState_count]
    exact (eigenvalueCountIn_unfolded_window_preimage s 0 B A).symm

theorem IsCrossoverCenterPointProcess.memLp_windowMass
    {τ : ℝ} (hτ : 0<τ) {ν : ProbabilityMeasure PlanarVagueMeasure} (hν : IsCrossoverCenterPointProcess τ ν)
    {B : Set ℂ} (hB : MeasurableSet B) (hBound : Bornology.IsBounded B) :
    MemLp (fun p : PlanarVagueMeasure ↦ p.measure.real B) 2 (ν:Measure PlanarVagueMeasure) := by
  obtain ⟨L,hL,hRatio⟩ := crossoverCenterCanonicalLimit_aspectSchedule 0 hτ
  let l n := 1+L n
  have hl : Tendsto l atTop atTop := tendsto_atTop_mono (fun _ ↦ Nat.le_add_left _ _) hL
  have hA : Tendsto (fun n ↦ (l n+1:ℝ)/(((1+id n:ℕ):ℝ))) atTop (𝓝 τ) := by
    simpa only [l,Nat.cast_add,Nat.cast_one,Nat.zero_add,id_eq] using hRatio
  let f (p : PlanarVagueMeasure) := p.measure.real univ
  have hf : Measurable f :=
    ENNReal.measurable_toReal.comp (PlanarVagueMeasure.measurable_borelMass MeasurableSet.univ)
  have hf₀ (p : PlanarVagueMeasure) : 0≤f p := ENNReal.toReal_nonneg
  have hF (p : WindowConfigurationState) : f (FinitePlanarPoisson.configuration p)≤1*(p.1:ℝ)^1 := by
    change (FinitePlanarPoisson.configuration p).measure.real univ≤_
    rw [crossoverConfiguration_real_univ,pow_one,one_mul]
  obtain ⟨hInt,_⟩ := hν.integrable_sq_and_tendsto_integral_window hτ l id hl tendsto_id hA hB hBound
    hf hf₀ 1 hF
  let U (p : PlanarVagueMeasure) := p.restrict B
  have hU : Measurable U := PlanarVagueMeasure.measurable_restrict hB
  have hI := (integrable_map_measure (hf.pow_const 2).aestronglyMeasurable hU.aemeasurable).mp hInt
  have hComp (p : PlanarVagueMeasure) : f (U p)=p.measure.real B := by
    change (p.measure.restrict B).real univ=p.measure.real B
    rw [Measure.real,Measure.real,Measure.restrict_apply_univ]
  have hm : Measurable (fun p : PlanarVagueMeasure ↦ p.measure.real B) :=
    ENNReal.measurable_toReal.comp (PlanarVagueMeasure.measurable_borelMass hB)
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2
  change Integrable (fun p ↦ (f (U p))^2) _ at hI
  simpa only [hComp] using hI

end NHBandPoisson
