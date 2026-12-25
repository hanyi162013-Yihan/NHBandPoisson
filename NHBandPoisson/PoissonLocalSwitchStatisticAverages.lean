module

public import NHBandPoisson.PoissonLineSwitchSeparation
public import NHBandPoisson.BoundedTestVariation
public import NHBandPoisson.NonnegativeMixingAverages

/-! Bounded measurable functions of fixed-length switch windows
have summable covariance and satisfy a strong law. -/

@[expose] public noncomputable section

open Function Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal Topology ProbabilityTheory Matrix

namespace NHBandPoisson.PlanarPoissonSample

private theorem memLp_of_unitInterval {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → ℝ} (hf : Measurable f)
    (h₀ : ∀ x, 0 ≤ f x) (h₁ : ∀ x, f x ≤ 1) : MemLp f 2 μ :=
  MemLp.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ fun x ↦
    (Real.norm_of_nonneg (h₀ x)).symm ▸ h₁ x)

set_option maxHeartbeats 8000000 in
theorem abs_covariance_poissonLocalLineSwitchStatistic_le
    (a b : ℝ) {r : ℝ} (hr : 1 ≤ r) {F G : Measure ℝ → ℝ} (hF : Measurable F) (hG : Measurable G)
    (hF₀ : ∀ x, 0 ≤ F x) (hF₁ : ∀ x, F x ≤ 1) (hG₀ : ∀ x, 0 ≤ G x) (hG₁ : ∀ x, G x ≤ 1) :
    |cov[F ∘ poissonLocalLineSwitchMeasure a r,G ∘ poissonLocalLineSwitchMeasure b r;law]| ≤
      4*Real.exp (Real.pi*r/2)*Real.exp (-(Real.pi*dist a b/16)) := by
  let X := F ∘ poissonLocalLineSwitchMeasure a r
  let Y := G ∘ poissonLocalLineSwitchMeasure b r
  have hX : Measurable X := hF.comp (measurable_poissonLocalLineSwitchMeasure a r)
  have hY : Measurable Y := hG.comp (measurable_poissonLocalLineSwitchMeasure b r)
  have hXL : MemLp X 2 law := memLp_of_unitInterval hX (fun p ↦ hF₀ _) (fun p ↦ hF₁ _)
  have hYL : MemLp Y 2 law := memLp_of_unitInterval hY (fun p ↦ hG₀ _) (fun p ↦ hG₁ _)
  change |cov[X,Y;law]| ≤ _
  rw [covariance_eq_sub hXL hYL]
  by_cases hSep : 8*r ≤ dist a b
  · let c : Fin 2 → ℝ := ![a,b]
    let Z (p : State) (i : Fin 2) := poissonLocalLineSwitchMeasure (c i) r p
    let ν (i : Fin 2) := law.map (poissonLocalLineSwitchMeasure (c i) r)
    let H (y : Fin 2 → Measure ℝ) := F (y 0)*G (y 1)
    have hP (i : Fin 2) : Measurable (poissonLocalLineSwitchMeasure (c i) r) :=
      measurable_poissonLocalLineSwitchMeasure _ _
    have hZ : Measurable Z := measurable_pi_iff.mpr hP
    have hH : Measurable H := (hF.comp (measurable_pi_apply 0)).mul (hG.comp (measurable_pi_apply 1))
    have (i : Fin 2) : IsProbabilityMeasure (ν i) :=
      (Measure.isProbabilityMeasure_map_iff (hP i).aemeasurable).mpr inferInstance
    have : IsProbabilityMeasure (law.map Z) :=
      (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance
    have hDist (i j : Fin 2) (hij : i ≠ j) : dist a b ≤ dist (c i) (c j) := by
      fin_cases i <;> fin_cases j <;> simp_all [c,dist_comm b a]
    have hVar := abs_integral_unitInterval_sub_le_of_eventVariation (law.map Z) (Measure.pi ν) hH
      (fun _ ↦ mul_nonneg (hF₀ _) (hG₀ _))
      (fun _ ↦ by simpa only [one_mul] using mul_le_mul (hF₁ _) (hG₁ _) (hG₀ _) zero_le_one)
      (fun S hS ↦ abs_poissonLocalLineSwitchLaw_sub_pi_marginals_le_of_sep c (fun _ ↦ r)
        (zero_le_one.trans hr) hSep (fun _ ↦ ⟨zero_le_one.trans hr,le_rfl⟩) hDist hS)
    have hJoint : (∫ x,H x ∂law.map Z) = ∫ p,X p*Y p ∂law := by
      rw [integral_map hZ.aemeasurable hH.aestronglyMeasurable]
      rfl
    have hProd : (∫ x,H x ∂Measure.pi ν) = (∫ p,X p ∂law)*(∫ p,Y p ∂law) := by
      let e := MeasurableEquiv.piFinTwo (fun _ ↦ Measure ℝ)
      have he : MeasurePreserving e (Measure.pi ν) ((ν 0).prod (ν 1)) := measurePreserving_piFinTwo ν
      have h := he.integral_comp e.measurableEmbedding (fun p ↦ F p.1*G p.2)
      change (∫ x,H x ∂Measure.pi ν) = ∫ p : Measure ℝ × Measure ℝ,F p.1*G p.2 ∂(ν 0).prod (ν 1) at h
      rw [h,integral_prod_mul]
      change (∫ x,F x ∂law.map (poissonLocalLineSwitchMeasure a r)) *
        (∫ x,G x ∂law.map (poissonLocalLineSwitchMeasure b r)) = _
      rw [integral_map (measurable_poissonLocalLineSwitchMeasure a r).aemeasurable hF.aestronglyMeasurable,
        integral_map (measurable_poissonLocalLineSwitchMeasure b r).aemeasurable hG.aestronglyMeasurable]
      rfl
    rw [hJoint,hProd] at hVar
    refine hVar.trans ?_
    rw [Fintype.card_fin,Nat.cast_ofNat,show (2:ℝ)*2 = 4 by norm_num,mul_assoc,← Real.exp_add]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have hD : 8 ≤ dist a b := by linarith
    have hSq : dist a b ≤ dist a b ^ 2 := by nlinarith [sq_nonneg (dist a b-1)]
    nlinarith [Real.pi_pos,mul_le_mul_of_nonneg_left hSq Real.pi_pos.le,
      mul_nonneg Real.pi_pos.le (zero_le_one.trans hr)]
  · have hMean (f : State → ℝ) (hf : Measurable f) (h₀ : ∀ x, 0 ≤ f x) (h₁ : ∀ x, f x ≤ 1) :
        0 ≤ ∫ p,f p ∂law ∧ (∫ p,f p ∂law) ≤ 1 := by
      refine ⟨integral_nonneg h₀,?_⟩
      have h := integral_mono ((memLp_of_unitInterval (μ := law) hf h₀ h₁).integrable (by norm_num))
        (integrable_const (1:ℝ)) h₁
      simpa only [integral_const,probReal_univ,smul_eq_mul,one_mul] using h
    have h₁ := hMean X hX (fun p ↦ hF₀ _) (fun p ↦ hF₁ _)
    have h₂ := hMean Y hY (fun p ↦ hG₀ _) (fun p ↦ hG₁ _)
    have h₃ := hMean (fun p ↦ X p*Y p) (hX.mul hY)
      (fun p ↦ mul_nonneg (hF₀ _) (hG₀ _))
      (fun p ↦ by
        change F (poissonLocalLineSwitchMeasure a r p)*G (poissonLocalLineSwitchMeasure b r p) ≤ 1
        simpa only [one_mul] using mul_le_mul (hF₁ _) (hG₁ _) (hG₀ _) zero_le_one)
    have hMul : (∫ p,X p ∂law)*(∫ p,Y p ∂law) ≤ 1 := by
      simpa only [one_mul] using mul_le_mul h₁.2 h₂.2 h₂.1 zero_le_one
    have hAbs : |(∫ p,X p*Y p ∂law)-(∫ p,X p ∂law)*(∫ p,Y p ∂law)| ≤ 1 :=
      abs_le.mpr ⟨by linarith,by linarith [mul_nonneg h₁.1 h₂.1]⟩
    refine hAbs.trans ?_
    rw [mul_assoc,← Real.exp_add]
    have hExp := Real.one_le_exp_iff.mpr
      (show 0 ≤ Real.pi*r/2 + -(Real.pi*dist a b/16) by
        nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge hSep) Real.pi_pos.le])
    linarith

private theorem summable_localSwitchCovarianceEnvelope (r : ℝ) :
    Summable (fun j : ℤ ↦ 4*Real.exp (Real.pi*r/2)*Real.exp (-(Real.pi*|(j:ℝ)|/16))) := by
  apply Summable.mul_left
  have h : Summable (fun j : ℕ ↦ Real.exp (-(Real.pi*(j:ℝ)/16))) := by
    convert (Real.summable_exp_nat_mul_iff.mpr (by linarith [Real.pi_pos] : -(Real.pi/16) < 0)) using 1
    funext j
    congr 1
    ring
  apply summable_int_iff_summable_nat_and_neg.mpr
  have hAbs (j : ℕ) : |(j:ℝ)| = (j:ℝ) := abs_of_nonneg (Nat.cast_nonneg j)
  constructor <;> simpa only [Int.cast_natCast,Int.cast_neg,abs_neg,hAbs] using h

theorem ae_tendsto_poissonLocalSwitchStatisticAverage (a : ℝ) {r : ℝ} (hr : 1 ≤ r)
    (F : ℕ → Measure ℝ → ℝ) (hF : ∀ j, Measurable (F j))
    (h₀ : ∀ j x, 0 ≤ F j x) (h₁ : ∀ j x, F j x ≤ 1) {m : ℝ}
    (hMean : ∀ j, (∫ p,F j (poissonLocalLineSwitchMeasure ((j:ℝ)+a) r p) ∂law) = m) :
    ∀ᵐ p ∂law, Tendsto (fun n ↦ partialObservationSum
      (fun j q ↦ F j (poissonLocalLineSwitchMeasure ((j:ℝ)+a) r q)) n p/(n:ℝ)) atTop (𝓝 m) := by
  refine ae_tendsto_nonnegative_averages_of_summable_covariance law
    (fun j ↦ memLp_of_unitInterval ((hF j).comp (measurable_poissonLocalLineSwitchMeasure _ _))
      (fun _ ↦ h₀ _ _) (fun _ ↦ h₁ _ _))
    (fun j ↦ ae_of_all _ fun _ ↦ h₀ j _) hMean
    (summable_localSwitchCovarianceEnvelope r) (fun _ ↦ by positivity) ?_
  intro i j
  have he : dist ((i:ℝ)+a) ((j:ℝ)+a) = |(((i:ℤ)-(j:ℤ):ℤ):ℝ)| := by
    rw [Real.dist_eq,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
    congr 1
    ring
  simpa only [he] using abs_covariance_poissonLocalLineSwitchStatistic_le ((i:ℝ)+a) ((j:ℝ)+a) hr
    (hF i) (hF j) (h₀ i) (h₁ i) (h₀ j) (h₁ j)

end NHBandPoisson.PlanarPoissonSample
