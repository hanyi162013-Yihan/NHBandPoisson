module

public import NHBandPoisson.CrossoverCompactHeatQuadraticGaussian
public import NHBandPoisson.CrossoverCompactBridgeAdditiveConcentration
public import NHBandPoisson.CompactRandomTestConvergence
public import NHBandPoisson.ObservationTotalVariationLimit
public import NHBandPoisson.WeakMeasureUniformMoment

/-! The quadratic term of the actual compact heat-step logarithm
converges on the bridge to its explicit integrated coefficient. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology Matrix.Norms.Operator

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "H[" k "]" => complexUnitaryHaar (Fin k)

set_option maxHeartbeats 6500000 in
theorem exists_tendsto_measureReal_crossoverCompactBridgeHeatQuadratic
    (k : ℕ) (hk : 0<k) {δ s T : ℝ} (hδ : 0<δ) (hs : 0<s) (hT : 0<T)
    (l : ℕ→ℕ) (hl : ∀ᶠ n in atTop,1≤l n)
    (t : ℕ→ℝ) (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0))
    (hTime : Tendsto (fun n ↦ (l n+1:ℝ)*t n) atTop (𝓝 T)) :
    let ν n := ginibreSpectralHeatBridge k (t n) (l n)
    ∃ (ε : ℝ) (ζ : G[k]→M[k]),
      0<ε ∧ ε≤δ ∧ Measurable ζ ∧ (∀ u,ζ u⁻¹= -ζ u) ∧ (∀ u,(ζ u).IsHermitian) ∧
      (∀ u,ginibreAngularStepEnergy u<ε → ζ u=ginibreHermitianLogNear u.val ∧
        ginibreMatrixExponential (Complex.I • ζ u)=u.val) ∧
      (∀ u,ε≤ginibreAngularStepEnergy u → ζ u=0) ∧ (∀ u,‖ζ u‖≤s) ∧
      (∃ C>0,∀ t : ℝ,0<t → t≤1 →
        let η := H[k].withDensity (ginibreSpectralHeatKernel k t)
        MemLp ζ 4 η ∧ eLpNorm ζ 4 η≤ENNReal.ofReal (C*Real.sqrt t)) ∧
      ∀ a>0,Tendsto (fun n ↦ (ν n).real {x : Fin (l n+1)→G[k] |
        a < |(∑ i,crossoverCompactHeatQuadratic (ζ (x i)))-T*crossoverCompactHeatTimeCoefficient k|})
        atTop (𝓝 0) := by
  intro ν
  obtain ⟨ε,ζ,hε,hε',hζ,hOdd,hHerm,hExp,hZero,hSize,hMom,hTV⟩ :=
    exists_tendsto_tvDist_crossoverCompactStandardizedHeatLog k hk hδ hs
  obtain ⟨C,hC,hFourth⟩ := hMom 4 (by decide)
  refine ⟨ε,ζ,hε,hε',hζ,hOdd,hHerm,hExp,hZero,hSize,⟨C,hC,hFourth⟩,?_⟩
  let η n := H[k].withDensity (ginibreSpectralHeatKernel k (t n))
  let : ∀ n,IsProbabilityMeasure (η n) :=
    fun n ↦ isProbabilityMeasure_ginibreSpectralHeatStep k (t n) (ht n)
  let : ∀ n,IsProbabilityMeasure (ν n) :=
    fun n ↦ isProbabilityMeasure_ginibreSpectralHeatBridge k (ht n) _
  let E := Fin k×Fin k→ℝ
  let y n := crossoverCompactStandardizedLog ζ (t n)
  have hy (n : ℕ) : Measurable (y n) := measurable_crossoverCompactStandardizedLog ζ hζ _
  let P n : ProbabilityMeasure E := ⟨(η n).map (y n),
    (Measure.isProbabilityMeasure_map_iff (hy n).aemeasurable).mpr inferInstance⟩
  let Q : ProbabilityMeasure E := ⟨Measure.pi (fun _ : Fin k×Fin k ↦ gaussianReal 0 1),inferInstance⟩
  have hPW : Tendsto P atTop (𝓝 Q) := by
    have h := tendsto_probabilityMeasure_map_of_tvDist_tendsto_zero P (fun _ ↦ Q)
      (fun _ ↦ id) (fun _ ↦ measurable_id) (hTV t ht ht₀)
      (tendsto_const_nhds (x:=Q.map id))
    have hId (R : ProbabilityMeasure E) : R.map id=R :=
      ProbabilityMeasure.toMeasure_injective Measure.map_id
    simpa only [hId] using h
  let A := crossoverCompactStandardHeatQuadratic k
  let f := crossoverCompactHeatQuadratic ∘ ζ
  have hf : Measurable f := (measurable_crossoverCompactHeatQuadratic k).comp hζ
  have hA : Continuous A := continuous_crossoverCompactStandardHeatQuadratic k
  have hScale (n : ℕ) (u : G[k]) : A (y n u)=f u/t n := by
    apply (eq_div_iff (ht n).ne').mpr
    rw [mul_comm]
    exact (crossoverCompactHeatQuadratic_standardized ζ _ (ht n) u (hHerm u)).symm
  let B := ((k:ℝ)^3/24)^2*C^4
  have hB : 0≤B := by unfold B; positivity
  have hStep : ∀ᶠ n in atTop,MemLp f 2 (η n) ∧ (∫ u,(f u)^2 ∂η n)≤B*(t n)^2 := by
    filter_upwards [ht₀.eventually_lt_const zero_lt_one] with n hn
    have h4 := hFourth (t n) (ht n) hn.le
    obtain ⟨hLp,hBd⟩ := memLp_and_integral_sq_crossoverCompactHeatQuadratic_le hζ hHerm
      (mul_nonneg hC.le (Real.sqrt_nonneg _)) h4.1 h4.2
    refine ⟨hLp,hBd.trans_eq ?_⟩
    rw [mul_pow,show (Real.sqrt (t n))^4=(t n)^2 by
      rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt (ht n).le]]
    unfold B
    ring
  have hStd : ∀ᶠ n in atTop,MemLp A 2 (P n:Measure E) ∧
      (∫ x,(A x)^2 ∂(P n:Measure E))≤B := by
    filter_upwards [hStep] with n hn
    have he : A ∘ y n = fun u ↦ (t n)⁻¹*f u := by
      funext u
      change A (y n u)=_
      rw [hScale,div_eq_mul_inv,mul_comm]
    have hMap : (P n:Measure E)=(η n).map (y n) := rfl
    have hm : MemLp A 2 (P n:Measure E) := by
      rw [hMap,memLp_map_measure_iff hA.aestronglyMeasurable (hy n).aemeasurable,he]
      exact hn.1.const_mul _
    refine ⟨hm,?_⟩
    have hi := integral_map (μ:=η n) (hy n).aemeasurable (hA.measurable.pow_const 2).aestronglyMeasurable
    rw [hMap,hi]
    simp_rw [hScale,div_pow,integral_div]
    exact (div_le_iff₀ (sq_pos_of_pos (ht n))).mpr hn.2
  obtain ⟨hQ,hQM⟩ := memLp_and_integral_crossoverCompactStandardHeatQuadratic_gaussian k
  have hMean : Tendsto (fun n ↦ ∫ x,A x ∂(P n:Measure E)) atTop (𝓝 (crossoverCompactHeatTimeCoefficient k)) := by
    have hLim := tendsto_integral_of_weakProbability_of_eventually_integrable_and_square_bound hPW hA
      (crossoverCompactStandardHeatQuadratic_nonneg k) (hQ.integrable (by norm_num : (1:ℝ≥0∞)≤2))
      (hStd.mono fun _ h ↦ h.1.integrable (by norm_num : (1:ℝ≥0∞)≤2))
      (hStd.mono fun _ h ↦ ⟨(memLp_two_iff_integrable_sq h.1.aestronglyMeasurable).mp h.1,h.2⟩)
    exact hQM ▸ hLim
  let m n := (l n+1:ℝ)*(∫ u,f u ∂η n)
  have hM : Tendsto m atTop (𝓝 (T*crossoverCompactHeatTimeCoefficient k)) := by
    refine (hTime.mul hMean).congr fun n ↦ ?_
    have hi := integral_map (μ:=η n) (hy n).aemeasurable hA.aestronglyMeasurable
    change ∫ x,A x ∂(P n:Measure E)=_ at hi
    rw [hi]
    simp_rw [hScale,integral_div]
    change (l n+1:ℝ)*t n*((∫ u,f u ∂η n)/t n)=m n
    rw [mul_assoc,← mul_div_assoc,mul_div_cancel_left₀ _ (ht n).ne']
  let S n (x : Fin (l n+1)→G[k]) := ∑ i,f (x i)
  let R n (x : Fin (l n+1)→G[k]) := S n x-m n
  obtain ⟨hLp,hL2⟩ := tendsto_integral_sq_crossoverCompactBridge_additive_centered_zero
    k l t ht ht₀ hT hTime hl (fun _ ↦ f) (fun _ ↦ hf) hB hStep
  intro a ha
  have hProb := tendsto_measureReal_abs_gt_of_tendsto_integral_sq ν R
    (hLp.mono fun _ h ↦ (memLp_two_iff_integrable_sq h.aestronglyMeasurable).mp h) hL2 (half_pos ha)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hProb
  filter_upwards [(Metric.tendsto_nhds.mp hM) (a/2) (half_pos ha)] with n hn
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro x hx
  change a < |S n x-T*crossoverCompactHeatTimeCoefficient k| at hx
  change a/2 < |S n x-m n|
  rw [Real.dist_eq] at hn
  have hTriangle := abs_sub_le (S n x) (m n) (T*crossoverCompactHeatTimeCoefficient k)
  linarith only [hx,hn,hTriangle]

end NHBandPoisson
