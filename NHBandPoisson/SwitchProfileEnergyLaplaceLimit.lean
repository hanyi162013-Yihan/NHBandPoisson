module

public import NHBandPoisson.PoissonSwitchBridgeEnergyLaplace
public import NHBandPoisson.SwitchProfileEnergyTailLimit

/-! Weak convergence gives convergence of the Laplace transforms of
the actual Poisson energies and the joint matrix energies. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

open PlanarPoissonSample

private def clippedLaplaceBCF (a : ℝ) (ha : 0 ≤ a) : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x ↦ Real.exp (-a*max 0 x),Real.continuous_exp.comp
      ((continuous_const.max continuous_id).const_mul (-a))⟩ 2 fun x y ↦ by
    have hX := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (le_max_left 0 x))
    have hY := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (le_max_left 0 y))
    change dist (Real.exp (-a*max 0 x)) (Real.exp (-a*max 0 y)) ≤ 2
    rw [Real.dist_eq]
    exact abs_le.mpr ⟨by linarith [Real.exp_pos (-a*max 0 x)],by linarith [Real.exp_pos (-a*max 0 y)]⟩

theorem tendsto_integral_exp_neg_mul_of_nonnegative_observationLaw
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (μ n)] {Y : ∀ n, Ω n → ℝ}
    (hY : ∀ n, Measurable (Y n)) (hY₀ : ∀ n, ∀ᵐ p ∂μ n, 0 ≤ Y n p)
    {Q : ProbabilityMeasure ℝ} (hQ₀ : ∀ᵐ x ∂(Q:Measure ℝ), 0 ≤ x)
    (hLaw : Tendsto (fun n ↦ observationLaw (μ n) (hY n)) atTop (𝓝 Q)) {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun n ↦ ∫ p, Real.exp (-a*Y n p) ∂μ n) atTop (𝓝 (∫ x, Real.exp (-a*x) ∂(Q:Measure ℝ))) := by
  let φ := clippedLaplaceBCF a ha
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hLaw) φ
  have hQ : (∫ x, φ x ∂(Q:Measure ℝ)) = ∫ x, Real.exp (-a*x) ∂(Q:Measure ℝ) := by
    apply integral_congr_ae
    filter_upwards [hQ₀] with x hx
    change Real.exp (-a*max 0 x) = _
    rw [max_eq_right hx]
  rw [hQ] at h
  refine h.congr fun n ↦ ?_
  change (∫ x, φ x ∂(μ n).map (Y n)) = _
  rw [integral_map (hY n).aemeasurable φ.continuous.measurable.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [hY₀ n] with p hp
  change Real.exp (-a*max 0 (Y n p)) = _
  rw [max_eq_right hp]

namespace PlanarPoissonSample

theorem ae_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_nonneg :
    ∀ᵐ x ∂(poissonCountNormalizedSwitchBridgeEnergyLimitLaw:Measure ℝ), 0 ≤ x := by
  let μ := (poissonCountNormalizedSwitchBridgePathLimitLaw:Measure C(unitInterval, ℝ))
  have hE := continuous_unitIntervalPathEnergy.measurable
  change ∀ᵐ x ∂μ.map unitIntervalPathEnergy, 0 ≤ x
  exact (ae_map_iff hE.aemeasurable (measurableSet_le measurable_const measurable_id)).mpr
    (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)

theorem tendsto_integral_exp_neg_mul_poissonCountNormalizedSwitchProfileEnergy {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun n ↦ ∫ p, Real.exp (-a*poissonCountNormalizedSwitchProfileEnergy n p) ∂law) atTop
      (𝓝 (poissonSwitchBridgeEnergyLaplace (a/(4/Real.pi)))) := by
  rw [← integral_exp_neg_mul_poissonCountNormalizedSwitchBridgeEnergyLimitLaw ha]
  exact tendsto_integral_exp_neg_mul_of_nonnegative_observationLaw (fun _ ↦ law)
    measurable_poissonCountNormalizedSwitchProfileEnergy
    (fun n ↦ ae_of_all _ (poissonCountNormalizedSwitchProfileEnergy_nonneg n))
    ae_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_nonneg tendsto_poissonCountNormalizedSwitchProfileEnergyLaw ha

end PlanarPoissonSample

theorem poissonDiagonalCountNormalizedSwitchBridgeEnergyLimitLaw_eq_diagonal :
    poissonDiagonalCountNormalizedSwitchBridgeEnergyLimitLaw =
      poissonCountNormalizedSwitchBridgeEnergyLimitLaw.map (fun (x : ℝ) (_ : Bool) ↦ x) := by
  apply ProbabilityMeasure.toMeasure_injective
  let Q := (poissonCountNormalizedSwitchBridgePathLimitLaw:Measure C(unitInterval, ℝ))
  let d (f : C(unitInterval, ℝ)) (_ : Bool) := f
  let D (x : ℝ) (_ : Bool) := x
  let E (f : Bool → C(unitInterval, ℝ)) (b : Bool) := unitIntervalPathEnergy (f b)
  have hd : Measurable d := (continuous_pi fun _ ↦ continuous_id).measurable
  have hD : Measurable D := (continuous_pi fun _ ↦ continuous_id).measurable
  have hE : Measurable E := Measurable.of_eval fun b ↦
    continuous_unitIntervalPathEnergy.measurable.comp (measurable_pi_apply b)
  change (Q.map d).map E = (Q.map unitIntervalPathEnergy).map D
  rw [Measure.map_map hE hd,Measure.map_map hD continuous_unitIntervalPathEnergy.measurable]
  rfl

set_option maxHeartbeats 14500000 in
theorem tendsto_integral_exp_neg_joint_bandCountNormalizedSwitchProfileEnergy
    (W L r : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ)
    (hLaw : Tendsto (fun n ↦ bandJointCountNormalizedSwitchProfileEnergyLaw (W:=W n) (L:=L n) (s n) (z n) (r n))
      atTop (𝓝 poissonDiagonalCountNormalizedSwitchBridgeEnergyLimitLaw))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Tendsto (fun n ↦ ∫ A, Real.exp (-(a*bandJointCountNormalizedSwitchProfileEnergy (s n) (z n) (r n) A false+
      b*bandJointCountNormalizedSwitchProfileEnergy (s n) (z n) (r n) A true)) ∂matrixLaw (W n) (L n))
      atTop (𝓝 (poissonSwitchBridgeEnergyLaplace ((a+b)/(4/Real.pi)))) := by
  let μ (n : ℕ) := matrixLaw (W n) (L n)
  let R (n : ℕ) := bandJointCountNormalizedSwitchProfileEnergy (W:=W n) (L:=L n) (s n) (z n) (r n)
  let Wgt (x : Bool → ℝ) := a*x false+b*x true
  let T (x : ℝ) := (a+b)*x
  let D (x : ℝ) (_ : Bool) := x
  let Y (n : ℕ) := Wgt ∘ R n
  let Q := poissonCountNormalizedSwitchBridgeEnergyLimitLaw
  have hWgt : Continuous Wgt := by
    unfold Wgt
    fun_prop
  have hT : Continuous T := continuous_id.const_mul _
  have hD : Measurable D := (continuous_pi fun _ ↦ continuous_id).measurable
  have hR (n : ℕ) : Measurable (R n) := measurable_bandJointCountNormalizedSwitchProfileEnergy _ _ _
  have hY (n : ℕ) : Measurable (Y n) := hWgt.measurable.comp (hR n)
  have hQT : poissonDiagonalCountNormalizedSwitchBridgeEnergyLimitLaw.map Wgt = Q.map T := by
    rw [poissonDiagonalCountNormalizedSwitchBridgeEnergyLimitLaw_eq_diagonal]
    apply ProbabilityMeasure.toMeasure_injective
    change ((Q:Measure ℝ).map D).map Wgt = (Q:Measure ℝ).map T
    rw [Measure.map_map hWgt.measurable hD]
    congr 1
    funext x
    change a*x+b*x = (a+b)*x
    ring
  have h := (ProbabilityMeasure.continuous_map hWgt).continuousAt.tendsto.comp hLaw
  rw [hQT] at h
  have hYLaw : Tendsto (fun n ↦ observationLaw (μ n) (hY n)) atTop (𝓝 (Q.map T)) := by
    refine h.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
    change ((μ n).map (R n)).map Wgt = (μ n).map (Y n)
    rw [Measure.map_map hWgt.measurable (hR n)]
  have hY₀ n : ∀ᵐ A ∂μ n, 0 ≤ Y n A := by
    apply ae_of_all
    intro A
    change 0 ≤ a*R n A false+b*R n A true
    exact add_nonneg (mul_nonneg ha (integral_nonneg fun _ ↦ sq_nonneg _))
      (mul_nonneg hb (integral_nonneg fun _ ↦ sq_nonneg _))
  have hQ₀ : ∀ᵐ x ∂(Q.map T:Measure ℝ), 0 ≤ x := by
    change ∀ᵐ x ∂(Q:Measure ℝ).map T, 0 ≤ x
    exact (ae_map_iff hT.measurable.aemeasurable (measurableSet_le measurable_const measurable_id)).mpr
      (ae_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_nonneg.mono fun _ hx ↦ mul_nonneg (add_nonneg ha hb) hx)
  have h := tendsto_integral_exp_neg_mul_of_nonnegative_observationLaw μ hY hY₀ hQ₀ hYLaw (a:=1) zero_le_one
  have hLim : (∫ x, Real.exp (-(1:ℝ)*x) ∂(Q.map T:Measure ℝ)) =
      poissonSwitchBridgeEnergyLaplace ((a+b)/(4/Real.pi)) := by
    have hE : Measurable (fun x : ℝ ↦ Real.exp (-(1:ℝ)*x)) :=
      Real.continuous_exp.measurable.comp (measurable_id.const_mul _)
    change (∫ x, Real.exp (-(1:ℝ)*x) ∂(Q:Measure ℝ).map T) = _
    rw [integral_map hT.measurable.aemeasurable hE.aestronglyMeasurable]
    simp only [T,neg_one_mul,← neg_mul]
    exact integral_exp_neg_mul_poissonCountNormalizedSwitchBridgeEnergyLimitLaw (add_nonneg ha hb)
  rw [hLim] at h
  simpa only [neg_one_mul,μ,Y,R,Wgt,Function.comp_def] using h

end NHBandPoisson
