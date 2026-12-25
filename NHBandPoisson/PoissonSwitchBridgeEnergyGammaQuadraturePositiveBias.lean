module

public import NHBandPoisson.GammaQuadratureBiasComponent
public import NHBandPoisson.BetaNatOneMeasure
public import NHBandPoisson.ProductIntegralBound

/-! Mixing the reciprocal gamma factors over the residual weights
and a beta power law yields a nonnegative bias law of vanishing mean. -/

public noncomputable section

open Filter Function MeasureTheory Set
open scoped Interval Topology

namespace NHBandPoisson.PlanarPoissonSample

private abbrev GammaSource (N : ℕ) {d : ℕ} (hd : 0 < d) :=
  GammaQuadratureBiasIndex N hd → ℝ

private def biasIndexSourceMeasure (N : ℕ) {d : ℕ} (hd : 0 < d) : Measure (ℕ × GammaSource N hd) :=
  (poissonSwitchBridgeEnergyGammaQuadratureBiasIndexLaw N hd : Measure ℕ).prod
    (uniformUnitLevelProductMeasure (GammaQuadratureBiasIndex N hd))

private instance biasIndexSourceMeasure_probability (N : ℕ) {d : ℕ} (hd : 0 < d) :
    IsProbabilityMeasure (biasIndexSourceMeasure N hd) := inferInstanceAs
  (IsProbabilityMeasure ((poissonSwitchBridgeEnergyGammaQuadratureBiasIndexLaw N hd : Measure ℕ).prod
    (uniformUnitLevelProductMeasure (GammaQuadratureBiasIndex N hd))))

private def biasSourceMeasure (N : ℕ) {d : ℕ} (hd : 0 < d) :
    Measure (ℝ × (ℕ × GammaSource N hd)) :=
  (betaNatOneMeasure (2*d+1)).prod (biasIndexSourceMeasure N hd)

private instance biasSourceMeasure_probability (N : ℕ) {d : ℕ} (hd : 0 < d) :
    IsProbabilityMeasure (biasSourceMeasure N hd) :=
  inferInstanceAs (IsProbabilityMeasure ((betaNatOneMeasure (2*d+1)).prod (biasIndexSourceMeasure N hd)))

private def biasObservation (N : ℕ) {d : ℕ} (hd : 0 < d) (p : ℝ × (ℕ × GammaSource N hd)) : ℝ :=
  gammaQuadratureBiasSample N hd ((p.1,p.2.1),p.2.2)

private theorem measurable_biasObservation (N : ℕ) {d : ℕ} (hd : 0 < d) :
    Measurable (biasObservation N hd) := by
  let T (p : ℝ × (ℕ × GammaSource N hd)) := ((p.1,p.2.1),p.2.2)
  have hT : Measurable T := (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
    (measurable_snd.comp measurable_snd)
  exact (measurable_gammaQuadratureBiasSample N hd).comp hT

private theorem biasObservation_nonneg (N : ℕ) {d : ℕ} (hd : 0 < d)
    (p : ℝ × (ℕ × GammaSource N hd)) : 0 ≤ biasObservation N hd p :=
  gammaQuadratureBiasSample_nonneg N hd _

def poissonSwitchBridgeEnergyGammaQuadraturePositiveBiasLaw (N : ℕ) {d : ℕ} (hd : 0 < d) : ProbabilityMeasure ℝ :=
  ⟨(biasSourceMeasure N hd).map (biasObservation N hd),
    ⟨by rw [Measure.map_apply (measurable_biasObservation N hd) MeasurableSet.univ,preimage_univ,measure_univ]⟩⟩

theorem ae_poissonSwitchBridgeEnergyGammaQuadraturePositiveBiasLaw_nonneg (N : ℕ) {d : ℕ} (hd : 0 < d) :
    ∀ᵐ x ∂(poissonSwitchBridgeEnergyGammaQuadraturePositiveBiasLaw N hd : Measure ℝ), 0 ≤ x :=
  (ae_map_iff (measurable_biasObservation N hd).aemeasurable measurableSet_Ici).mpr
    (ae_of_all _ (biasObservation_nonneg N hd))

set_option maxHeartbeats 3700000 in
theorem integrable_id_and_mean_poissonSwitchBridgeEnergyGammaQuadraturePositiveBiasLaw_le
    (N : ℕ) {d : ℕ} (hd : 0 < d) :
    let R := (poissonSwitchBridgeEnergyGammaQuadraturePositiveBiasLaw N hd : Measure ℝ)
    Integrable id R ∧ (∫ x, x ∂R) ≤ 2*(1+4*(d:ℝ))*poissonSwitchBridgeSineVariance N := by
  intro R
  let Z := biasObservation N hd
  let ν := uniformUnitLevelProductMeasure (GammaQuadratureBiasIndex N hd)
  let κ := (poissonSwitchBridgeEnergyGammaQuadratureBiasIndexLaw N hd : Measure ℕ)
  let β := betaNatOneMeasure (2*d+1)
  let B := 2*(1+4*(d:ℝ))*poissonSwitchBridgeSineVariance N
  have hZ := measurable_biasObservation N hd
  have hF (s : ℝ) : Measurable (fun p : ℕ × GammaSource N hd ↦ Z (s,p)) :=
    hZ.comp (measurable_const.prodMk measurable_id)
  have hC (s : ℝ) (k : ℕ) : Integrable (fun ω ↦ Z (s,k,ω)) ν ∧
      (∫ ω, ‖Z (s,k,ω)‖ ∂ν) ≤ B := by
    have h := integrable_and_mean_gammaQuadratureBiasSample_le N hd (s,k)
    change Integrable (fun ω ↦ Z (s,k,ω)) ν ∧ (∫ ω, Z (s,k,ω) ∂ν) ≤ B at h
    refine ⟨h.1,?_⟩
    have he : (∫ ω, ‖Z (s,k,ω)‖ ∂ν) = ∫ ω, Z (s,k,ω) ∂ν :=
      integral_congr_ae (ae_of_all _ fun ω ↦ Real.norm_of_nonneg (biasObservation_nonneg N hd (s,k,ω)))
    rw [he]
    exact h.2
  have hM (s : ℝ) : Integrable (fun p ↦ Z (s,p)) (κ.prod ν) ∧ (∫ p, ‖Z (s,p)‖ ∂κ.prod ν) ≤ B :=
    integrable_and_integral_norm_prod_le_of_inner_bound κ ν (hF s) (ae_of_all _ (hC s))
  have hA : Integrable Z (β.prod (κ.prod ν)) ∧ (∫ p, ‖Z p‖ ∂β.prod (κ.prod ν)) ≤ B :=
    integrable_and_integral_norm_prod_le_of_inner_bound β (κ.prod ν) hZ (ae_of_all _ hM)
  refine ⟨?_,?_⟩
  · change Integrable id ((β.prod (κ.prod ν)).map Z)
    rw [integrable_map_measure measurable_id.aestronglyMeasurable hZ.aemeasurable]
    exact hA.1
  · change (∫ x, id x ∂(β.prod (κ.prod ν)).map Z) ≤ B
    rw [integral_map hZ.aemeasurable measurable_id.aestronglyMeasurable]
    change (∫ p, Z p ∂β.prod (κ.prod ν)) ≤ B
    exact (le_abs_self _).trans (abs_integral_le_integral_abs.trans (by simpa only [Real.norm_eq_abs] using hA.2))

set_option maxHeartbeats 4800000 in
theorem integral_exp_neg_mul_poissonSwitchBridgeEnergyGammaQuadraturePositiveBiasLaw
    (N : ℕ) {d : ℕ} (hd : 0 < d) {u : ℝ} (hu : 0 ≤ u) :
    let Q := poissonSwitchBridgeEnergyGammaQuadrature N hd
    let x := poissonSwitchBridgeTailSineVariance N
    let E := poissonSwitchBridgeEnergyGammaQuadratureDefect N hd
    let D (s : ℝ) := ∏ t ∈ Q.nodes, (1+(2*u*s)*t)
    (∫ y, Real.exp (-u*y) ∂(poissonSwitchBridgeEnergyGammaQuadraturePositiveBiasLaw N hd : Measure ℝ)) =
      ∫ s in (0:ℝ)..1, ((↑(2*d+1)+1)*s^(2*d+1))*
        ((∑' k : ℕ, (x k)^2*(Q.nodal.eval (x k))^2/(1+(2*u*s)*x k))/(E*(D s)^2)) := by
  intro Q x E D
  let Z := biasObservation N hd
  let ν := uniformUnitLevelProductMeasure (GammaQuadratureBiasIndex N hd)
  let κ := (poissonSwitchBridgeEnergyGammaQuadratureBiasIndexLaw N hd : Measure ℕ)
  let β := betaNatOneMeasure (2*d+1)
  let g (y : ℝ) := Real.exp (-u*y)
  have hZ := measurable_biasObservation N hd
  have hG : Measurable g := Real.continuous_exp.measurable.comp (measurable_id.const_mul _)
  have hBound (p : ℝ × (ℕ × GammaSource N hd)) : ‖g (Z p)‖ ≤ 1 := by
    unfold g
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu) (biasObservation_nonneg N hd p))
  have hI : Integrable (fun p ↦ g (Z p)) (β.prod (κ.prod ν)) :=
    Integrable.of_bound (hG.comp hZ).aestronglyMeasurable 1 (ae_of_all _ hBound)
  change (∫ y, g y ∂(β.prod (κ.prod ν)).map Z) = _
  rw [integral_map hZ.aemeasurable hG.aestronglyMeasurable,integral_prod _ hI]
  rw [integral_betaNatOneMeasure_eq]
  apply intervalIntegral.integral_congr_ae
  have he (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) :
      (∫ p, g (Z (s,p)) ∂κ.prod ν) =
        (∑' k : ℕ, (x k)^2*(Q.nodal.eval (x k))^2/(1+(2*u*s)*x k))/(E*(D s)^2) := by
    have hM : Measurable (fun p : ℕ × GammaSource N hd ↦ g (Z (s,p))) :=
      (hG.comp hZ).comp (measurable_const.prodMk measurable_id)
    have hIt : Integrable (fun p ↦ g (Z (s,p))) (κ.prod ν) :=
      Integrable.of_bound hM.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ hBound (s,p))
    rw [integral_prod _ hIt]
    have hJ (k : ℕ) :
        (∫ ω, g (Z (s,k,ω)) ∂ν) = (1+(2*u*s)*x k)⁻¹*((D s)^2)⁻¹ :=
      integral_exp_neg_mul_gammaQuadratureBiasSample N hd hu hs k
    simp_rw [hJ]
    let J (k : ℕ) := (1+(2*u*s)*x k)⁻¹*((D s)^2)⁻¹
    have hKI : Integrable J κ := by
      refine Integrable.of_bound (measurable_of_countable J).aestronglyMeasurable 1 ?_
      apply ae_of_all
      intro k
      change ‖(1+(2*u*s)*x k)⁻¹*((D s)^2)⁻¹‖ ≤ 1
      rw [← hJ k]
      have h := norm_integral_le_of_norm_le_const (μ:=ν) (ae_of_all _ fun ω ↦ hBound (s,k,ω))
      simpa only [probReal_univ,mul_one] using h
    rw [integral_poissonSwitchBridgeEnergyGammaQuadratureBiasIndexLaw N hd hKI]
    rw [← tsum_div_const]
    apply tsum_congr
    intro k
    unfold J poissonSwitchBridgeEnergyGammaQuadratureBiasWeight
    change ((x k)^2*(Q.nodal.eval (x k))^2/E)*((1+(2*u*s)*x k)⁻¹*((D s)^2)⁻¹) =
      ((x k)^2*(Q.nodal.eval (x k))^2/(1+(2*u*s)*x k))/(E*(D s)^2)
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [uIoc_of_le zero_le_one]
  have hSet : Ioo (0:ℝ) 1 =ᵐ[volume] Ioc 0 1 := Ioo_ae_eq_Ioc
  filter_upwards [hSet] with s hS hs
  rw [he s ((Eq.to_iff hS).mpr hs)]

end NHBandPoisson.PlanarPoissonSample
