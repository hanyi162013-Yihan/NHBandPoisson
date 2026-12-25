module

public import NHBandPoisson.QuadratureBiasMixingMeasures
public import NHBandPoisson.GammaResolventProductMeasure
public import NHBandPoisson.ProductIntegralBound

/-! The normalized log-Laplace bias is the Laplace transform of a
nonnegative shift with a mean controlled by the largest omitted variance. -/

public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Interval BigOperators

namespace NHBandPoisson.PlanarPoissonSample

private abbrev GammaSource := ℝ × (ℝ × ℝ)
private abbrev BiasSource := ℝ × (ℕ × GammaSource)

private def biasIndexGammaMeasure (N : ℕ) : Measure (ℕ × GammaSource) :=
  (poissonSwitchBridgeEnergyQuadratureIndexLaw N : Measure ℕ).prod gammaResolventProductMeasure

private instance biasIndexGammaMeasure_probability (N : ℕ) : IsProbabilityMeasure (biasIndexGammaMeasure N) :=
  inferInstanceAs (IsProbabilityMeasure
    ((poissonSwitchBridgeEnergyQuadratureIndexLaw N : Measure ℕ).prod gammaResolventProductMeasure))

private def biasSourceMeasure (N : ℕ) : Measure BiasSource :=
  betaSixOneMeasure.prod (biasIndexGammaMeasure N)

private instance biasSourceMeasure_probability (N : ℕ) : IsProbabilityMeasure (biasSourceMeasure N) :=
  inferInstanceAs (IsProbabilityMeasure (betaSixOneMeasure.prod (biasIndexGammaMeasure N)))

private def biasSample (N : ℕ) (p : BiasSource) : ℝ :=
  let x := poissonSwitchBridgeSineVariance (N+p.2.1)
  let l := poissonSwitchBridgeEnergyQuadratureNode N false
  let h := poissonSwitchBridgeEnergyQuadratureNode N true
  let z := p.2.2
  2*p.1*(x*z.1+l*z.2.1+h*z.2.2)

private theorem measurable_biasSample (N : ℕ) : Measurable (biasSample N) := by
  have h : Measurable (fun k : ℕ ↦ poissonSwitchBridgeSineVariance (N+k)) := measurable_of_countable _
  have hx : Measurable (fun p : BiasSource ↦ poissonSwitchBridgeSineVariance (N+p.2.1)) :=
    h.comp (measurable_fst.comp measurable_snd)
  have h₁ : Measurable (fun p : BiasSource ↦ p.2.2.1) := by fun_prop
  have h₂ : Measurable (fun p : BiasSource ↦ p.2.2.2.1) := by fun_prop
  have h₃ : Measurable (fun p : BiasSource ↦ p.2.2.2.2) := by fun_prop
  exact (measurable_fst.const_mul 2).mul (((hx.mul h₁).add (h₂.const_mul _)).add (h₃.const_mul _))

private theorem ae_biasSample_nonneg (N : ℕ) : ∀ᵐ p ∂biasSourceMeasure N, 0 ≤ biasSample N p := by
  let κ := (poissonSwitchBridgeEnergyQuadratureIndexLaw N : Measure ℕ)
  have h₁ := (Measure.quasiMeasurePreserving_fst (μ:=betaSixOneMeasure) (ν:=biasIndexGammaMeasure N)).ae
    ae_mem_Ioo_betaSixOneMeasure
  have h₂ := (Measure.quasiMeasurePreserving_snd (μ:=betaSixOneMeasure) (ν:=biasIndexGammaMeasure N)).ae
    ((Measure.quasiMeasurePreserving_snd (μ:=κ) (ν:=gammaResolventProductMeasure)).ae
      ae_gammaResolventProductMeasure_nonneg)
  filter_upwards [h₁,h₂] with p hp hz
  have hs : 0 ≤ p.1 := hp.1.le
  have hi : 0 ≤ poissonSwitchBridgeSineVariance (N+p.2.1) := (poissonSwitchBridgeSineVariance_pos _).le
  have hL := (poissonSwitchBridgeEnergyQuadratureNode_pos N false).le
  have hU := (poissonSwitchBridgeEnergyQuadratureNode_pos N true).le
  unfold biasSample
  exact mul_nonneg (by positivity) (add_nonneg
    (add_nonneg (mul_nonneg hi hz.1) (mul_nonneg hL hz.2.1)) (mul_nonneg hU hz.2.2))

def poissonSwitchBridgeEnergyPositiveBiasLaw (N : ℕ) : ProbabilityMeasure ℝ :=
  ⟨(biasSourceMeasure N).map (biasSample N),
    ⟨by rw [Measure.map_apply (measurable_biasSample N) MeasurableSet.univ,preimage_univ,measure_univ]⟩⟩

theorem ae_poissonSwitchBridgeEnergyPositiveBiasLaw_nonneg (N : ℕ) :
    ∀ᵐ x ∂(poissonSwitchBridgeEnergyPositiveBiasLaw N : Measure ℝ), 0 ≤ x :=
  (ae_map_iff (measurable_biasSample N).aemeasurable measurableSet_Ici).mpr (ae_biasSample_nonneg N)

set_option maxHeartbeats 3800000 in
theorem integrable_id_and_mean_poissonSwitchBridgeEnergyPositiveBiasLaw_le (N : ℕ) :
    let R := (poissonSwitchBridgeEnergyPositiveBiasLaw N : Measure ℝ)
    Integrable id R ∧ (∫ x, x ∂R) ≤
      2*(poissonSwitchBridgeSineVariance N+2*poissonSwitchBridgeEnergyQuadratureNode N false+
        2*poissonSwitchBridgeEnergyQuadratureNode N true) := by
  intro R
  let κ := (poissonSwitchBridgeEnergyQuadratureIndexLaw N : Measure ℕ)
  let Γ := gammaResolventProductMeasure
  let Z := biasSample N
  let x (k : ℕ) := poissonSwitchBridgeSineVariance (N+k)
  let l := poissonSwitchBridgeEnergyQuadratureNode N false
  let h := poissonSwitchBridgeEnergyQuadratureNode N true
  let M := 2*(poissonSwitchBridgeSineVariance N+2*l+2*h)
  have hZ := measurable_biasSample N
  have hC (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) (k : ℕ) :
      Integrable (fun z ↦ Z (s,k,z)) Γ ∧ (∫ z, ‖Z (s,k,z)‖ ∂Γ) ≤ M := by
    obtain ⟨hI,hI'⟩ := integrable_and_integral_gammaResolventProduct_value (x k) l h
    refine ⟨hI.const_mul (2*s),?_⟩
    have he : (∫ z, ‖Z (s,k,z)‖ ∂Γ) = ∫ z, Z (s,k,z) ∂Γ := by
      apply integral_congr_ae
      filter_upwards [ae_gammaResolventProductMeasure_nonneg] with z hz
      have hx := (poissonSwitchBridgeSineVariance_pos (N+k)).le
      have hl := (poissonSwitchBridgeEnergyQuadratureNode_pos N false).le
      have hh := (poissonSwitchBridgeEnergyQuadratureNode_pos N true).le
      exact Real.norm_of_nonneg (mul_nonneg (by positivity [hs.1])
        (add_nonneg (add_nonneg (mul_nonneg hx hz.1) (mul_nonneg hl hz.2.1)) (mul_nonneg hh hz.2.2)))
    rw [he]
    change (∫ z : GammaSource, (2*s)*(x k*z.1+l*z.2.1+h*z.2.2) ∂Γ) ≤ M
    rw [integral_const_mul,hI']
    have hL := (poissonSwitchBridgeEnergyQuadratureNode_pos N false).le
    have hH := (poissonSwitchBridgeEnergyQuadratureNode_pos N true).le
    have hX := (poissonSwitchBridgeSineVariance_pos (N+k)).le
    have hx : x k ≤ poissonSwitchBridgeSineVariance N :=
      strictAnti_poissonSwitchBridgeSineVariance.antitone (Nat.le_add_right N k)
    have hNonneg : 0 ≤ x k+2*l+2*h := add_nonneg (add_nonneg hX (mul_nonneg (by norm_num) hL))
      (mul_nonneg (by norm_num) hH)
    change (2*s)*(x k+2*l+2*h) ≤ 2*(poissonSwitchBridgeSineVariance N+2*l+2*h)
    exact mul_le_mul (show 2*s ≤ 2 by linarith [hs.2])
      (add_le_add (add_le_add hx le_rfl) le_rfl) hNonneg (by norm_num)
  have hB : ∀ᵐ s ∂betaSixOneMeasure,
      Integrable (fun p ↦ Z (s,p)) (biasIndexGammaMeasure N) ∧
      (∫ p, ‖Z (s,p)‖ ∂biasIndexGammaMeasure N) ≤ M := by
    filter_upwards [ae_mem_Ioo_betaSixOneMeasure] with s hs
    have hF : Measurable (fun p : ℕ × GammaSource ↦ Z (s,p)) :=
      hZ.comp (measurable_const.prodMk measurable_id)
    exact integrable_and_integral_norm_prod_le_of_inner_bound κ Γ hF (ae_of_all _ (hC s hs))
  have hAll := integrable_and_integral_norm_prod_le_of_inner_bound betaSixOneMeasure (biasIndexGammaMeasure N) hZ hB
  have hI : Integrable Z (biasSourceMeasure N) := hAll.1
  refine ⟨?_,?_⟩
  · change Integrable id ((biasSourceMeasure N).map Z)
    rw [integrable_map_measure measurable_id.aestronglyMeasurable hZ.aemeasurable]
    exact hI
  · change (∫ x, id x ∂(biasSourceMeasure N).map Z) ≤ M
    rw [integral_map hZ.aemeasurable measurable_id.aestronglyMeasurable]
    change (∫ p, Z p ∂betaSixOneMeasure.prod (biasIndexGammaMeasure N)) ≤ M
    exact (le_abs_self _).trans (abs_integral_le_integral_abs.trans (by simpa only [Real.norm_eq_abs] using hAll.2))

set_option maxHeartbeats 4500000 in
theorem integral_exp_neg_mul_poissonSwitchBridgeEnergyPositiveBiasLaw (N : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    let E := poissonSwitchBridgeEnergyQuadratureSixthDefect N
    let D (s : ℝ) := poissonSwitchBridgeEnergyQuadratureResolventDenominator N (2*u*s)
    let x (k : ℕ) := poissonSwitchBridgeSineVariance (N+k)
    let P := poissonSwitchBridgeEnergyQuadraturePolynomial N
    (∫ y, Real.exp (-u*y) ∂(poissonSwitchBridgeEnergyPositiveBiasLaw N : Measure ℝ)) =
      ∫ s in (0:ℝ)..1, (6*s^5)*((∑' k : ℕ, (x k)^2*(P (x k))^2/(1+(2*u*s)*x k))/(E*(D s)^2)) := by
  intro E D x P
  let κ := (poissonSwitchBridgeEnergyQuadratureIndexLaw N : Measure ℕ)
  let Γ := gammaResolventProductMeasure
  let Z := biasSample N
  let g (y : ℝ) := Real.exp (-u*y)
  let l := poissonSwitchBridgeEnergyQuadratureNode N false
  let h := poissonSwitchBridgeEnergyQuadratureNode N true
  have hZ := measurable_biasSample N
  have hG : Measurable g := Real.continuous_exp.measurable.comp (measurable_id.const_mul _)
  have hPos (k : ℕ) : 0 < x k := poissonSwitchBridgeSineVariance_pos (N+k)
  have hl : 0 < l := poissonSwitchBridgeEnergyQuadratureNode_pos N false
  have hh : 0 < h := poissonSwitchBridgeEnergyQuadratureNode_pos N true
  have hBound (s : ℝ) (hs : 0 ≤ s) (k : ℕ) :
      ∀ᵐ z ∂Γ, 0 ≤ Z (s,k,z) := ae_gammaResolventProductMeasure_nonneg.mono fun z hz ↦
    mul_nonneg (by positivity) (add_nonneg (add_nonneg (mul_nonneg (hPos k).le hz.1)
      (mul_nonneg hl.le hz.2.1)) (mul_nonneg hh.le hz.2.2))
  have hN (y : ℝ) (hy : 0 ≤ y) : ‖g y‖ ≤ 1 := by
    unfold g
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu) hy)
  have hInt : Integrable (fun p ↦ g (Z p)) (biasSourceMeasure N) :=
    Integrable.of_bound (hG.comp hZ).aestronglyMeasurable 1 ((ae_biasSample_nonneg N).mono fun p hp ↦ hN _ hp)
  change (∫ y, g y ∂(biasSourceMeasure N).map Z) = _
  rw [integral_map hZ.aemeasurable hG.aestronglyMeasurable]
  change (∫ p, g (Z p) ∂betaSixOneMeasure.prod (biasIndexGammaMeasure N)) = _
  rw [integral_prod _ hInt,← integral_betaSixOneMeasure_eq]
  apply integral_congr_ae
  filter_upwards [ae_mem_Ioo_betaSixOneMeasure] with s hs
  let b := 2*u*s
  have hb : 0 ≤ b := by unfold b; positivity [hs.1]
  let L (k : ℕ) := (1+b*x k)⁻¹*((1+b*l)^2)⁻¹*((1+b*h)^2)⁻¹
  have hI : Integrable (fun p : ℕ × GammaSource ↦ g (Z (s,p))) (κ.prod Γ) := by
    have hF : Measurable (fun p : ℕ × GammaSource ↦ Z (s,p)) :=
      hZ.comp (measurable_const.prodMk measurable_id)
    apply Integrable.of_bound (hG.comp hF).aestronglyMeasurable 1
    have hM : MeasurableSet {p : ℕ × GammaSource | ‖g (Z (s,p))‖ ≤ (1:ℝ)} :=
      measurableSet_le (hG.comp hF).norm measurable_const
    apply (Measure.ae_prod_iff_ae_ae hM).mpr
    exact ae_of_all _ fun k ↦ (hBound s hs.1.le k).mono fun z hz ↦ hN _ hz
  have hLap (k : ℕ) : (∫ z, g (Z (s,k,z)) ∂Γ) = L k := by
    have he (z : GammaSource) : g (Z (s,k,z)) =
        Real.exp (-(b*x k*z.1+b*l*z.2.1+b*h*z.2.2)) := by
      unfold g Z biasSample b x l h
      congr 1
      ring
    simp_rw [he]
    exact integral_exp_neg_gammaResolventProduct_value
      (mul_nonneg hb (hPos k).le) (mul_nonneg hb hl.le) (mul_nonneg hb hh.le)
  change (∫ y : ℕ × GammaSource, g (Z (s,y)) ∂κ.prod Γ) = _
  rw [integral_prod _ hI]
  simp_rw [hLap]
  have hLI : Integrable L κ := by
    refine Integrable.of_bound (measurable_of_countable L).aestronglyMeasurable 1 (ae_of_all _ fun k ↦ ?_)
    have h₁ : 1 ≤ 1+b*x k := le_add_of_nonneg_right (mul_nonneg hb (hPos k).le)
    have h₂ : 1 ≤ (1+b*l)^2 := one_le_pow₀ (le_add_of_nonneg_right (mul_nonneg hb hl.le))
    have h₃ : 1 ≤ (1+b*h)^2 := one_le_pow₀ (le_add_of_nonneg_right (mul_nonneg hb hh.le))
    rw [Real.norm_of_nonneg (by unfold L; positivity)]
    exact mul_le_one₀ (mul_le_one₀ (inv_le_one_of_one_le₀ h₁) (by positivity) (inv_le_one_of_one_le₀ h₂))
      (by positivity) (inv_le_one_of_one_le₀ h₃)
  rw [integral_poissonSwitchBridgeEnergyQuadratureIndexLaw N hLI]
  have he (k : ℕ) :
      poissonSwitchBridgeEnergyQuadratureIndexWeight N k*L k =
        (E*(D s)^2)⁻¹*((x k)^2*(P (x k))^2/(1+b*x k)) := by
    have hd : D s = (1+b*l)*(1+b*h) :=
      poissonSwitchBridgeEnergyQuadratureResolventDenominator_eq_mul N b
    rw [hd]
    unfold poissonSwitchBridgeEnergyQuadratureIndexWeight L
    change ((x k)^2*(P (x k))^2/E)*((1+b*x k)⁻¹*((1+b*l)^2)⁻¹*((1+b*h)^2)⁻¹) = _
    simp only [mul_pow,mul_inv_rev,div_eq_mul_inv]
    ring
  simp_rw [he,tsum_mul_left]
  rw [div_eq_mul_inv,mul_comm]

end NHBandPoisson.PlanarPoissonSample
