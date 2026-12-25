module

public import NHBandPoisson.PoissonSwitchBridgeEnergyMeanCorrectedLaplace

/-! Replacing the independent omitted energy by a Gaussian with its
exact mean and variance preserves the two moments of the bridge law. -/

@[expose] public noncomputable section

open Function MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory

namespace NHBandPoisson.PlanarPoissonSample

def poissonSwitchBridgeEnergyGaussianRemainderLaw (N : ℕ) : ProbabilityMeasure ℝ :=
  ⟨gaussianReal (poissonSwitchBridgeEnergyOmittedMean N)
    (poissonSwitchBridgeEnergyOmittedVariance N).toNNReal, inferInstance⟩

def poissonCountNormalizedSwitchBridgeEnergyWithRemainderLaw
    (N : ℕ) (R : ProbabilityMeasure ℝ) : ProbabilityMeasure ℝ :=
  (poissonSwitchBrownianBridgePathLaw.prod R).map
    (fun p ↦ (4/Real.pi)⁻¹*(poissonSwitchBridgeEnergyPartialSum N p.1+p.2))

def poissonCountNormalizedSwitchBridgeEnergyMomentMatchedLaw (N : ℕ) : ProbabilityMeasure ℝ :=
  poissonCountNormalizedSwitchBridgeEnergyWithRemainderLaw N (poissonSwitchBridgeEnergyGaussianRemainderLaw N)

theorem poissonCountNormalizedSwitchBridgeEnergyWithRemainderLaw_eq_finite_gaussian_product
    (N : ℕ) (R : ProbabilityMeasure ℝ) :
    (poissonCountNormalizedSwitchBridgeEnergyWithRemainderLaw N R : Measure ℝ) =
      ((Measure.pi (fun _ : Fin N ↦ gaussianReal 0 1)).prod
        (R : Measure ℝ)).map
      (fun p ↦ (∑ i : Fin N, ((4/Real.pi)⁻¹ * poissonSwitchBridgeSineVariance i.val)*(p.1 i)^2) +
        (4/Real.pi)⁻¹*p.2) := by
  let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
  let ν := (R : Measure ℝ)
  let P := Measure.pi (fun _ : Fin N ↦ gaussianReal 0 1)
  let c := (4/Real.pi)⁻¹
  let X (f : C(unitInterval, ℝ)) := c * poissonSwitchBridgeEnergyPartialSum N f
  let Y (x : Fin N → ℝ) := ∑ i : Fin N, (c*poissonSwitchBridgeSineVariance i.val)*(x i)^2
  let F (x : ℝ × ℝ) := x.1+c*x.2
  have hX : Measurable X := (continuous_poissonSwitchBridgeEnergyPartialSum N).measurable.const_mul c
  have hY : Measurable Y := Finset.measurable_fun_sum _ fun i _ ↦
    ((measurable_pi_apply i : Measurable (fun x : Fin N → ℝ ↦ x i)).pow_const 2).const_mul _
  have hF : Measurable F := measurable_fst.add (measurable_snd.const_mul c)
  have hMap : μ.map X = P.map Y :=
    poissonCountNormalizedSwitchBridgeEnergyTruncatedLaw_eq_finite_gaussian_sum N
  have hProd (Z : Type 0) [MeasurableSpace Z] (A : Measure Z) (K : Z → ℝ) (hK : Measurable K) :
      ((A.map K).prod ν).map F = (A.prod ν).map (fun p : Z × ℝ ↦ K p.1+c*p.2) := by
    have he := Measure.map_prod_map A ν hK measurable_id
    rw [Measure.map_id] at he
    rw [he, Measure.map_map hF (hK.prodMap measurable_id)]
    rfl
  change (μ.prod ν).map (fun p ↦ c*(poissonSwitchBridgeEnergyPartialSum N p.1+p.2)) =
    (P.prod ν).map (fun p ↦ Y p.1+c*p.2)
  calc
    _ = (μ.prod ν).map (fun p : C(unitInterval, ℝ) × ℝ ↦ X p.1+c*p.2) := by
      congr 1
      funext p
      simp only [X, mul_add]
    _ = ((μ.map X).prod ν).map F := (hProd (C(unitInterval, ℝ)) μ X hX).symm
    _ = ((P.map Y).prod ν).map F := by rw [hMap]
    _ = _ := hProd (Fin N → ℝ) P Y hY

theorem poissonCountNormalizedSwitchBridgeEnergyMomentMatchedLaw_eq_finite_gaussian_product
    (N : ℕ) :
    (poissonCountNormalizedSwitchBridgeEnergyMomentMatchedLaw N : Measure ℝ) =
      ((Measure.pi (fun _ : Fin N ↦ gaussianReal 0 1)).prod
        (poissonSwitchBridgeEnergyGaussianRemainderLaw N : Measure ℝ)).map
      (fun p ↦ (∑ i : Fin N, ((4/Real.pi)⁻¹ * poissonSwitchBridgeSineVariance i.val)*(p.1 i)^2) +
        (4/Real.pi)⁻¹*p.2) :=
  poissonCountNormalizedSwitchBridgeEnergyWithRemainderLaw_eq_finite_gaussian_product N _

def poissonSwitchBridgeEnergyMomentMatchedLaplace (u : ℝ) (N : ℕ) : ℝ :=
  poissonSwitchBridgeEnergyMeanCorrectedLaplace u N *
    Real.exp (u^2 * poissonSwitchBridgeEnergyOmittedVariance N / 2)

theorem integral_exp_neg_mul_poissonCountNormalizedSwitchBridgeEnergyWithRemainderLaw
    (u : ℝ) (N : ℕ) (R : ProbabilityMeasure ℝ) :
    (∫ x, Real.exp (-u*x) ∂(poissonCountNormalizedSwitchBridgeEnergyWithRemainderLaw N R : Measure ℝ)) =
      poissonSwitchBridgeEnergyPartialLaplace (u/(4/Real.pi)) N *
        (∫ y, Real.exp (-(u/(4/Real.pi))*y) ∂(R:Measure ℝ)) := by
  let S := poissonSwitchBridgeEnergyPartialSum N
  let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
  let ν := (R:Measure ℝ)
  let c := (4/Real.pi)⁻¹
  let v := u/(4/Real.pi)
  let F (p : C(unitInterval, ℝ) × ℝ) := c*(S p.1+p.2)
  let G (x : ℝ) := Real.exp (-u*x)
  have hS : Measurable S := (continuous_poissonSwitchBridgeEnergyPartialSum N).measurable
  have hF : Measurable F := ((hS.comp measurable_fst).add measurable_snd).const_mul c
  have hG : Measurable G := Real.continuous_exp.measurable.comp (measurable_id.const_mul (-u))
  change (∫ x, G x ∂(μ.prod ν).map F) = _
  rw [integral_map hF.aemeasurable hG.aestronglyMeasurable]
  have hExp (p : C(unitInterval, ℝ) × ℝ) :
      G (F p) = Real.exp (-v*S p.1)*Real.exp (-v*p.2) := by
    unfold F G v c
    rw [← Real.exp_add, div_eq_mul_inv]
    congr 1
    ring
  change (∫ p, G (F p) ∂μ.prod ν) = _
  simp_rw [hExp]
  rw [integral_prod_mul (μ := μ) (ν := ν) (fun f ↦ Real.exp (-v*S f)) (fun x ↦ Real.exp (-v*x))]
  rfl

theorem integral_exp_neg_mul_poissonCountNormalizedSwitchBridgeEnergyMomentMatchedLaw
    (u : ℝ) (N : ℕ) :
    (∫ x, Real.exp (-u*x) ∂(poissonCountNormalizedSwitchBridgeEnergyMomentMatchedLaw N : Measure ℝ)) =
      poissonSwitchBridgeEnergyMomentMatchedLaplace (u/(4/Real.pi)) N := by
  let S := poissonSwitchBridgeEnergyPartialSum N
  let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
  let m := poissonSwitchBridgeEnergyOmittedMean N
  let V := poissonSwitchBridgeEnergyOmittedVariance N
  let ν := gaussianReal m V.toNNReal
  let v := u/(4/Real.pi)
  change (∫ x, Real.exp (-u*x) ∂(poissonCountNormalizedSwitchBridgeEnergyWithRemainderLaw N _ : Measure ℝ)) = _
  rw [integral_exp_neg_mul_poissonCountNormalizedSwitchBridgeEnergyWithRemainderLaw]
  change poissonSwitchBridgeEnergyPartialLaplace v N * (∫ x, Real.exp (-v*x) ∂ν) = _
  have hν : (∫ x, Real.exp (-v*x) ∂ν) = Real.exp (-v*m + v^2*V/2) := by
    change mgf (fun x : ℝ ↦ x) (gaussianReal m V.toNNReal) (-v) = _
    rw [mgf_fun_id_gaussianReal, Real.coe_toNNReal _ (poissonSwitchBridgeEnergyOmittedVariance_nonneg N)]
    change Real.exp (m*(-v)+V*(-v)^2/2) = _
    congr 1
    ring
  rw [hν, Real.exp_add]
  unfold poissonSwitchBridgeEnergyMomentMatchedLaplace poissonSwitchBridgeEnergyMeanCorrectedLaplace
    poissonSwitchBridgeEnergyPartialLaplace
  change (∫ f, Real.exp (-v*S f) ∂μ) * (Real.exp (-v*m) * Real.exp (v^2*V/2)) =
    (Real.exp (-v*m) * (∫ f, Real.exp (-v*S f) ∂μ)) * Real.exp (v^2*V/2)
  ring

theorem poissonCountNormalizedSwitchBridgeEnergyMomentMatchedLaw_moments (N : ℕ) :
    let P := (poissonCountNormalizedSwitchBridgeEnergyMomentMatchedLaw N : Measure ℝ)
    let Q := (poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ)
    (∫ x, x ∂P) = (∫ x, x ∂Q) ∧ variance id P = variance id Q := by
  intro P Q
  let E := unitIntervalPathEnergy
  let S := poissonSwitchBridgeEnergyPartialSum N
  let R (f : C(unitInterval, ℝ)) := E f-S f
  let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
  let m := poissonSwitchBridgeEnergyOmittedMean N
  let V := poissonSwitchBridgeEnergyOmittedVariance N
  let ν := gaussianReal m V.toNNReal
  let c := (4/Real.pi)⁻¹
  let X (p : C(unitInterval, ℝ) × ℝ) := S p.1
  let Y (p : C(unitInterval, ℝ) × ℝ) := p.2
  let F (p : C(unitInterval, ℝ) × ℝ) := X p+Y p
  have hE : Measurable E := continuous_unitIntervalPathEnergy.measurable
  have hS : Measurable S := (continuous_poissonSwitchBridgeEnergyPartialSum N).measurable
  have hR : Measurable R := hE.sub hS
  have hX : Measurable X := hS.comp measurable_fst
  have hY : Measurable Y := measurable_snd
  have hF : Measurable F := hX.add hY
  have hE₂ : MemLp E 2 μ :=
    (memLp_two_iff_integrable_sq hE.aestronglyMeasurable).mpr
      integrable_energy_sq_and_integral_poissonSwitchBrownianBridgePathLaw.1
  obtain ⟨hR₂,hV⟩ := memLp_two_and_variance_poissonSwitchBridgeEnergy_remainder N
  have hS₂ : MemLp S 2 μ := by
    have hEq : S = E-R := by
      funext f
      change S f = E f-(E f-S f)
      ring
    rw [hEq]
    exact hE₂.sub hR₂
  have hπ₁ : MeasurePreserving Prod.fst (μ.prod ν) μ := measurePreserving_fst
  have hπ₂ : MeasurePreserving Prod.snd (μ.prod ν) ν := measurePreserving_snd
  have hX₂ : MemLp X 2 (μ.prod ν) := hS₂.comp_measurePreserving hπ₁
  have hY₂ : MemLp Y 2 (μ.prod ν) := (memLp_id_gaussianReal 2).comp_measurePreserving hπ₂
  have hInd : IndepFun X Y (μ.prod ν) := indepFun_prod hS measurable_id
  have hQ : Q = μ.map (fun f ↦ c*E f) := congrArg ProbabilityMeasure.toMeasure
    poissonCountNormalizedSwitchBridgeEnergyLimitLaw_eq_scaledPathEnergy
  have hP : P = (μ.prod ν).map (fun p ↦ c*F p) := rfl
  have hEX : (fun f ↦ S f+R f) = E := by
    funext f
    unfold R
    ring
  have hI : (∫ f, R f ∂μ) = m := integral_poissonSwitchBridgeEnergy_remainder_eq_omittedMean N
  have hVarX : variance X (μ.prod ν) = variance S μ := by
    change variance (S ∘ Prod.fst) (μ.prod ν) = _
    rw [← variance_map hS.aemeasurable hπ₁.measurable.aemeasurable, hπ₁.map_eq]
  have hVarY : variance Y (μ.prod ν) = V := by
    change variance (id ∘ Prod.snd) (μ.prod ν) = _
    rw [← variance_map measurable_id.aemeasurable hπ₂.measurable.aemeasurable,
      hπ₂.map_eq, variance_id_gaussianReal, Real.coe_toNNReal _ (poissonSwitchBridgeEnergyOmittedVariance_nonneg N)]
  have hVar : variance F (μ.prod ν) = variance E μ := by
    unfold F
    rw [hInd.variance_fun_add hX₂ hY₂, hVarX, hVarY,
      ← hEX, (indepFun_poissonSwitchBridgeEnergyPartialSum_remainder N).variance_fun_add hS₂ hR₂, hV]
  have hRX (f : C(unitInterval, ℝ)) : E f = S f + R f := (congrFun hEX f).symm
  have hMean : (∫ p, F p ∂μ.prod ν) = ∫ f, E f ∂μ := by
    simp_rw [hRX]
    unfold F
    rw [integral_add (hX₂.integrable (by simp)) (hY₂.integrable (by simp)),
      integral_add (hS₂.integrable (by simp)) (hR₂.integrable (by simp))]
    have hx : (∫ p, X p ∂μ.prod ν) = ∫ f, S f ∂μ := by
      change (∫ p, S (Prod.fst p) ∂μ.prod ν) = _
      rw [← integral_map hπ₁.measurable.aemeasurable hS.aestronglyMeasurable, hπ₁.map_eq]
    have hy : (∫ p, Y p ∂μ.prod ν) = m := by
      change (∫ p, id (Prod.snd p) ∂μ.prod ν) = _
      rw [← integral_map hπ₂.measurable.aemeasurable measurable_id.aestronglyMeasurable,
        hπ₂.map_eq]
      exact integral_id_gaussianReal
    rw [hx,hy,hI]
  rw [hP,hQ]
  constructor
  · rw [integral_map (hF.const_mul c).aemeasurable
      (f := fun x : ℝ ↦ x) measurable_id.aestronglyMeasurable,
      integral_map (hE.const_mul c).aemeasurable
        (f := fun x : ℝ ↦ x) measurable_id.aestronglyMeasurable]
    change (∫ p, c*F p ∂μ.prod ν) = ∫ f, c*E f ∂μ
    rw [integral_const_mul, integral_const_mul, hMean]
  · rw [variance_id_map (hF.const_mul c).aemeasurable, variance_id_map (hE.const_mul c).aemeasurable,
      variance_const_mul, variance_const_mul, hVar]

end NHBandPoisson.PlanarPoissonSample
