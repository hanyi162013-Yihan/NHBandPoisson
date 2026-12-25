module

public import NHBandPoisson.PoissonSwitchBridgeEnergyGammaQuadratureBiasIndex
public import NHBandPoisson.FiniteGammaQuantileSum
public import NHBandPoisson.UnitIntervalInteriorLevel

/-! One shape-one gamma and a shape-two gamma for each node realize
the positive reciprocal factors in the quadrature error. -/

@[expose] public noncomputable section

open Function MeasureTheory Set

namespace NHBandPoisson.PlanarPoissonSample

abbrev GammaQuadratureBiasIndex (N : ℕ) {d : ℕ} (hd : 0 < d) :=
  Unit ⊕ PoissonSwitchBridgeEnergyGammaQuadratureNode N hd

def gammaQuadratureBiasShape {N d : ℕ} {hd : 0 < d} (i : GammaQuadratureBiasIndex N hd) : ℝ :=
  Sum.elim (fun _ ↦ 1) (fun _ ↦ 2) i

def gammaQuadratureBiasScale (N : ℕ) {d : ℕ} (hd : 0 < d)
    (i : GammaQuadratureBiasIndex N hd) (p : ℝ × ℕ) : ℝ :=
  2*unitIntervalInteriorLevel p.1*Sum.elim (fun _ ↦ poissonSwitchBridgeTailSineVariance N p.2) Subtype.val i

theorem gammaQuadratureBiasShape_pos {N d : ℕ} {hd : 0 < d} (i : GammaQuadratureBiasIndex N hd) :
    0 < gammaQuadratureBiasShape i := by
  cases i <;> norm_num [gammaQuadratureBiasShape]

theorem gammaQuadratureBiasScale_pos (N : ℕ) {d : ℕ} (hd : 0 < d)
    (i : GammaQuadratureBiasIndex N hd) (p : ℝ × ℕ) : 0 < gammaQuadratureBiasScale N hd i p := by
  unfold gammaQuadratureBiasScale
  apply mul_pos (mul_pos two_pos (unitIntervalInteriorLevel_mem p.1).1)
  cases i with
  | inl => exact poissonSwitchBridgeSineVariance_pos _
  | inr t => exact ((poissonSwitchBridgeEnergyGammaQuadrature N hd).nodes_mem t.val t.property).1

theorem measurable_gammaQuadratureBiasScale (N : ℕ) {d : ℕ} (hd : 0 < d)
    (i : GammaQuadratureBiasIndex N hd) : Measurable (gammaQuadratureBiasScale N hd i) := by
  have h : Measurable (fun p : ℝ × ℕ ↦ 2*unitIntervalInteriorLevel p.1) :=
    (measurable_unitIntervalInteriorLevel.comp measurable_fst).const_mul 2
  cases i with
  | inl =>
    exact h.mul ((measurable_of_countable (poissonSwitchBridgeTailSineVariance N)).comp measurable_snd)
  | inr t => exact h.mul measurable_const

def gammaQuadratureBiasSample (N : ℕ) {d : ℕ} (hd : 0 < d)
    (p : (ℝ × ℕ) × (GammaQuadratureBiasIndex N hd → ℝ)) : ℝ :=
  gammaFiniteSumSample gammaQuadratureBiasShape (fun i ↦ gammaQuadratureBiasScale N hd i p.1) p.2

theorem measurable_gammaQuadratureBiasSample (N : ℕ) {d : ℕ} (hd : 0 < d) :
    Measurable (gammaQuadratureBiasSample N hd) :=
  measurable_parametric_gammaFiniteSumSample (a:=fun i _ ↦ gammaQuadratureBiasShape i)
    (θ:=gammaQuadratureBiasScale N hd) (fun _ ↦ measurable_const) (measurable_gammaQuadratureBiasScale N hd)
    (fun i _ ↦ gammaQuadratureBiasShape_pos i) (gammaQuadratureBiasScale_pos N hd)

theorem gammaQuadratureBiasSample_nonneg (N : ℕ) {d : ℕ} (hd : 0 < d)
    (p : (ℝ × ℕ) × (GammaQuadratureBiasIndex N hd → ℝ)) : 0 ≤ gammaQuadratureBiasSample N hd p :=
  gammaFiniteSumSample_nonneg _ _ gammaQuadratureBiasShape_pos (fun i ↦ gammaQuadratureBiasScale_pos N hd i p.1) p.2

private def biasComponentLaw (N : ℕ) {d : ℕ} (hd : 0 < d) (p : ℝ × ℕ) : ProbabilityMeasure ℝ :=
  finiteGammaSumWithShiftLaw 0 gammaQuadratureBiasShape (fun i ↦ gammaQuadratureBiasScale N hd i p)
    gammaQuadratureBiasShape_pos (fun i ↦ gammaQuadratureBiasScale_pos N hd i p)

private theorem measurePreserving_gammaQuadratureBiasSample (N : ℕ) {d : ℕ} (hd : 0 < d) (p : ℝ × ℕ) :
    MeasurePreserving (fun ω ↦ gammaQuadratureBiasSample N hd (p,ω))
      (uniformUnitLevelProductMeasure (GammaQuadratureBiasIndex N hd)) (biasComponentLaw N hd p : Measure ℝ) := by
  refine ⟨(measurable_gammaQuadratureBiasSample N hd).comp (measurable_const.prodMk measurable_id),?_⟩
  simpa only [gammaQuadratureBiasSample,biasComponentLaw,zero_add] using
    map_gammaFiniteSumSample_uniformUnitLevelProductMeasure 0
    gammaQuadratureBiasShape (fun i ↦ gammaQuadratureBiasScale N hd i p)
    gammaQuadratureBiasShape_pos (fun i ↦ gammaQuadratureBiasScale_pos N hd i p)

set_option maxHeartbeats 2900000 in
theorem integrable_and_mean_gammaQuadratureBiasSample_le (N : ℕ) {d : ℕ} (hd : 0 < d)
    (p : ℝ × ℕ) :
    let μ := uniformUnitLevelProductMeasure (GammaQuadratureBiasIndex N hd)
    let F (ω : GammaQuadratureBiasIndex N hd → ℝ) := gammaQuadratureBiasSample N hd (p,ω)
    Integrable F μ ∧ (∫ ω, F ω ∂μ) ≤ 2*(1+4*(d:ℝ))*poissonSwitchBridgeSineVariance N := by
  intro μ F
  let Q := poissonSwitchBridgeEnergyGammaQuadrature N hd
  let v := poissonSwitchBridgeSineVariance N
  let s := unitIntervalInteriorLevel p.1
  let x := poissonSwitchBridgeTailSineVariance N p.2
  let Γ := (biasComponentLaw N hd p : Measure ℝ)
  have hMP : MeasurePreserving F μ Γ := measurePreserving_gammaQuadratureBiasSample N hd p
  obtain ⟨hI,hM⟩ := integrable_id_and_mean_finiteGammaSumWithShiftLaw 0
    gammaQuadratureBiasShape (fun i ↦ gammaQuadratureBiasScale N hd i p)
    gammaQuadratureBiasShape_pos (fun i ↦ gammaQuadratureBiasScale_pos N hd i p)
  have hEq := integral_map (μ:=μ) hMP.measurable.aemeasurable
    (measurable_id : Measurable (id : ℝ → ℝ)).aestronglyMeasurable
  rw [hMP.map_eq] at hEq
  refine ⟨hMP.integrable_comp_of_integrable hI,hEq.symm.trans_le ?_⟩
  change (∫ x, x ∂Γ) = _ at hM
  change (∫ x, x ∂Γ) ≤ _
  rw [hM,zero_add,Fintype.sum_sum_type,Fintype.sum_unique (fun i : Unit ↦
    gammaQuadratureBiasShape (Sum.inl i : GammaQuadratureBiasIndex N hd)*
      gammaQuadratureBiasScale N hd (Sum.inl i) p)]
  have hv : 0 < v := poissonSwitchBridgeSineVariance_pos N
  have hs := unitIntervalInteriorLevel_mem p.1
  have hx : x ≤ v := strictAnti_poissonSwitchBridgeSineVariance.antitone (Nat.le_add_right N p.2)
  have hA : 2*s*x ≤ 2*v := by
    have hX : 0 ≤ x := (poissonSwitchBridgeSineVariance_pos _).le
    nlinarith [mul_le_mul (show 2*s ≤ 2 by linarith [hs.2]) hx hX (by norm_num : (0:ℝ) ≤ 2)]
  have hB (i : PoissonSwitchBridgeEnergyGammaQuadratureNode N hd) :
      2*(2*s*i.val) ≤ 8*v := by
    have hi := Q.nodes_mem i.val i.property
    have h := mul_le_mul (show 2*s ≤ 2 by linarith [hs.2]) hi.2.le hi.1.le (by norm_num : (0:ℝ) ≤ 2)
    linarith
  have hSum : (∑ i : PoissonSwitchBridgeEnergyGammaQuadratureNode N hd, 2*(2*s*i.val)) ≤ 8*v*(d:ℝ) := by
    calc
      _ ≤ ∑ _ : PoissonSwitchBridgeEnergyGammaQuadratureNode N hd, 8*v := Finset.sum_le_sum fun i _ ↦ hB i
      _ = _ := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
        change (Q.nodes.card:ℝ)*(8*v) = _
        rw [Q.nodes_card]
        ring
  change 1*(2*s*x)+(∑ i : PoissonSwitchBridgeEnergyGammaQuadratureNode N hd, 2*(2*s*i.val)) ≤ _
  linarith

private theorem exp_neg_nat_mul_log {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Real.exp (-(n:ℝ)*Real.log a) = (a^n)⁻¹ := by
  rw [neg_mul,Real.exp_neg,Real.exp_nat_mul,Real.exp_log ha]

set_option maxHeartbeats 4000000 in
theorem integral_exp_neg_mul_gammaQuadratureBiasSample (N : ℕ) {d : ℕ} (hd : 0 < d)
    {u s : ℝ} (hu : 0 ≤ u) (hs : s ∈ Ioo (0:ℝ) 1) (k : ℕ) :
    let Q := poissonSwitchBridgeEnergyGammaQuadrature N hd
    let x := poissonSwitchBridgeTailSineVariance N k
    let D := ∏ t ∈ Q.nodes, (1+(2*u*s)*t)
    (∫ ω, Real.exp (-u*gammaQuadratureBiasSample N hd ((s,k),ω))
      ∂uniformUnitLevelProductMeasure (GammaQuadratureBiasIndex N hd)) =
      (1+(2*u*s)*x)⁻¹*(D^2)⁻¹ := by
  intro Q x D
  let μ := uniformUnitLevelProductMeasure (GammaQuadratureBiasIndex N hd)
  let F (ω : GammaQuadratureBiasIndex N hd → ℝ) := gammaQuadratureBiasSample N hd ((s,k),ω)
  let E (y : ℝ) := Real.exp (-u*y)
  let Γ := (biasComponentLaw N hd (s,k) : Measure ℝ)
  have hM : Measurable E := Real.continuous_exp.measurable.comp (measurable_id.const_mul _)
  have hMP : MeasurePreserving F μ Γ := measurePreserving_gammaQuadratureBiasSample N hd (s,k)
  have h := integral_map (μ:=μ) hMP.measurable.aemeasurable hM.aestronglyMeasurable
  rw [hMP.map_eq] at h
  change (∫ ω, E (F ω) ∂μ) = _
  rw [← h]
  change (∫ y, Real.exp (-u*y) ∂Γ) = _
  unfold Γ biasComponentLaw
  rw [integral_exp_neg_mul_finiteGammaSumWithShiftLaw _ _ _ _ _ hu,mul_zero,Real.exp_zero,one_mul,
    Fintype.prod_sum_type,Fintype.prod_unique (fun i : Unit ↦ Real.exp
      (-gammaQuadratureBiasShape (Sum.inl i : GammaQuadratureBiasIndex N hd)*Real.log
        (1+u*gammaQuadratureBiasScale N hd (Sum.inl i) (s,k))))]
  unfold gammaQuadratureBiasShape gammaQuadratureBiasScale
  simp only [Sum.elim_inl,Sum.elim_inr,unitIntervalInteriorLevel_eq hs]
  have he (y : ℝ) : u*(2*s*y) = (2*u*s)*y := by ring
  simp_rw [he]
  have hP (t : ℝ) (ht : 0 < t) : 0 < 1+(2*u*s)*t := by positivity [hs.1]
  rw [show Real.exp (-(1:ℝ)*Real.log (1+(2*u*s)*x)) = (1+(2*u*s)*x)⁻¹ by
    simpa only [Nat.cast_one,pow_one] using exp_neg_nat_mul_log (hP x (poissonSwitchBridgeSineVariance_pos _)) 1]
  congr 1
  have hProd (i : PoissonSwitchBridgeEnergyGammaQuadratureNode N hd) :
      Real.exp (-(2:ℝ)*Real.log (1+(2*u*s)*i.val)) = ((1+(2*u*s)*i.val)^2)⁻¹ := by
    simpa only [Nat.cast_ofNat] using exp_neg_nat_mul_log (hP i.val (Q.nodes_mem i.val i.property).1) 2
  simp_rw [hProd]
  rw [Finset.prod_inv_distrib,Finset.prod_pow]
  rw [Q.nodes.prod_coe_sort (fun t ↦ 1+(2*u*s)*t)]

end NHBandPoisson.PlanarPoissonSample
