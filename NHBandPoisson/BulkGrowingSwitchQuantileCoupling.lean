module

public import NHBandPoisson.BandSwitchEmpiricalCDF
public import NHBandPoisson.PoissonSwitchQuantileLimit
public import NHBandPoisson.PoissonCountNormalizedSwitchEndpointBridge

/-! A common continuous approximation for the two observed-count
empirical processes, with each view using its own observed count. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory
open scoped Topology

namespace NHBandPoisson

open PlanarPoissonSample

def poissonDiagonalCountNormalizedSwitchBridgePathLaw : ProbabilityMeasure (Bool → C(unitInterval, ℝ)) :=
  poissonCountNormalizedSwitchBridgePathLimitLaw.map (fun f _ ↦ f)

theorem poissonDiagonalCountNormalizedSwitchBridgePathLaw_map_neg :
    poissonDiagonalCountNormalizedSwitchBridgePathLaw.map (fun g ↦ -g) =
      poissonDiagonalCountNormalizedSwitchBridgePathLaw := by
  apply ProbabilityMeasure.toMeasure_injective
  let Q := (poissonCountNormalizedSwitchBridgePathLimitLaw : Measure C(unitInterval, ℝ))
  let d (f : C(unitInterval, ℝ)) (_ : Bool) := f
  let N (f : C(unitInterval, ℝ)) := -f
  let K (f : Bool → C(unitInterval, ℝ)) := -f
  have hd : Measurable d := (continuous_pi fun _ ↦ continuous_id).measurable
  have hN : Measurable N := continuous_neg.measurable
  have hK : Measurable K := continuous_neg.measurable
  have hS : Q.map N = Q := congrArg ProbabilityMeasure.toMeasure
    poissonCountNormalizedSwitchBridgePathLimitLaw_map_neg
  have he : K ∘ d = d ∘ N := rfl
  change (Q.map d).map K = Q.map d
  rw [Measure.map_map hK hd,he,← Measure.map_map hd hN,hS]

def bandJointSwitchEndpointFluctuation {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℕ)
    (A : BandMatrix W L) (b : Bool) : ℝ :=
  bandJointRawCenteredSwitchProfile s z r A b 1

theorem measurable_bandJointSwitchEndpointFluctuation {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℕ) :
    Measurable (bandJointSwitchEndpointFluctuation (W:=W) (L:=L) s z r) :=
  Measurable.of_eval fun b ↦ measurable_bandJointRawCenteredSwitchProfile_eval s z r b 1

def poissonDiagonalSwitchEndpointCountNormalizedBridgeLaw :
    ProbabilityMeasure ((Bool → ℝ) × (Bool → C(unitInterval, ℝ))) :=
  (poissonSwitchGaussianLimitLaw.prod poissonCountNormalizedSwitchBridgePathLimitLaw).map
    (fun x ↦ (fun _ ↦ x.1,fun _ ↦ x.2))

theorem poissonDiagonalSwitchEndpointCountNormalizedBridgeLaw_map_snd :
    poissonDiagonalSwitchEndpointCountNormalizedBridgeLaw.map Prod.snd =
      poissonDiagonalCountNormalizedSwitchBridgePathLaw := by
  apply ProbabilityMeasure.toMeasure_injective
  let M := (poissonSwitchGaussianLimitLaw:Measure ℝ)
  let N := (poissonCountNormalizedSwitchBridgePathLimitLaw:Measure C(unitInterval, ℝ))
  let d (f : C(unitInterval, ℝ)) (_ : Bool) := f
  let j (x : ℝ × C(unitInterval, ℝ)) := ((fun _ : Bool ↦ x.1),d x.2)
  have hd : Continuous d := continuous_pi fun _ ↦ continuous_id
  have hj : Continuous j := (continuous_pi fun _ ↦ continuous_fst).prodMk (hd.comp continuous_snd)
  change ((M.prod N).map j).map Prod.snd = N.map d
  rw [Measure.map_map measurable_snd hj.measurable,
    show Prod.snd ∘ j = d ∘ Prod.snd from rfl,← Measure.map_map hd.measurable measurable_snd,
    Measure.map_snd_prod,measure_univ,one_smul]

set_option maxHeartbeats 10000000 in
theorem exists_bandGrowingCountNormalizedSwitchEndpointCDFPathCoupling
    (hOrder : BulkRingOpenOrderedSpectralCoupling)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ)
    (hDensity : ∃ c > (0:ℝ), ∀ n, c ≤ bulkMeanDensityLimit (W n) (z n)) :
    let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
    let Ω := (State × ℝ) × (∀ n, BandMatrix (W n) (L n))
    ∃ r : ℕ → ℕ, (∀ n, 0 < r n) ∧ Tendsto r atTop atTop ∧
      Tendsto (fun n ↦ (r n:ℝ)/s n) atTop (𝓝 0) ∧
      ∃ (P : Measure Ω) (_ : IsProbabilityMeasure P) (G : ℕ → Ω → Bool → C(unitInterval, ℝ))
        (hG : ∀ n, Measurable (G n)),
        (∀ n, P.map (fun p ↦ p.2 n) = matrixLaw (W n) (L n)) ∧
        (∀ n p b, G n p b 0 = 0 ∧ G n p b 1 = 0) ∧
        (∀ᵐ p ∂P, ∀ b, Tendsto (fun n ↦ Real.sqrt
          (bandSegmentSwitchCountAtNat (s n) (z n) (r n) (p.2 n) b)) atTop atTop) ∧
        (∀ᵐ p ∂P, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ b u,
          |Real.sqrt (bandSegmentSwitchCountAtNat (s n) (z n) (r n) (p.2 n) b)*
            ((bandSwitchEmpiricalCDF (s n) (z n) (r n) (p.2 n) b u:ℝ)-(u:ℝ))-G n p b u| < ε) ∧
        Tendsto (fun n ↦ observationLaw P
          (f:=fun p : Ω ↦ (bandJointSwitchEndpointFluctuation (s n) (z n) (r n) (p.2 n),G n p))
          (((measurable_bandJointSwitchEndpointFluctuation (s n) (z n) (r n)).comp
            (show Measurable (fun p : Ω ↦ p.2 n) from (measurable_pi_apply n).comp measurable_snd)).prodMk (hG n))) atTop
          (𝓝 poissonDiagonalSwitchEndpointCountNormalizedBridgeLaw) := by
  intro s Ω
  obtain ⟨r,hr₀,hr,hShrink,P,hTarget,hSource,hApprox⟩ :=
    exists_bandGrowingRawSwitchProfileApproximationCoupling hOrder hδ hδ' W L hW hL hN hScale z hz hDensity
  let τ (p : Ω) := p.1.1
  let A (n : ℕ) (p : Ω) := p.2 n
  have hτ : MeasurePreserving τ P law := by
    refine ⟨measurable_fst.comp measurable_fst,?_⟩
    change P.map (Prod.fst ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_fst measurable_fst,hTarget,Measure.map_fst_prod,measure_univ,one_smul]
  have hA n : Measurable (A n) := (measurable_pi_apply n).comp measurable_snd
  have hP : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hτ.measurable.aemeasurable).mp (hτ.map_eq.symm ▸ inferInstance)
  let d (f : C(unitInterval, ℝ)) (_ : Bool) := f
  let B (n : ℕ) := unitIntervalBridge ∘ poissonInterpolatedCenteredSwitchPath (r n)
  let X (n : ℕ) := d ∘ B n ∘ τ
  let R (n : ℕ) (p : Ω) := bandSwitchCountRealRate (s n) (z n) (r n) (A n p)
  let G (n : ℕ) (p : Ω) (b : Bool) := (Real.sqrt (R n p b))⁻¹ • X n p b
  have hd : Continuous d := continuous_pi fun _ ↦ continuous_id
  have hB n : Measurable (B n) :=
    continuous_unitIntervalBridge.measurable.comp (measurable_poissonInterpolatedCenteredSwitchPath _)
  have hX n : Measurable (X n) := hd.measurable.comp ((hB n).comp hτ.measurable)
  have hRm n : Measurable (R n) := (measurable_bandSwitchCountRealRate _ _ _).comp (hA n)
  have hG n : Measurable (G n) := measurable_coord_invSqrt_smul_observation (hX n) (hRm n)
  let c := 4/Real.pi
  have hc : 0 < c := by unfold c; positivity
  have hRate : ∀ᵐ p ∂P, Tendsto (fun n ↦ R n p) atTop (𝓝 (fun _ ↦ c)) :=
    ae_tendsto_bandSwitchCountRealRate_of_rawCoupling P hτ W L r s z A hr (hApprox.mono fun _ h ↦ h.2)
  refine ⟨r,hr₀,hr,hShrink,P,hP,G,hG,hSource,?_,?_,?_,?_⟩
  · intro n p b
    simp [G,X,B,d]
  · exact hRate.mono fun p hp b ↦
      tendsto_sqrt_count_atTop_of_tendsto_rate hc hr ((tendsto_pi_nhds.mp hp) b)
  · filter_upwards [hRate,hApprox] with p hp hq
    let a := Real.sqrt (c/2)
    have ha : 0 < a := Real.sqrt_pos_of_pos (half_pos hc)
    have hRateBound : ∀ᶠ n in atTop, ∀ b, c/2 < R n p b :=
      eventually_all.mpr fun b ↦ ((tendsto_pi_nhds.mp hp) b).eventually (lt_mem_nhds (half_lt_self hc))
    intro ε hε
    filter_upwards [hRateBound,hq.2 (ε*a/4) (by positivity)] with n hn hApp b u
    let k := (Real.sqrt (R n p b))⁻¹
    have hK : 0 ≤ k := by unfold k; positivity
    have hK' : k ≤ a⁻¹ := by
      simpa only [k,one_div] using one_div_le_one_div_of_le ha (Real.sqrt_le_sqrt (hn b).le)
    rw [bandSwitchEmpiricalCDF_discrepancy_eq]
    change |k*bandJointRawSwitchBridgeProfile (s n) (z n) (r n) (A n p) b u-k*B n (τ p) u| < ε
    rw [← mul_sub,abs_mul,abs_of_nonneg hK]
    have hE : |bandJointRawSwitchBridgeProfile (s n) (z n) (r n) (A n p) b u-B n (τ p) u| ≤
        2*(ε*a/4) := by
      rw [bandJointRawSwitchBridgeProfile,show B n (τ p) u =
        unitIntervalBridgeProfile (poissonInterpolatedCenteredSwitchPath (r n) (τ p)) u from unitIntervalBridge_apply _ _]
      exact abs_unitIntervalBridgeProfile_sub_le (fun t ↦ (hApp b t).le) u
    calc
      _ ≤ a⁻¹*(2*(ε*a/4)) := mul_le_mul hK' hE (abs_nonneg _) (inv_nonneg.mpr ha.le)
      _ = ε/2 := by field_simp [ha.ne']; ring
      _ < ε := half_lt_self hε
  · let Y := ℝ × C(unitInterval, ℝ)
    let Q := poissonSwitchGaussianLimitLaw.prod poissonSwitchBrownianBridgePathLaw
    let D (x : Y) (_ : Bool) := x
    let F (n : ℕ) (p : Ω) (_ : Bool) :=
      unitIntervalEndpointBridge (poissonInterpolatedCenteredSwitchPath (r n) (τ p))
    let Z (n : ℕ) (p : Ω) (b : Bool) := (F n p b).1
    let Z' (n : ℕ) (p : Ω) := bandJointSwitchEndpointFluctuation (s n) (z n) (r n) (A n p)
    have hD : Continuous D := continuous_pi fun _ ↦ continuous_id
    have hF n : Measurable (F n) := Measurable.of_eval fun _ ↦
      continuous_unitIntervalEndpointBridge.measurable.comp
        ((measurable_poissonInterpolatedCenteredSwitchPath _).comp hτ.measurable)
    have hZ n : Measurable (Z n) := Measurable.of_eval fun b ↦ ((measurable_pi_apply b).comp (hF n)).fst
    have hZ' n : Measurable (Z' n) := (measurable_bandJointSwitchEndpointFluctuation _ _ _).comp (hA n)
    have hFLaw : Tendsto (fun n ↦ observationLaw P (hF n)) atTop (𝓝 (Q.map D)) := by
      refine ((ProbabilityMeasure.continuous_map hD).continuousAt.tendsto.comp
        (tendsto_poissonSwitchEndpointBridgeLaw.comp hr)).congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
      let U := measurable_poissonInterpolatedCenteredSwitchPath (r n)
      let H := continuous_unitIntervalEndpointBridge.measurable
      change (((law.map (poissonInterpolatedCenteredSwitchPath (r n))).map unitIntervalEndpointBridge).map D) =
        P.map (F n)
      rw [Measure.map_map H U,Measure.map_map hD.measurable (H.comp U)]
      change law.map (D ∘ (unitIntervalEndpointBridge ∘ poissonInterpolatedCenteredSwitchPath (r n))) =
        P.map ((D ∘ (unitIntervalEndpointBridge ∘ poissonInterpolatedCenteredSwitchPath (r n))) ∘ τ)
      rw [← Measure.map_map (hD.measurable.comp (H.comp U)) hτ.measurable,hτ.map_eq]
    have h := tendsto_observationLaw_keep_coord_invSqrt_smul_of_ae_tendsto_rate P hF hRm hc hRate hFLaw
    let C (f : C(unitInterval, ℝ)) := (Real.sqrt c)⁻¹ • f
    let N (g : Bool → Y) (b : Bool) := ((g b).1,C (g b).2)
    let J (g : Bool → Y) := (fun b ↦ (g b).1,fun b ↦ (g b).2)
    let K (x : Y) := ((fun _ : Bool ↦ x.1),fun _ : Bool ↦ x.2)
    have hC : Continuous C := continuous_id.const_smul (Real.sqrt c)⁻¹
    have hN : Continuous N := continuous_pi fun b ↦ ((continuous_apply b).fst).prodMk
      (hC.comp (continuous_apply b).snd)
    have hJ : Continuous J := (continuous_pi fun b ↦ (continuous_apply b).fst).prodMk
      (continuous_pi fun b ↦ (continuous_apply b).snd)
    have hK : Continuous K := (continuous_pi fun _ ↦ continuous_fst).prodMk
      (continuous_pi fun _ ↦ continuous_snd)
    have hEq : ((Q.map D).map N).map J = poissonDiagonalSwitchEndpointCountNormalizedBridgeLaw := by
      unfold poissonDiagonalSwitchEndpointCountNormalizedBridgeLaw
      rw [show poissonSwitchGaussianLimitLaw.prod poissonCountNormalizedSwitchBridgePathLimitLaw =
        Q.map (fun x ↦ (x.1,C x.2)) from (probabilityMeasure_prod_map_snd _ _ hC.measurable).symm]
      apply ProbabilityMeasure.toMeasure_injective
      change ((((Q:Measure Y).map D).map N).map J) = ((Q:Measure Y).map (fun x ↦ (x.1,C x.2))).map K
      have hC' : Measurable (fun x : Y ↦ (x.1,C x.2)) :=
        (continuous_fst.prodMk (hC.comp continuous_snd)).measurable
      rw [Measure.map_map hN.measurable hD.measurable,
        Measure.map_map hJ.measurable (hN.measurable.comp hD.measurable),
        Measure.map_map hK.measurable hC']
      rfl
    have hJoint : Tendsto (fun n ↦ observationLaw P ((hZ n).prodMk (hG n))) atTop
        (𝓝 poissonDiagonalSwitchEndpointCountNormalizedBridgeLaw) := by
      change Tendsto _ atTop (𝓝 ((Q.map D).map N)) at h
      have h' := (ProbabilityMeasure.continuous_map hJ).continuousAt.tendsto.comp h
      rw [hEq] at h'
      refine h'.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
      change (P.map (fun p b ↦ ((F n p b).1,(Real.sqrt (R n p b))⁻¹ • (F n p b).2))).map J =
        P.map (fun p ↦ (Z n p,G n p))
      rw [Measure.map_map hJ.measurable (measurable_keep_coord_invSqrt_smul_observation (hF n) (hRm n))]
      rfl
    refine tendsto_observationLaw_of_ae_eventually_dist_lt P
      (fun n ↦ (hZ n).prodMk (hG n)) (fun n ↦ (hZ' n).prodMk (hG n)) ?_ hJoint
    filter_upwards [hApprox] with p hp
    intro ε hε
    filter_upwards [hp.2 (ε/2) (half_pos hε)] with n hn
    apply lt_of_le_of_lt _ (half_lt_self hε)
    rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg]
    apply (dist_pi_le_iff (half_pos hε).le).mpr
    intro b
    rw [dist_comm,Real.dist_eq]
    exact (hn b 1).le

set_option maxHeartbeats 10000000 in
theorem exists_bandGrowingCountNormalizedSwitchCDFPathCoupling
    (hOrder : BulkRingOpenOrderedSpectralCoupling)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ)
    (hDensity : ∃ c > (0:ℝ), ∀ n, c ≤ bulkMeanDensityLimit (W n) (z n)) :
    let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
    let Ω := (State × ℝ) × (∀ n, BandMatrix (W n) (L n))
    ∃ r : ℕ → ℕ, (∀ n, 0 < r n) ∧ Tendsto r atTop atTop ∧
      Tendsto (fun n ↦ (r n:ℝ)/s n) atTop (𝓝 0) ∧
      ∃ (P : Measure Ω) (_ : IsProbabilityMeasure P) (G : ℕ → Ω → Bool → C(unitInterval, ℝ))
        (hG : ∀ n, Measurable (G n)),
        (∀ n, P.map (fun p ↦ p.2 n) = matrixLaw (W n) (L n)) ∧
        (∀ n p b, G n p b 0 = 0 ∧ G n p b 1 = 0) ∧
        (∀ᵐ p ∂P, ∀ b, Tendsto (fun n ↦ Real.sqrt
          (bandSegmentSwitchCountAtNat (s n) (z n) (r n) (p.2 n) b)) atTop atTop) ∧
        (∀ᵐ p ∂P, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ b u,
          |Real.sqrt (bandSegmentSwitchCountAtNat (s n) (z n) (r n) (p.2 n) b)*
            ((bandSwitchEmpiricalCDF (s n) (z n) (r n) (p.2 n) b u:ℝ)-(u:ℝ))-G n p b u| < ε) ∧
        Tendsto (fun n ↦ observationLaw P (hG n)) atTop
          (𝓝 poissonDiagonalCountNormalizedSwitchBridgePathLaw) := by
  intro s Ω
  obtain ⟨r,hr₀,hr,hShrink,P,hP,G,hG,hSource,hEnd,hCount,hApprox,hJoint⟩ :=
    exists_bandGrowingCountNormalizedSwitchEndpointCDFPathCoupling hOrder hδ hδ' W L hW hL hN hScale z hz hDensity
  refine ⟨r,hr₀,hr,hShrink,P,hP,G,hG,hSource,hEnd,hCount,hApprox,?_⟩
  have h := (ProbabilityMeasure.continuous_map continuous_snd).continuousAt.tendsto.comp hJoint
  rw [poissonDiagonalSwitchEndpointCountNormalizedBridgeLaw_map_snd] at h
  refine h.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
  let Z (p : Ω) := bandJointSwitchEndpointFluctuation (s n) (z n) (r n) (p.2 n)
  have hZ : Measurable Z := (measurable_bandJointSwitchEndpointFluctuation _ _ _).comp
    ((measurable_pi_apply n).comp measurable_snd)
  change (P.map (fun p ↦ (Z p,G n p))).map Prod.snd = P.map (G n)
  rw [Measure.map_map measurable_snd (hZ.prodMk (hG n))]
  rfl

end NHBandPoisson
