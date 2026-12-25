module

public import NHBandPoisson.CrossoverCenterVaryingSourceTests
public import NHBandPoisson.CrossoverCenterReferenceProduct
public import NHBandPoisson.CrossoverCenterMarkedIntegrand
public import NHBandPoisson.ComplexUnitaryHaar

/-! Bounded physical determinant tests can be integrated over the Haar
anchor and a bounded strict Schur region at moving microscopic offsets. -/

@[expose] public noncomputable section

open Filter MeasureTheory Matrix Set
open scoped Topology ENNReal BoundedContinuousFunction Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k+1)
local notation "J[" l "]" => Fin (l+1)
local notation "G[" k "]" => ComplexUnitary F[k]
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "U[" k "," l "]" => GinibreHermitianComponent (k+1)→RingIncrements (l+1)
local notation "V[" k "," l "]" => (J[l]×(F[k]×F[k])→ℝ)
local notation "Path[" k "]" => C(unitInterval,EuclideanSpace ℂ (F[k]×F[k]))
local notation "FramePath[" k "]" => (C(unitInterval,F[k]→ℝ)×C(unitInterval,F[k]→F[k]→ℂ))
local notation "Strict[" k "]" => FlagLowerEntry (k+1) → ℂ

/-- Bounded tests along the common retained heat and positive-frame charts. -/
def CrossoverCenterBoundedStrictTests
    (k : ℕ) (L W : ℕ→ℕ) (τ δ : ℝ) (ζ : G[k]→M[k])
    (Z : ∀ n,(J[1+L n]→G[k])→V[k,1+L n])
    (B : ProbabilityMeasure Path[k]) (F : ProbabilityMeasure FramePath[k]) : Prop :=
    let l n := 1+L n
    let t n := 3/(2*(W n:ℝ))
    let Ω n := J[l n]→G[k]
    let ν n := ginibreSpectralHeatBridge (k+1) (t n) (l n)
    let Q n := ginibreFrameNormalizedTrueTangentMeasure k (l n) (W n) 0
    let c := Complex.exp ((-τ*(k+1:ℝ)^3/2:ℝ):ℂ)
    let cU := Real.exp (τ*((-14*(k+1:ℝ)^3+7*(k+1:ℝ))/48+(k+1:ℝ)^3/2))
      ∀ b,0<b → b≤δ →
      let νU n := (ν n).withDensity (fun ω ↦ ENNReal.ofReal (crossoverCenterAngularCompactLikelihood b (t n) ζ (Z n) ω))
      let ρ n := Measure.pi (fun _ : J[l n] ↦ ginibreScaledWishartLaw (W n:ℝ) (W n) (k+1))
      let μ n := ((νU n).prod (ρ n)).prod (Q n)
      ∀ (g₀ : G[k]→Path[k]→ᵇℂ),
        Measurable (fun z : G[k]×Path[k] ↦ g₀ z.1 z.2) → (∀ a,‖g₀ a‖≤1) →
      let w n (u : Ω n) := compactPhaseCharacter 1
        (ginibreCyclicOrdinaryAngularAction (finRotate (l n+1)).symm (W n) 0
          (ginibreCyclicCoordinateMatrix (Z n u))).im * crossoverSourceCompactFlatPhase 0 (Z n u)
      let path n (u : Ω n) := crossoverCompactBridgeInterpolatedPath (l n) (crossoverCompactDecodedChartIncrements (Z n u))
      ∀ (dN : ℕ → F[k] → ℂ) (d : F[k] → ℂ), Tendsto dN atTop (𝓝 d) →
        ∀ (η : Measure Strict[k]) [IsFiniteMeasure η] (f fEdge : ℂ→ᵇℂ), UniformContinuous f →
        let η₀ := (complexUnitaryHaar F[k]).prod η
        let A n (z : G[k]×Strict[k]) := schurFlagUpperOfSpectral (dN n) z.2
        let A₀ (z : G[k]×Strict[k]) := schurFlagUpperOfSpectral d z.2
        let clip := crossoverComplexClip (crossoverCenterSourceWeightRadius d) (crossoverCenterSourceWeightRadius_pos d)
        let Elim (z : G[k]×Strict[k]) (p : FramePath[k]) (u : Path[k]) :=
          crossoverPhysicalTensorPaths z.1 (crossoverTensorSource (Matrix.diagonal d) (A₀ z))
            (Real.sqrt (crossoverBrownianTime τ)) (crossoverPhysicalLimitGram p) u
        Tendsto (fun n ↦ ∫ z,(crossoverCenterWishartFieldDetPower (k+1) z.2.1.2).toReal •
            (g₀ z.1.1 (path n z.2.1.1) *
              crossoverCenterBoundedMarkedIntegrand (W n) (dN n) (Z n) (w n) clip f fEdge z.1.1 (A n z.1) z.2)
            ∂η₀.prod (μ n)) atTop
          (𝓝 (∫ z,fEdge c*(∫ v,(cU:ℂ)*crossoverSourceCompactWindingSignTest (k+1) (k+1) v.1*
            ((g₀ z.1 v.1*crossoverCenterSourceContinuumWeight z.1 d (A₀ z) (v.2,v.1)) *
              f (crossoverBlockEulerResponseDeterminant (Elim z v.2 v.1).1 (Elim z v.2 v.1).2))
            ∂(B:Measure Path[k]).prod (F:Measure FramePath[k])) ∂η₀))

set_option maxHeartbeats 4900000 in
theorem exists_crossoverCenterJoint_winding_boundedStrictIntegral
    (k : ℕ) (L W : ℕ→ℕ) (hL : Tendsto L atTop atTop) (hW : ∀ n,0<W n)
    (hWidth : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    {τ : ℝ} (hτ : 0<τ) (hRatio : Tendsto (fun n ↦ ((1+L n+1:ℕ):ℝ)/(W n:ℝ)) atTop (𝓝 τ)) :
    let l n := 1+L n
    let t n := 3/(2*(W n:ℝ))
    let Ω n := J[l n]→G[k]
    let ν n := ginibreSpectralHeatBridge (k+1) (t n) (l n)
    let Q n := ginibreFrameNormalizedTrueTangentMeasure k (l n) (W n) 0
    let T := τ/(2/3)
    let hT : 0<T := div_pos hτ (by norm_num)
    let c := Complex.exp ((-τ*(k+1:ℝ)^3/2:ℝ):ℂ)
    let cU := Real.exp (τ*((-14*(k+1:ℝ)^3+7*(k+1:ℝ))/48+(k+1:ℝ)^3/2))
    ∃ (δ : ℝ) (ζ : G[k]→M[k]) (Z : ∀ n,Ω n→V[k,l n])
      (B : ProbabilityMeasure Path[k]) (F : ProbabilityMeasure FramePath[k]),
      0<δ ∧ Measurable ζ ∧ (∀ n,Measurable (Z n)) ∧
      CrossoverCenterAngularChart (k+1) l δ ζ Z ∧
      crossoverCompactBridgeHasSchedules (k+1) hT B ∧
      (∀ᵐ p ∂(B:Measure Path[k]),p∈crossoverSourceCompactBasedLoopSet (k+1)) ∧
      F=crossoverCholeskyEndpointBridge hT (fun _ ↦ 0) k (crossoverCholeskyEndpointZero k) ∧
      (∃ C : ℝ≥0∞, C≠⊤ ∧ ∀ᶠ n in atTop,
        ((ν n).withDensity (fun ω ↦ ENNReal.ofReal
          (crossoverCenterAngularCompactLikelihood δ (t n) ζ (Z n) ω))) Set.univ≤C) ∧
      CrossoverCenterBoundedStrictTests k L W τ δ ζ Z B F := by
  intro l t Ω ν Q T hT c cU
  obtain ⟨δ,ζ,Z,B,F,hδ,hζ,hZ,hChartData,hBridge,hLoop,hFrame,hTests⟩ :=
    exists_crossoverCenterJoint_winding_movingSourceDeterminantTests k L W hL hW hWidth hτ hRatio
  refine ⟨δ,ζ,Z,B,F,hδ,hζ,hZ,hChartData,hBridge,hLoop,hFrame,(hTests δ hδ le_rfl).1,?_⟩
  unfold CrossoverCenterBoundedStrictTests
  intro l₀ t₀ Ω₀ ν₀ Q₀ c₀ cU₀
  intro b hb hbδ νU ρ μ g₀ hgM hg₀ w path dN d hdN η hη f fEdge hf η₀ A A₀ clip Elim
  obtain ⟨⟨C,hC,hMass⟩,_,hTest⟩ := hTests b hb hbδ
  let : ∀ n, IsProbabilityMeasure (ν n) := fun n ↦ isProbabilityMeasure_ginibreSpectralHeatBridge (k+1)
    (show 0<t n from div_pos (by norm_num) (mul_pos (by norm_num) (by exact_mod_cast hW n))) (l n)
  let : ∀ n, SFinite (ν n) := fun _ ↦ inferInstance
  let : ∀ n, SFinite (νU n) := fun n ↦ inferInstanceAs (SFinite ((ν n).withDensity _))
  let : ∀ n, IsFiniteMeasure (Q n) := fun n ↦
    ⟨(ginibreFrameNormalizedTrueTangentMeasure_univ_le_one _ _ _ _).trans_lt ENNReal.one_lt_top⟩
  let : ∀ n, IsProbabilityMeasure (ginibreScaledWishartLaw (W n:ℝ) (W n) (k+1)) :=
    fun n ↦ isProbabilityMeasure_ginibreScaledWishartLaw_self (k+1) (W n)
  let : ∀ n, IsProbabilityMeasure (ρ n) := fun n ↦ inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  let : ∀ n, SFinite (μ n) := fun n ↦ inferInstanceAs (SFinite (((νU n).prod (ρ n)).prod (Q n)))
  let Ξ n := (Ω n×(J[l n]→M[k]))×U[k,l n]
  let P := G[k] × Strict[k]
  let D n := crossoverCenterWishartFieldDetPower (J:=J[l n]) (k:=k+1) (k+1)
  let I n (z : P) (u : Ξ n) :=
    g₀ z.1 (path n u.1.1) * crossoverCenterBoundedMarkedIntegrand (W n) (dN n) (Z n) (w n) clip f fEdge z.1 (A n z) u
  let Fₙ n (z : P) : ℂ := ∫ u,(D n u.1.2).toReal • I n z u ∂μ n
  let G (z : P) : ℂ := fEdge c*(∫ v,(cU:ℂ)*crossoverSourceCompactWindingSignTest (k+1) (k+1) v.1*
    ((g₀ z.1 v.1*crossoverCenterSourceContinuumWeight z.1 d (A₀ z) (v.2,v.1)) *
      f (crossoverBlockEulerResponseDeterminant (Elim z v.2 v.1).1 (Elim z v.2 v.1).2))
    ∂(B:Measure Path[k]).prod (F:Measure FramePath[k]))
  have hw (n : ℕ) : Measurable (w n) := by
    have hφ := Complex.continuous_im.measurable.comp
      (measurable_crossoverCompactChartAction_comp (W n) 0 (Z n) (hZ n))
    exact ((measurable_compactPhaseCharacter 1).comp hφ).mul
      ((measurable_crossoverSourceCompactFlatPhase 0).comp (hZ n))
  have hPath (n : ℕ) : Measurable (path n) :=
    (measurable_crossoverCompactBridgeInterpolatedPath _).comp
      (measurable_crossoverCompactDecodedChartIncrements.comp (hZ n))
  have hWb (n : ℕ) (z : Ω n) : ‖w n z‖ ≤ 1 := by
    have hG := (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le (l n) 0
      (by norm_num : (0:ℝ)<1) (by simp)).1
    simp only [w,norm_mul,norm_compactPhaseCharacter,norm_crossoverSourceCompactFlatPhase _ _ hG,one_mul,le_rfl]
  have hI (n : ℕ) : Measurable (fun z : P×Ξ n ↦ I n z.1 z.2) := by
    have hA : Measurable (A n) := (continuous_schurFlagUpperOfSpectral.comp
      (continuous_const.prodMk continuous_snd : Continuous (fun z : P ↦ (dN n,z.2)))).measurable
    have hM : Measurable (fun z : P × Ξ n ↦ g₀ z.1.1 (path n z.2.1.1)) :=
      hgM.comp ((measurable_fst.comp measurable_fst).prodMk
        ((hPath n).comp (measurable_fst.comp (measurable_fst.comp measurable_snd))))
    exact
      hM.mul (measurable_crossoverCenterBoundedMarkedIntegrand (W n) (dN n) (Z n) (w n) (hZ n) (hw n)
        clip f fEdge Prod.fst (A n) measurable_fst hA)
  have hFₙ (n : ℕ) : Measurable (Fₙ n) := by
    have hm : Measurable (D n) := measurable_crossoverCenterWishartFieldDetPower _
    have hDM : Measurable (fun z : P × Ξ n ↦ (D n z.2.1.2).toReal) :=
      hm.ennreal_toReal.comp (measurable_snd.comp (measurable_fst.comp measurable_snd))
    exact ((hDM.smul (hI n)).stronglyMeasurable.integral_prod_right' (ν:=μ n)).measurable
  have hPoint (z : P) : Tendsto (fun n ↦ Fₙ n z) atTop (𝓝 (G z)) := by
    let a (d' : F[k] → ℂ) := schurFlagUpperOfSpectral d' z.2
    have ha : Continuous a := continuous_schurFlagUpperOfSpectral.comp (continuous_id.prodMk continuous_const)
    have hA : Tendsto (fun n ↦ A n z) atTop (𝓝 (A₀ z)) := ha.continuousAt.tendsto.comp hdN
    refine (hTest z.1 dN d (fun n ↦ A n z) (A₀ z) hdN hA (g₀ z.1) (hg₀ z.1) f fEdge hf).congr ?_
    intro n
    apply integral_congr_ae
    exact .of_forall fun u ↦ by
      unfold I crossoverCenterBoundedMarkedIntegrand w path D clip
      dsimp only [l]
      rw [Complex.real_smul,Complex.real_smul]
      ring
  have hl : Tendsto l atTop atTop := tendsto_atTop_mono (fun n ↦ Nat.le_add_left _ _) hL
  have hRat : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ) := by
    simpa only [l,Nat.cast_add,Nat.cast_one] using hRatio
  let m n := ∫⁻ u,D n u ∂ρ n
  let σ n := ((νU n).prod (crossoverCenterWishartRadialTilt k (l n) (W n))).prod (Q n)
  let : ∀ n, IsProbabilityMeasure (crossoverCenterWishartRadialTilt k (l n) (W n)) :=
    fun n ↦ isProbabilityMeasure_crossoverCenterWishartRadialTilt k (l n) (W n)
  obtain ⟨hm,_,_,_,_⟩ := exists_tendsto_crossoverCenterWishartRadialTilt_tube k l W hW hWidth hRat
  let K := ‖clip‖ * ‖f‖ * ‖fEdge‖
  have hK : 0≤K := by unfold K; positivity
  have hBound : ∀ᶠ n in atTop,∀ z,‖Fₙ n z‖≤2*(K*C.toReal) := by
    filter_upwards [hMass,hm.eventually_const_lt (by norm_num : (0:ℝ≥0∞)<1),
      hm.eventually_lt_const (by norm_num : (1:ℝ≥0∞)<2)] with n hν h₀ h₂ z
    have h₂' : m n < ⊤ := h₂.trans (by norm_num)
    have hFin : σ n univ ≤ C := by
      unfold σ
      rw [← univ_prod_univ,Measure.prod_prod,← univ_prod_univ,Measure.prod_prod,
        measure_univ (μ:=crossoverCenterWishartRadialTilt k (l n) (W n)),mul_one]
      exact (mul_le_mul' hν (ginibreFrameNormalizedTrueTangentMeasure_univ_le_one _ _ _ _)).trans_eq
        (mul_one _)
    let : IsFiniteMeasure (σ n) := ⟨hFin.trans_lt hC.lt_top⟩
    have hInt : ‖∫ u,I n z u ∂σ n‖ ≤ K*C.toReal := by
      refine (norm_integral_le_of_norm_le_const (ae_of_all _ fun u ↦ ?_)).trans
        (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hC hFin) hK)
      unfold I
      rw [norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) ((g₀ z.1).norm_coe_le_norm _ |>.trans (hg₀ z.1))).trans ?_
      exact norm_crossoverCenterBoundedMarkedIntegrand_le _ _ _ _ _ _ _ _ _ _ (hWb n u.1.1)
    change ‖∫ u,(D n u.1.2).toReal • I n z u ∂μ n‖ ≤ _
    rw [integral_crossoverCenterWishartFieldDetPower_eq_scaled_tilt (νU n) (Q n) k (l n) (W n)
      h₀ h₂',norm_smul,Real.norm_of_nonneg ENNReal.toReal_nonneg]
    have hm₂ : (m n).toReal≤2 := by
      simpa only [ENNReal.toReal_ofNat] using ENNReal.toReal_mono (by norm_num : (2:ℝ≥0∞)≠⊤) h₂.le
    exact mul_le_mul hm₂ hInt (norm_nonneg _) (by norm_num)
  have hLimit := tendsto_integral_filter_of_dominated_convergence
    (μ:=η₀) (fun _ ↦ 2*(K*C.toReal))
    (.of_forall fun n ↦ (hFₙ n).aestronglyMeasurable)
    (hBound.mono fun _ h ↦ ae_of_all _ h) (integrable_const _) (ae_of_all _ hPoint)
  refine hLimit.congr' ?_
  filter_upwards [hMass,hm.eventually_const_lt (by norm_num : (0:ℝ≥0∞)<1),
    hm.eventually_lt_const (by norm_num : (1:ℝ≥0∞)<2)] with n hν h₀ h₂
  have h₂' : m n < ⊤ := h₂.trans (by norm_num)
  have hFin : σ n Set.univ ≤ C := by
    unfold σ
    rw [← Set.univ_prod_univ,Measure.prod_prod,← Set.univ_prod_univ,Measure.prod_prod,
      measure_univ (μ:=crossoverCenterWishartRadialTilt k (l n) (W n)),mul_one]
    exact (mul_le_mul' hν (ginibreFrameNormalizedTrueTangentMeasure_univ_le_one _ _ _ _)).trans_eq
      (mul_one _)
  let : IsFiniteMeasure (σ n) := ⟨hFin.trans_lt hC.lt_top⟩
  let d₀ (z : P×Ξ n) := D n z.2.1.2
  let I₀ (z : P×Ξ n) := I n z.1 z.2
  have hd₀ : Measurable d₀ :=
    (measurable_crossoverCenterWishartFieldDetPower _).comp measurable_snd.fst.snd
  have hdF : ∀ᵐ z ∂η₀.prod (μ n),d₀ z<⊤ := .of_forall fun z ↦
    (ENNReal.prod_ne_top fun _ _ ↦ ENNReal.ofReal_ne_top).lt_top
  have hInt : Integrable I₀ (η₀.prod (σ n)) :=
    (integrable_const K).mono' (hI n).aestronglyMeasurable (ae_of_all _ fun z ↦ by
      unfold I₀ I
      rw [norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) ((g₀ z.1.1).norm_coe_le_norm _ |>.trans (hg₀ z.1.1))).trans ?_
      exact norm_crossoverCenterBoundedMarkedIntegrand_le _ _ _ _ _ _ _ _ _ _ (hWb n z.2.1.1))
  have hEq := crossoverCenterReferenceProduct_withDensity_rankDet η₀ (νU n) (Q n) k (l n) (W n) h₀ h₂'
  have hInt' : Integrable I₀ ((η₀.prod (μ n)).withDensity d₀) :=
    hEq.symm ▸ hInt.smul_measure h₂'.ne
  have hFinal := (integrable_withDensity_iff_integrable_smul' hd₀ hdF).mp hInt'
  exact (integral_prod _ hFinal).symm

end NHBandPoisson
