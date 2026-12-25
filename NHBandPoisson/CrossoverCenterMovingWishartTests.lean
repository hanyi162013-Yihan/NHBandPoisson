module

public import NHBandPoisson.CrossoverCenterMovingIdealTests
public import NHBandPoisson.CrossoverCenterWishartMarkedDeterminant

/-! Bounded winding-weighted tests of the actual centered border with
the original Wishart determinant factor converge jointly with tests
of the physical left-edge factor. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal BoundedContinuousFunction Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "G[" k "]" => ComplexUnitary (Fin (k+1))
local notation "M[" k "]" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ
local notation "U[" k "," l "]" => GinibreHermitianComponent (k+1)→RingIncrements (l+1)
local notation "V[" k "," l "]" => (J[l]×(Fin (k+1)×Fin (k+1))→ℝ)
local notation "Path[" k "]" => C(unitInterval,EuclideanSpace ℂ (Fin (k+1)×Fin (k+1)))
local notation "FramePath[" k "]" => (C(unitInterval,Fin (k+1)→ℝ)×C(unitInterval,Fin (k+1)→Fin (k+1)→ℂ))

set_option maxHeartbeats 11000000 in
theorem exists_crossoverCenterJoint_winding_wishartDeterminantTests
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
      ∀ b,0<b → b≤δ →
      let νU n := (ν n).withDensity (fun ω ↦ ENNReal.ofReal (crossoverCenterAngularCompactLikelihood b (t n) ζ (Z n) ω))
      let μ n := (νU n).prod (Q n)
      let ρ n := Measure.pi (fun _ : J[l n] ↦ ginibreScaledWishartLaw (W n:ℝ) (W n) (k+1))
      let μ' n := ((νU n).prod (ρ n)).prod (Q n)
      let γ n (ω : Ω n) := crossoverCompactDecodedChartIncrements (Z n ω)
      let X n (u : U[k,l n]) := ginibreFrameCloseCoordinates (ginibreFrameQuadraticReadout u)
      let φ n (u : Ω n) := (ginibreCyclicOrdinaryAngularAction (finRotate (l n+1)).symm (W n) 0
        (ginibreCyclicCoordinateMatrix (Z n u))).im
      let P n (u : Ω n) := crossoverCompactBridgeInterpolatedPath (l n) (γ n u)
      let R n := crossoverClosedTangentStatePath (k+1) (l n)
      (∃ B₀ : ℝ≥0∞,B₀≠⊤ ∧ ∀ᶠ n in atTop,νU n univ≤B₀) ∧
      (∃ S : ℕ→ℝ, (∀ n,0≤S n) ∧ Tendsto S atTop (𝓝 0) ∧
        Tendsto (fun n ↦ μ n (crossoverCenterPhysicalChartComplement
          (fun z : Ω n×U[k,l n] ↦ Z n z.1) (fun z ↦ ginibreFrameQuadraticReadout z.2) (S n))) atTop (𝓝 0)) ∧
      (∀ e > (0:ℝ≥0∞), ∃ K : Set Path[k], IsCompact K ∧
        ∀ᶠ n in atTop, νU n {ω | P n ω ∉ K} ≤ e) ∧
      ∀ (u₀ : G[k]) (D A : M[k]),
        ∀ (g : (FramePath[k]×Path[k])→ᵇℂ) (f fEdge : ℂ→ᵇℂ), UniformContinuous f →
        let d₀ : ℂ := Real.sqrt (crossoverBrownianTime τ)
        let Elim (p : FramePath[k]) (u : Path[k]) :=
          crossoverPhysicalTensorPaths u₀ (crossoverTensorSource D A) d₀ (crossoverPhysicalLimitGram p) u
        Tendsto (fun n ↦ ∫ z,(crossoverCenterWishartFieldDetPower (k+1) z.1.2).toReal •
          (compactPhaseCharacter 1 (φ n z.1.1)*crossoverSourceCompactFlatPhase 0 (Z n z.1.1)*
          (g (R n z.2,P n z.1.1)*f (crossoverCenterPhysicalBorderDeterminant z.2
            (ginibreClosedHeightReadout u₀ (γ n z.1.1)) z.1.2 (W n) D A))*
          fEdge (crossoverCenterPhysicalEdgeRatioPhaseRemoved
            (X n z.2) (crossoverCenterPhysicalAngularLog u₀ (Z n z.1.1)))) ∂μ' n) atTop
          (𝓝 (fEdge c*(∫ z,(cU:ℂ)*crossoverSourceCompactWindingSignTest (k+1) (k+1) z.1*
            (g (z.2,z.1)*f (crossoverBlockEulerResponseDeterminant (Elim z.2 z.1).1 (Elim z.2 z.1).2))
            ∂(B:Measure Path[k]).prod (F:Measure FramePath[k])))) := by
  intro l t Ω ν Q T hT c cU
  obtain ⟨δ,ζ,Z,B,F,hδ,hζ,hZ,hChartData,hBridge,hLoop,hFrame,hTests⟩ :=
    exists_crossoverCenterJoint_winding_idealDeterminantTests k L W hL hW hWidth hτ hRatio
  refine ⟨δ,ζ,Z,B,F,hδ,hζ,hZ,hChartData,hBridge,hLoop,hFrame,?_⟩
  intro b hb hbδ νU μ ρ μ' γ X φ P R
  obtain ⟨_,⟨B₁,hB₁,hMass⟩,⟨S,hS₀,hS,hChart⟩,_,hTight,hIdeal⟩ := hTests b hb hbδ
  have hl : Tendsto l atTop atTop := tendsto_atTop_mono (fun n ↦ Nat.le_add_left _ _) hL
  have hRat : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ) := by
    simpa only [l,Nat.cast_add,Nat.cast_one] using hRatio
  obtain ⟨m,hm,hQmass⟩ := exists_tendsto_ginibreFrameTrueTangentMeasure_univ k (fun _ ↦ 0)
    (q₀:=0) (δ:=1) le_rfl zero_lt_one le_rfl (fun _ ↦ le_rfl)
    (fun _ ↦ by norm_num) tendsto_const_nhds l W hl hW hWidth hτ hRat
  let : ∀ n,IsFiniteMeasure (Q n) := fun n ↦
    ⟨(ginibreFrameNormalizedTrueTangentMeasure_univ_le_one _ _ _ _).trans_lt ENNReal.one_lt_top⟩
  let : ∀ n,IsProbabilityMeasure (ν n) := fun n ↦ isProbabilityMeasure_ginibreSpectralHeatBridge (k+1)
    (show 0<t n from div_pos (by norm_num) (mul_pos (by norm_num) (by exact_mod_cast hW n))) (l n)
  let : ∀ n,SFinite (ν n) := fun n ↦ inferInstance
  let : ∀ n,SFinite (νU n) := fun n ↦ inferInstanceAs
    (SFinite ((ν n).withDensity (fun ω ↦ ENNReal.ofReal
      (crossoverCenterAngularCompactLikelihood b (t n) ζ (Z n) ω))))
  have hν : ∀ᶠ n in atTop,νU n univ≤B₁ := by
    filter_upwards [hMass,hQmass.eventually_const_lt (ENNReal.ofReal_pos.mpr hm),
      hQmass.eventually_lt_const ENNReal.ofReal_lt_top] with n hn hQ₀ hQ₁
    let : IsProbabilityMeasure (Q n) := isProbabilityMeasure_ginibreFrameNormalizedTrueTangentMeasure hQ₀.ne' hQ₁.ne
    change ((νU n).prod (Q n)) univ≤B₁ at hn
    rw [← univ_prod_univ,Measure.prod_prod,measure_univ (μ:=Q n),mul_one] at hn
    exact hn
  refine ⟨⟨B₁,hB₁,hν⟩,⟨S,hS₀,hS,hChart⟩,hTight,?_⟩
  intro u₀ D A g f fEdge hf d₀ Elim
  let d (n : ℕ) : ℂ := Real.sqrt (crossoverBrownianTime ((l n+1:ℝ)/(W n:ℝ)))
  have hd : Tendsto d atTop (𝓝 d₀) := by
    have hTime : Tendsto (fun n ↦ crossoverBrownianTime ((l n+1:ℝ)/(W n:ℝ))) atTop
        (𝓝 (crossoverBrownianTime τ)) := by
      unfold crossoverBrownianTime
      exact (hRat.const_mul 3).div_const 2
    have hSqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hTime
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp hSqrt
  let p₁ n (z : Ω n×U[k,l n]) := (R n z.2,P n z.1)
  let w₁ n (z : Ω n×U[k,l n]) :=
    compactPhaseCharacter 1 (φ n z.1)*crossoverSourceCompactFlatPhase 0 (Z n z.1)*g (p₁ n z)
  let E₁ n (z : Ω n×U[k,l n]) := crossoverCenterPhysicalEdgeRatioPhaseRemoved (X n z.2)
    (crossoverCenterPhysicalAngularLog u₀ (Z n z.1))
  let w n (z : Ω n×U[k,l n]) := w₁ n z*fEdge (E₁ n z)
  let F₁ n (z : (Ω n×(J[l n]→M[k]))×U[k,l n]) := crossoverCenterPhysicalBorderDeterminant z.2
    (ginibreClosedHeightReadout u₀ (γ n z.1.1)) z.1.2 (W n) D A
  let p n (z : (Ω n×(J[l n]→M[k]))×U[k,l n]) : Ω n×U[k,l n] := (z.1.1,z.2)
  let F₂ n (z : Ω n×U[k,l n]) := crossoverCenterPhysicalSampledDeterminant z.2 u₀ (γ n z.1) (W n) D A
  have hγ (n : ℕ) : Measurable (γ n) := measurable_crossoverCompactDecodedChartIncrements.comp (hZ n)
  have hP (n : ℕ) : Measurable (P n) := (measurable_crossoverCompactBridgeInterpolatedPath _).comp (hγ n)
  have hR (n : ℕ) : Measurable (R n) := measurable_crossoverClosedTangentStatePath _ _
  have hPair (n : ℕ) : Measurable (p₁ n) := ((hR n).comp measurable_snd).prodMk ((hP n).comp measurable_fst)
  have h₂ (n : ℕ) : Measurable (F₂ n) := by
    let F (z : FramePath[k]×Path[k]) := crossoverPhysicalTensorPaths u₀ (crossoverTensorSource D A) (d n)
      (crossoverPhysicalStateGram (l n) z.1) z.2
    have hF : Continuous F := (continuous_crossoverPhysicalTensorPaths u₀ (crossoverTensorSource D A)).comp
      (continuous_const.prodMk (((continuous_crossoverPhysicalStateGram (l n)).comp continuous_fst).prodMk continuous_snd))
    have h := ((continuous_crossoverBlockEulerSampledDeterminant (l n)).comp hF).measurable.comp (hPair n)
    exact h
  have hw (n : ℕ) : Measurable (w n) := by
    have hφ : Measurable (φ n) := Complex.continuous_im.measurable.comp
      (measurable_crossoverCompactChartAction_comp (W n) 0 (Z n) (hZ n))
    have hFlat : Measurable (fun z : Ω n ↦ crossoverSourceCompactFlatPhase 0 (Z n z)) :=
      (measurable_crossoverSourceCompactFlatPhase 0).comp (hZ n)
    have hW₁ : Measurable (w₁ n) :=
      (((measurable_compactPhaseCharacter 1).comp (hφ.comp measurable_fst)).mul
        (hFlat.comp measurable_fst)).mul (g.continuous.measurable.comp (hPair n))
    let r (z : Ω n) : G[k]×V[k,l n] := (u₀,Z n z)
    let v (z : G[k]×V[k,l n]) := @crossoverCenterPhysicalAngularLog k (l n) z.1 z.2
    have hr : Measurable r := measurable_const.prodMk (hZ n)
    have hV : Measurable v := @measurable_crossoverCenterPhysicalAngularLog k (l n)
    have hV' : Measurable (v ∘ r) := hV.comp hr
    have hX : Measurable (X n) :=
      measurable_ginibreFrameCloseCoordinates.comp measurable_ginibreFrameQuadraticReadout
    let q (z : Ω n×U[k,l n]) := (X n z.2,(v ∘ r) z.1)
    have hq : Measurable q := (hX.comp measurable_snd).prodMk (hV'.comp measurable_fst)
    let E (z : (J[l n]→HermitianMatrixCoordinates (k+1))×(J[l n]→M[k])) :=
      @crossoverCenterPhysicalEdgeRatioPhaseRemoved k (l n) z.1 z.2
    have hE : Measurable E := measurable_crossoverCenterPhysicalEdgeRatioPhaseRemoved k (l n)
    have hE' : Measurable (E ∘ q) := hE.comp hq
    exact hW₁.mul (fEdge.continuous.measurable.comp hE')
  have hWb (n : ℕ) (z : Ω n×U[k,l n]) : ‖w n z‖≤‖g‖*‖fEdge‖ := by
    have hG := (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le (l n) 0
      (by norm_num : (0:ℝ)<1) (by simp)).1
    simp only [w,w₁,norm_mul,norm_compactPhaseCharacter,norm_crossoverSourceCompactFlatPhase _ _ hG,one_mul]
    exact mul_le_mul (g.norm_coe_le_norm _) (fEdge.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)
  have hSample := hIdeal u₀ (crossoverTensorSource D A) d d₀ hd g f fEdge (fun _ _ ↦ u₀)
    (fun _ ↦ measurable_const)
  have hEq (n : ℕ) :
      (∫ z,w n z*f (F₂ n z) ∂μ n)=
        ∫ z,compactPhaseCharacter 1 (φ n z.1)*crossoverSourceCompactFlatPhase 0 (Z n z.1)*
          (g (R n z.2,P n z.1)*f (F₂ n z))*fEdge (E₁ n z) ∂μ n := by
    apply integral_congr_ae
    exact .of_forall fun z ↦ by unfold w w₁ p₁; ring
  have hSample' := hSample.congr fun n ↦ (hEq n).symm
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hL.eventually_ge_atTop 1)
  let r (n : ℕ) : ℕ := n+N
  have hr : Tendsto r atTop atTop := (tendsto_add_atTop_iff_nat N).2 tendsto_id
  have hSize (n : ℕ) : 3≤l (r n)+1 := by
    have h := hN (r n) (Nat.le_add_left _ _)
    unfold l
    omega
  have hLimit := tendsto_integral_crossoverCenterPhysicalDeterminant_wishartWeight
    (fun n ↦ νU (r n)) hB₁ (hr.eventually hν) k (l ∘ r) (W ∘ r) (hl.comp hr)
    hSize (fun n ↦ hW (r n)) (hWidth.comp hr) hτ (hRat.comp hr) u₀ D A
    (fun n ↦ Z (r n)) (fun n ↦ hZ (r n)) (S ∘ r) (hS.comp hr) (fun n ↦ hS₀ (r n))
    (fun n ↦ w (r n)) (fun n ↦ hw (r n)) (mul_nonneg (norm_nonneg g) (norm_nonneg fEdge))
    (.of_forall fun n ↦ hWb (r n)) f hf (hChart.comp hr) (fun n ↦ h₂ (r n)) (hSample'.comp hr)
  have hResult : Tendsto (fun n ↦ ∫ z,(crossoverCenterWishartFieldDetPower (k+1) z.1.2).toReal •
    (w n (p n z)*f (F₁ n z)) ∂μ' n) atTop _ :=
    (tendsto_add_atTop_iff_nat N).1 hLimit
  refine hResult.congr fun n ↦ ?_
  apply integral_congr_ae
  exact .of_forall fun z ↦ by
    congr 1
    unfold w w₁ p₁ p F₁ E₁
    ring

end NHBandPoisson
