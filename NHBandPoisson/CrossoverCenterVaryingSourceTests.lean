module

public import NHBandPoisson.CrossoverCenterMovingWishartTests
public import NHBandPoisson.CrossoverCenterJointSourceProbability
public import NHBandPoisson.CrossoverCenterWishartTiltIntegral
public import NHBandPoisson.CrossoverCenterExactAngularAction
public import NHBandPoisson.CrossoverCenterWishartSourceVariation

/-! The actual ordinary factors, physical border, and left-edge
determinant now converge in the same bounded winding tests. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology ENNReal BoundedContinuousFunction Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "G[" k "]" => ComplexUnitary (Fin (k+1))
local notation "M[" k "]" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ
local notation "U[" k "," l "]" => GinibreHermitianComponent (k+1)→RingIncrements (l+1)
local notation "V[" k "," l "]" => (J[l]×(Fin (k+1)×Fin (k+1))→ℝ)
local notation "Path[" k "]" => C(unitInterval,EuclideanSpace ℂ (Fin (k+1)×Fin (k+1)))
local notation "FramePath[" k "]" => (C(unitInterval,Fin (k+1)→ℝ)×C(unitInterval,Fin (k+1)→Fin (k+1)→ℂ))

set_option maxHeartbeats 14000000 in
theorem exists_crossoverCenterJoint_winding_movingSourceDeterminantTests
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
      let ρ n := Measure.pi (fun _ : J[l n] ↦ ginibreScaledWishartLaw (W n:ℝ) (W n) (k+1))
      let μ n := ((νU n).prod (ρ n)).prod (Q n)
      let γ n (ω : Ω n) := crossoverCompactDecodedChartIncrements (Z n ω)
      let Y n (a : G[k]) (ω : Ω n) := ginibreClosedHeightReadout a (γ n ω)
      let X n (u : U[k,l n]) := ginibreFrameCloseCoordinates (ginibreFrameQuadraticReadout u)
      let φ n (u : Ω n) := (ginibreCyclicOrdinaryAngularAction (finRotate (l n+1)).symm (W n) 0
        (ginibreCyclicCoordinateMatrix (Z n u))).im
      (∃ C : ℝ≥0∞, C≠⊤ ∧ ∀ᶠ n in atTop, νU n univ≤C) ∧
      (∃ s : ℕ→ℝ, (∀ n,0≤s n) ∧ Tendsto s atTop (𝓝 0) ∧
        Tendsto (fun n ↦ ((νU n).prod (Q n)) (crossoverCenterPhysicalChartComplement
          (fun z : Ω n×U[k,l n] ↦ Z n z.1) (fun z ↦ ginibreFrameQuadraticReadout z.2) (s n))) atTop (𝓝 0)) ∧
      ∀ (a : G[k]) (dN : ℕ → Fin (k+1) → ℂ) (d : Fin (k+1) → ℂ)
        (AN : ℕ → M[k]) (A : M[k]), Tendsto dN atTop (𝓝 d) → Tendsto AN atTop (𝓝 A) →
        ∀ (g₀ : Path[k]→ᵇℂ), ‖g₀‖≤1 →
        ∀ (f fEdge : ℂ→ᵇℂ), UniformContinuous f →
        let D := Matrix.diagonal d
        let S n (z : (Ω n×(J[l n]→M[k]))×U[k,l n]) :=
          crossoverCenterOrdinaryAngularFactor (dN n) ((l n+1:ℝ)*W n) (W n-(k+1)) z.1.2 (Y n a z.1.1) *
            (Real.exp (-crossoverSourcePositiveFiniteCost (W n) (AN n) z.2):ℂ)
        let clip := crossoverComplexClip (crossoverCenterSourceWeightRadius d) (crossoverCenterSourceWeightRadius_pos d)
        let Elim (p : FramePath[k]) (u : Path[k]) :=
          crossoverPhysicalTensorPaths a (crossoverTensorSource D A)
            (Real.sqrt (crossoverBrownianTime τ)) (crossoverPhysicalLimitGram p) u
        Tendsto (fun n ↦ ∫ z,(crossoverCenterWishartFieldDetPower (k+1) z.1.2).toReal •
          ((compactPhaseCharacter 1 (φ n z.1.1)*crossoverSourceCompactFlatPhase 0 (Z n z.1.1)*
            g₀ (crossoverCompactBridgeInterpolatedPath (l n) (γ n z.1.1)))*
          (clip (S n z)*f (crossoverCenterPhysicalBorderDeterminant z.2 (Y n a z.1.1) z.1.2 (W n)
            (Matrix.diagonal (dN n)) (AN n)))*
          fEdge (crossoverCenterPhysicalEdgeRatioPhaseRemoved
            (X n z.2) (crossoverCenterPhysicalAngularLog a (Z n z.1.1)))) ∂μ n) atTop
          (𝓝 (fEdge c*(∫ z,(cU:ℂ)*crossoverSourceCompactWindingSignTest (k+1) (k+1) z.1*
            ((g₀ z.1*crossoverCenterSourceContinuumWeight a d A (z.2,z.1)) *
              f (crossoverBlockEulerResponseDeterminant (Elim z.2 z.1).1 (Elim z.2 z.1).2))
            ∂(B:Measure Path[k]).prod (F:Measure FramePath[k])))) := by
  intro l t Ω ν Q T hT c cU
  obtain ⟨δ,ζ,Z,B,F,hδ,hζ,hZ,hChartData,hBridge,hLoop,hFrame,hTests⟩ :=
    exists_crossoverCenterJoint_winding_wishartDeterminantTests k L W hL hW hWidth hτ hRatio
  refine ⟨δ,ζ,Z,B,F,hδ,hζ,hZ,hChartData,hBridge,hLoop,hFrame,?_⟩
  intro b hb hbδ νU ρ μ γ Y X φ
  obtain ⟨⟨C,hC,hMass⟩,⟨s,hs₀,hs,hChart⟩,hTight,hTest⟩ := hTests b hb hbδ
  refine ⟨⟨C,hC,hMass⟩,⟨s,hs₀,hs,hChart⟩,?_⟩
  intro a dN d AN A hdN hAN g₀ hg₀ f fEdge hf D S clip Elim
  have hl : Tendsto l atTop atTop := tendsto_atTop_mono (fun n ↦ Nat.le_add_left _ _) hL
  have hRat : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ) := by
    simpa only [l,Nat.cast_add,Nat.cast_one] using hRatio
  let : ∀ n,IsProbabilityMeasure (ν n) := fun n ↦ isProbabilityMeasure_ginibreSpectralHeatBridge (k+1)
    (show 0<t n from div_pos (by norm_num) (mul_pos (by norm_num) (by exact_mod_cast hW n))) (l n)
  let : ∀ n,SFinite (ν n) := fun n ↦ inferInstance
  let : ∀ n,SFinite (νU n) := fun n ↦ inferInstanceAs (SFinite ((ν n).withDensity _))
  let : ∀ n,IsFiniteMeasure (Q n) := fun n ↦
    ⟨(ginibreFrameNormalizedTrueTangentMeasure_univ_le_one _ _ _ _).trans_lt ENNReal.one_lt_top⟩
  let Ξ n := (Ω n×(J[l n]→M[k]))×U[k,l n]
  let σ n := ((νU n).prod (crossoverCenterWishartRadialTilt k (l n) (W n))).prod (Q n)
  let P n (z : Ξ n) := (crossoverClosedTangentStatePath (k+1) (l n) z.2,
    crossoverCompactBridgeInterpolatedPath (l n) (γ n z.1.1))
  let V n (z : Ξ n) := crossoverCenterSourceContinuumWeight a d A (P n z)
  let B₁ n (z : Ξ n) := crossoverCenterPhysicalBorderDeterminant z.2 (Y n a z.1.1) z.1.2 (W n) D A
  let E n (z : Ξ n) := crossoverCenterPhysicalEdgeRatioPhaseRemoved
    (X n z.2) (crossoverCenterPhysicalAngularLog a (Z n z.1.1))
  let B₂ n (z : Ξ n) := crossoverCenterPhysicalBorderDeterminant z.2 (Y n a z.1.1) z.1.2 (W n)
    (Matrix.diagonal (dN n)) (AN n)
  let w₀ n (z : Ξ n) :=
    compactPhaseCharacter 1 (φ n z.1.1)*crossoverSourceCompactFlatPhase 0 (Z n z.1.1)*
      g₀ (P n z).2*fEdge (E n z)
  let w n (z : Ξ n) := w₀ n z*f (B₁ n z)
  let w' n (z : Ξ n) := w₀ n z*clip (S n z)
  have hγ (n : ℕ) : Measurable (γ n) := measurable_crossoverCompactDecodedChartIncrements.comp (hZ n)
  have hY (n : ℕ) : Measurable (fun z : Ξ n ↦ Y n a z.1.1) := by
    let D (z : Ξ n) : G[k]×(J[l n]→G[k]) := (a,γ n z.1.1)
    have hD : Measurable D := measurable_const.prodMk ((hγ n).comp (measurable_fst.comp measurable_fst))
    exact (measurable_ginibreClosedHeightReadout (l n)).comp hD
  have hS (n : ℕ) : Measurable (S n) := by
    have hArg : Measurable (fun z : Ξ n ↦ (z.1.2,Y n a z.1.1)) :=
      (measurable_snd.comp measurable_fst).prodMk (hY n)
    have hAng := (measurable_crossoverCenterOrdinaryAngularFactor (l:=l n) (dN n) ((l n+1:ℝ)*W n)
      (W n-(k+1))).comp hArg
    have hPos := (measurable_crossoverSourcePositiveFiniteCost (l:=l n) (W n) (AN n)).comp
      (measurable_snd : Measurable (Prod.snd : Ξ n → U[k,l n]))
    exact hAng.mul (Complex.continuous_ofReal.measurable.comp hPos.neg.exp)
  have hP₁ (n : ℕ) : Measurable (fun z : Ξ n ↦ crossoverClosedTangentStatePath (k+1) (l n) z.2) :=
    (measurable_crossoverClosedTangentStatePath _ _).comp measurable_snd
  have hP₂ (n : ℕ) : Measurable (fun z : Ξ n ↦ crossoverCompactBridgeInterpolatedPath (l n) (γ n z.1.1)) :=
    (measurable_crossoverCompactBridgeInterpolatedPath _).comp ((hγ n).comp (measurable_fst.comp measurable_fst))
  have hV (n : ℕ) : Measurable (V n) :=
    (continuous_crossoverCenterSourceContinuumWeight a d A).measurable.comp ((hP₁ n).prodMk (hP₂ n))
  have hB₁ (n : ℕ) : Measurable (B₁ n) := measurable_crossoverCenterPhysicalBorderDeterminant
    measurable_snd (hY n) (measurable_snd.comp measurable_fst) (W n) D A
  have hB₂ (n : ℕ) : Measurable (B₂ n) := measurable_crossoverCenterPhysicalBorderDeterminant
    measurable_snd (hY n) (measurable_snd.comp measurable_fst) (W n) (Matrix.diagonal (dN n)) (AN n)
  have hw₀ (n : ℕ) : Measurable (w₀ n) := by
    let p : Ξ n → Ω n := fun z ↦ z.1.1
    have hp : Measurable p := measurable_fst.comp measurable_fst
    have hφ : Measurable (φ n) := Complex.continuous_im.measurable.comp
      (measurable_crossoverCompactChartAction_comp (W n) 0 (Z n) (hZ n))
    have hFlat := (measurable_crossoverSourceCompactFlatPhase 0).comp (hZ n)
    let q (z : Ξ n) : G[k]×V[k,l n] := (a,Z n (p z))
    have hq : Measurable q := measurable_const.prodMk ((hZ n).comp hp)
    let log : G[k]×V[k,l n] → J[l n]→M[k] := fun u ↦ crossoverCenterPhysicalAngularLog u.1 u.2
    have hLog : Measurable log := @measurable_crossoverCenterPhysicalAngularLog k (l n)
    have hLogq : Measurable (log ∘ q) := hLog.comp hq
    have hX : Measurable (X n) :=
      measurable_ginibreFrameCloseCoordinates.comp measurable_ginibreFrameQuadraticReadout
    let r (z : Ξ n) : (J[l n]→HermitianMatrixCoordinates (k+1))×(J[l n]→M[k]) := (X n z.2,(log ∘ q) z)
    have hr : Measurable r := (hX.comp measurable_snd).prodMk hLogq
    let mark : (J[l n]→HermitianMatrixCoordinates (k+1))×(J[l n]→M[k]) → ℂ :=
      fun z ↦ crossoverCenterPhysicalEdgeRatioPhaseRemoved z.1 z.2
    have hm : Measurable mark := @measurable_crossoverCenterPhysicalEdgeRatioPhaseRemoved k (l n)
    have hE : Measurable (E n) := by
      change Measurable (mark ∘ r)
      exact hm.comp hr
    exact ((((measurable_compactPhaseCharacter 1).comp (hφ.comp hp)).mul
      (hFlat.comp hp)).mul (g₀.continuous.measurable.comp (hP₂ n))).mul (fEdge.continuous.measurable.comp hE)
  have hw (n : ℕ) : Measurable (w n) := (hw₀ n).mul (f.continuous.measurable.comp (hB₁ n))
  have hw' (n : ℕ) : Measurable (w' n) := (hw₀ n).mul (clip.continuous.measurable.comp (hS n))
  have hW₀ (n : ℕ) (z : Ξ n) : ‖w₀ n z‖ ≤ ‖fEdge‖ := by
    have hG := (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le (l n) 0
      (by norm_num : (0:ℝ)<1) (by simp)).1
    simp only [w₀,norm_mul,norm_compactPhaseCharacter,norm_crossoverSourceCompactFlatPhase _ _ hG,one_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((g₀.norm_coe_le_norm _).trans hg₀)).trans
      (fEdge.norm_coe_le_norm _)
  have hWb (n : ℕ) (z : Ξ n) : ‖w n z‖ ≤ ‖f‖*‖fEdge‖ := by
    rw [show w n z=w₀ n z*f (B₁ n z) from rfl,norm_mul,mul_comm]
    exact mul_le_mul (f.norm_coe_le_norm _) (hW₀ n z) (norm_nonneg _) (norm_nonneg _)
  have hWb' (n : ℕ) (z : Ξ n) : ‖w' n z‖ ≤ ‖fEdge‖*‖clip‖ := by
    rw [show w' n z=w₀ n z*clip (S n z) from rfl,norm_mul]
    exact mul_le_mul (hW₀ n z) (clip.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)
  obtain ⟨hMass',hNear⟩ := tendsto_measure_crossoverCenterWishartOrdinarySource_sub νU hC hMass k l W
    hl hW hWidth hτ hRat a Z hZ s hs₀ hs dN d hdN AN A hAN hTight hChart
  have hErr := tendsto_integral_crossoverUniformlyContinuousMarkedTest_sub_zero σ hC hMass'
    S V w hS hV hw hNear (show 0≤‖f‖*‖fEdge‖ by positivity) (.of_forall hWb)
    clip (uniformContinuous_crossoverComplexClip _)
  let m n := ∫⁻ r,crossoverCenterWishartFieldDetPower (k+1) r ∂ρ n
  obtain ⟨hm,_,_,_,_⟩ := exists_tendsto_crossoverCenterWishartRadialTilt_tube k l W hW hWidth hRat
  have hmReal : Tendsto (fun n ↦ ((m n).toReal:ℂ)) atTop (𝓝 1) := by
    simpa only [Function.comp_def,ENNReal.toReal_one,Complex.ofReal_one] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp ((ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hm)
  let g := g₀.compContinuous ⟨Prod.snd,continuous_snd⟩ * crossoverCenterSourceContinuumTest a d A
  have hBase := hTest a D A g f fEdge hf
  let lim := fEdge c*(∫ z,(cU:ℂ)*crossoverSourceCompactWindingSignTest (k+1) (k+1) z.1*
    (g (z.2,z.1)*f (crossoverBlockEulerResponseDeterminant (Elim z.2 z.1).1 (Elim z.2 z.1).2))
    ∂(B:Measure Path[k]).prod (F:Measure FramePath[k]))
  have hBase' : Tendsto (fun n ↦ ((m n).toReal:ℂ)*(∫ z,w n z*clip (V n z) ∂σ n)) atTop (𝓝 lim) := by
    apply hBase.congr'
    filter_upwards [hm.eventually_const_lt (by norm_num : (0:ℝ≥0∞)<1),
      hm.eventually_lt_const (by simp : (1:ℝ≥0∞)<⊤)] with n h₀ h₁
    rw [← Complex.real_smul,← integral_crossoverCenterWishartFieldDetPower_eq_scaled_tilt (νU n) (Q n)
      k (l n) (W n) h₀ h₁]
    apply integral_congr_ae
    exact .of_forall fun z ↦ by
      change _ • (_ * (g (P n z)*_) * _) = _ • (w n z*crossoverCenterSourceContinuumTest a d A (P n z))
      congr 1
      simp only [g,BoundedContinuousFunction.mul_apply,BoundedContinuousFunction.compContinuous_apply,ContinuousMap.coe_mk]
      unfold w w₀ B₁ E P
      ring
  have h := (hmReal.mul hErr).add hBase'
  simp only [mul_zero,zero_add] at h
  have hMark : Tendsto (fun n ↦ ((m n).toReal:ℂ)*(∫ z,w n z*clip (S n z) ∂σ n)) atTop (𝓝 lim) := by
    apply h.congr'
    exact .of_forall fun n ↦ by dsimp only; rw [← mul_add,sub_add_cancel]
  let D' n := Matrix.diagonal (dN n)
  have hD' : Tendsto D' atTop (𝓝 D) := by
    have hDiag : Continuous (Matrix.diagonal : (Fin (k+1) → ℂ) → M[k]) := continuous_id.matrix_diagonal
    exact hDiag.continuousAt.tendsto.comp hdN
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hL.eventually_ge_atTop 1)
  let r (n : ℕ) := n+N
  have hr : Tendsto r atTop atTop := (tendsto_add_atTop_iff_nat N).mpr tendsto_id
  have hSize (n : ℕ) : 3≤l (r n)+1 := by
    have h := hN (r n) (Nat.le_add_left _ _)
    unfold l
    omega
  have hVar (e : ℝ) (he : 0<e) : Tendsto (fun n ↦ σ n {z | e<‖B₂ n z-B₁ n z‖}) atTop (𝓝 0) := by
    have h := tendsto_measure_crossoverCenterWishartPhysicalBorder_moving_source
      (fun n ↦ νU (r n)) hC (hr.eventually hMass) k (l ∘ r) (W ∘ r) (hl.comp hr) hSize
      (fun n ↦ hW (r n)) (hWidth.comp hr) hτ (hRat.comp hr) a (fun n ↦ Z (r n)) (fun n ↦ hZ (r n))
      (s ∘ r) (fun n ↦ hs₀ (r n)) (hs.comp hr) (D' ∘ r) (AN ∘ r) D A (hD'.comp hr) (hAN.comp hr)
      (hChart.comp hr) e he
    exact (tendsto_add_atTop_iff_nat N).mp h
  have hBErr := tendsto_integral_crossoverUniformlyContinuousMarkedTest_sub_zero σ hC hMass'
    B₂ B₁ w' hB₂ hB₁ hw' hVar (mul_nonneg (norm_nonneg fEdge) (norm_nonneg clip)) (.of_forall hWb') f hf
  have hMark₁ : Tendsto (fun n ↦ ((m n).toReal:ℂ)*(∫ z,w' n z*f (B₁ n z) ∂σ n)) atTop (𝓝 lim) := by
    apply hMark.congr
    intro n
    congr 1
    apply integral_congr_ae
    exact .of_forall fun z ↦ by unfold w w'; ring
  have h' := (hmReal.mul hBErr).add hMark₁
  simp only [mul_zero,zero_add] at h'
  have hMark₂ : Tendsto (fun n ↦ ((m n).toReal:ℂ)*(∫ z,w' n z*f (B₂ n z) ∂σ n))
      atTop (𝓝 lim) := by
    apply h'.congr'
    exact .of_forall fun n ↦ by dsimp only; rw [← mul_add,sub_add_cancel]
  have hLim : lim = fEdge c*(∫ z,(cU:ℂ)*crossoverSourceCompactWindingSignTest (k+1) (k+1) z.1*
      ((g₀ z.1*crossoverCenterSourceContinuumWeight a d A (z.2,z.1)) *
        f (crossoverBlockEulerResponseDeterminant (Elim z.2 z.1).1 (Elim z.2 z.1).2))
        ∂(B:Measure Path[k]).prod (F:Measure FramePath[k])) := by
    unfold lim
    congr 1
    apply integral_congr_ae
    have hLoop' := (Measure.quasiMeasurePreserving_fst (μ:=(B:Measure Path[k]))
      (ν:=(F:Measure FramePath[k]))).ae hLoop
    filter_upwards [hLoop'] with z hz
    simp only [g,BoundedContinuousFunction.mul_apply,BoundedContinuousFunction.compContinuous_apply,ContinuousMap.coe_mk]
    have hEq := crossoverCenterSourceContinuumTest_eq_of_norm_le a d A (z.2,z.1)
      (norm_crossoverCenterAnchoredAngularPath_le_of_unitaries a z.1 hz.1)
    rw [hEq]
  rw [← hLim]
  refine hMark₂.congr' ?_
  filter_upwards [hm.eventually_const_lt (by norm_num : (0:ℝ≥0∞)<1),
    hm.eventually_lt_const (by simp : (1:ℝ≥0∞)<⊤)] with n h₀ h₁
  rw [← Complex.real_smul,← integral_crossoverCenterWishartFieldDetPower_eq_scaled_tilt (νU n) (Q n)
    k (l n) (W n) h₀ h₁]
  apply integral_congr_ae
  exact .of_forall fun z ↦ by
    unfold w' w₀ B₂ E P
    ring

end NHBandPoisson
