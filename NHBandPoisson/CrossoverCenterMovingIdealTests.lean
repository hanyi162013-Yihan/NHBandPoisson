module

public import NHBandPoisson.CrossoverCenterJointPathTests
public import NHBandPoisson.CrossoverBoundedProbabilityMarkedTests
public import NHBandPoisson.CrossoverPhysicalSampledDeterminant

/-! The sampled physical-frame determinant converges in bounded tests
jointly with bounded tests of the physical left-edge determinant. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal NNReal BoundedContinuousFunction Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "G[" k "]" => ComplexUnitary (Fin (k+1))
local notation "M[" k "]" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ
local notation "U[" k "," l "]" => GinibreHermitianComponent (k+1)→RingIncrements (l+1)
local notation "V[" k "," l "]" => (J[l]×(Fin (k+1)×Fin (k+1))→ℝ)
local notation "Path[" k "]" => C(unitInterval,EuclideanSpace ℂ (Fin (k+1)×Fin (k+1)))
local notation "FramePath[" k "]" => (C(unitInterval,Fin (k+1)→ℝ)×C(unitInterval,Fin (k+1)→Fin (k+1)→ℂ))
local notation "Tensor[" k "]" => Matrix (J[k]×J[k]) (J[k]×J[k]) ℂ

set_option maxHeartbeats 12500000 in
theorem exists_crossoverCenterJoint_winding_idealDeterminantTests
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
      let Y n (ω : Ω n) := ginibreCyclicCoordinateMatrix (Z n ω)
      let X n (u : U[k,l n]) := ginibreFrameCloseCoordinates (ginibreFrameQuadraticReadout u)
      let φ n (u : Ω n) := (ginibreCyclicOrdinaryAngularAction (finRotate (l n+1)).symm (W n) 0 (Y n u)).im
      let P n (u : Ω n) := crossoverCompactBridgeInterpolatedPath (l n) (crossoverCompactDecodedChartIncrements (Z n u))
      let R n := crossoverClosedTangentStatePath (k+1) (l n)
      (∀ e>0, Tendsto (fun n ↦ μ n {z | e<‖crossoverCenterPhysicalEdgeRatioPhaseRemoved
        (X n z.2) (Y n z.1)-c‖}) atTop (𝓝 0)) ∧
      (∃ B₀ : ℝ≥0∞,B₀≠⊤ ∧ ∀ᶠ n in atTop,μ n univ≤B₀) ∧
      (∃ S : ℕ→ℝ, (∀ n,0≤S n) ∧ Tendsto S atTop (𝓝 0) ∧
        Tendsto (fun n ↦ μ n (crossoverCenterPhysicalChartComplement
          (fun z : Ω n×U[k,l n] ↦ Z n z.1) (fun z ↦ ginibreFrameQuadraticReadout z.2) (S n))) atTop (𝓝 0)) ∧
      (∀ a : ∀ n,Ω n→G[k],(∀ n,Measurable (a n)) →
        ∀ e>0,Tendsto (fun n ↦ μ n {z | e<‖crossoverCenterPhysicalEdgeRatioPhaseRemoved
          (X n z.2) (crossoverCenterPhysicalAngularLog (a n z.1) (Z n z.1))-c‖}) atTop (𝓝 0)) ∧
      (∀ e > (0:ℝ≥0∞), ∃ K : Set Path[k], IsCompact K ∧
        ∀ᶠ n in atTop, νU n {ω | P n ω ∉ K} ≤ e) ∧
      (∀ (u₀ : G[k]) (S : Tensor[k]) (d : ℕ→ℂ) (d₀ : ℂ), Tendsto d atTop (𝓝 d₀) →
        ∀ (g : (FramePath[k]×Path[k])→ᵇℂ) (f fEdge : ℂ→ᵇℂ)
          (a : ∀ n,Ω n→G[k]),(∀ n,Measurable (a n)) →
        let E n (p : FramePath[k]) (u : Path[k]) :=
          crossoverPhysicalTensorPaths u₀ S (d n) (crossoverPhysicalStateGram (l n) p) u
        let Elim (p : FramePath[k]) (u : Path[k]) :=
          crossoverPhysicalTensorPaths u₀ S d₀ (crossoverPhysicalLimitGram p) u
        Tendsto (fun n ↦ ∫ z,compactPhaseCharacter 1 (φ n z.1)*
          crossoverSourceCompactFlatPhase 0 (Z n z.1)*
          (g (R n z.2,P n z.1)*f (crossoverBlockEulerSampledDeterminant (l n)
            (E n (R n z.2) (P n z.1)).1 (E n (R n z.2) (P n z.1)).2))*
          fEdge (crossoverCenterPhysicalEdgeRatioPhaseRemoved
            (X n z.2) (crossoverCenterPhysicalAngularLog (a n z.1) (Z n z.1)))
          ∂μ n) atTop
          (𝓝 (fEdge c*(∫ z,(cU:ℂ)*crossoverSourceCompactWindingSignTest (k+1) (k+1) z.1*
            (g (z.2,z.1)*f (crossoverBlockEulerResponseDeterminant (Elim z.2 z.1).1 (Elim z.2 z.1).2))
            ∂(B:Measure Path[k]).prod (F:Measure FramePath[k]))))) := by
  intro l t Ω ν Q T hT c cU
  obtain ⟨δ,ζ,Z,B,F,hδ,hζ,hZ,hChartData,hB,hLoop,hFrame,hTest⟩ :=
    exists_crossoverCenterJoint_winding_and_positivePathTests k L W hL hW hWidth hτ hRatio
  refine ⟨δ,ζ,Z,B,F,hδ,hζ,hZ,hChartData,hB,hLoop,hFrame,?_⟩
  intro b hb hbδ νU μ Y X φ P R
  obtain ⟨hDet,hMass,hChart,hLeft,hTight,_,hJoint⟩ := hTest b hb hbδ
  refine ⟨hDet,hMass,hChart,hLeft,hTight,?_⟩
  intro u₀ S d d₀ hd g f fEdge a ha E Elim
  let I := (J[k]×J[k])⊕(J[k]×J[k])
  let _ : NeZero (Fintype.card I) := ⟨Fintype.card_ne_zero⟩
  let K := C(unitInterval,Matrix (Fin (Fintype.card I)) (Fin (Fintype.card I)) ℂ)
  let lift (z : FramePath[k]×Path[k]) : K×K := Elim z.1 z.2
  let liftN n (z : FramePath[k]×Path[k]) : K×K := E n z.1 z.2
  have hPath := continuous_crossoverPhysicalTensorPaths u₀ S
  have hLift : Continuous lift := hPath.comp (continuous_const.prodMk
    ((continuous_crossoverPhysicalLimitGram.comp continuous_fst).prodMk continuous_snd))
  have hLiftN (n : ℕ) : Continuous (liftN n) := hPath.comp (continuous_const.prodMk
    (((continuous_crossoverPhysicalStateGram (l n)).comp continuous_fst).prodMk continuous_snd))
  have hl : Tendsto l atTop atTop := tendsto_atTop_mono (fun n ↦ Nat.le_add_left _ _) hL
  let v₀ := g * f.compContinuous ⟨_,continuous_crossoverBlockEulerResponseDeterminant.comp hLift⟩
  let v n (z : FramePath[k]×Path[k]) :=
    g z*f (crossoverBlockEulerSampledDeterminant (l n) (liftN n z).1 (liftN n z).2)
  have hv (n : ℕ) : Measurable (v n) := g.continuous.measurable.mul
    (f.continuous.measurable.comp ((continuous_crossoverBlockEulerSampledDeterminant (l n)).comp
      (hLiftN n)).measurable)
  have hvB (n : ℕ) (z : FramePath[k]×Path[k]) : ‖v n z‖≤‖g‖*‖f‖ := by
    rw [show v n z=g z*f _ from rfl,norm_mul]
    gcongr <;> exact BoundedContinuousFunction.norm_coe_le_norm _ _
  have hOn : ∀ C : Set (FramePath[k]×Path[k]),IsCompact C → ∀ e>0,
      ∀ᶠ n in atTop,∀ z∈C,‖v n z-v₀ z‖≤e := by
    intro C hC ε hε
    refine (eventually_crossoverArc_uniformOn_compact_of_moving_paths v₀.continuous ?_ hC hε).mono
      (fun _ h z hz ↦ (h z hz).le)
    intro m x x₀ hm hx
    have hGram := tendsto_crossoverPhysicalStateGram_varying (l∘m) (hl.comp hm)
      (fun n ↦ (x n).1) x₀.1 (continuous_fst.continuousAt.tendsto.comp hx)
    have hV := hPath.continuousAt.tendsto.comp
      ((hd.comp hm).prodMk_nhds (hGram.prodMk_nhds (continuous_snd.continuousAt.tendsto.comp hx)))
    have hBorder := tendsto_crossoverBlockEulerSampledDeterminant_response
      (l∘m) (hl.comp hm) (fun n ↦ liftN (m n) (x n)) (lift x₀) hV
    exact (g.continuous.continuousAt.tendsto.comp hx).mul
      (f.continuous.continuousAt.tendsto.comp hBorder)
  let w n (z : Ω n×U[k,l n]) := compactPhaseCharacter 1 (φ n z.1)*
    crossoverSourceCompactFlatPhase 0 (Z n z.1)*v n (R n z.2,P n z.1)
  let D n (z : Ω n×U[k,l n]) := crossoverCenterPhysicalEdgeRatioPhaseRemoved (X n z.2)
    (crossoverCenterPhysicalAngularLog (a n z.1) (Z n z.1))
  let M := ∫ z,(cU:ℂ)*crossoverSourceCompactWindingSignTest (k+1) (k+1) z.1*v₀ (z.2,z.1)
    ∂(B:Measure Path[k]).prod (F:Measure FramePath[k])
  have hBase : Tendsto (fun n ↦ ∫ z,w n z ∂μ n) atTop (𝓝 M) :=
    hJoint (fun _ ↦ 0) (.of_forall fun _ ↦ by norm_num) v₀ v hv (‖g‖*‖f‖) (by positivity) hvB hOn
  have hw (n : ℕ) : Measurable (w n) := by
    have hφ : Measurable (φ n) := Complex.continuous_im.measurable.comp
      (measurable_crossoverCompactChartAction_comp (W n) 0 (Z n) (hZ n))
    have hFlat : Measurable (fun x : Ω n ↦ crossoverSourceCompactFlatPhase 0 (Z n x)) :=
      (measurable_crossoverSourceCompactFlatPhase 0).comp (hZ n)
    have hR : Measurable (R n) := measurable_crossoverClosedTangentStatePath _ _
    have hP : Measurable (P n) :=
      (measurable_crossoverCompactBridgeInterpolatedPath _).comp
        (measurable_crossoverCompactDecodedChartIncrements.comp (hZ n))
    exact (((measurable_compactPhaseCharacter 1).comp (hφ.comp measurable_fst)).mul
      (hFlat.comp measurable_fst)).mul ((hv n).comp ((hR.comp measurable_snd).prodMk (hP.comp measurable_fst)))
  have hWb (n : ℕ) (z : Ω n×U[k,l n]) : ‖w n z‖≤‖g‖*‖f‖ := by
    have hG := (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le (l n) 0
      (by norm_num : (0:ℝ)<1) (by simp)).1
    simpa only [w,norm_mul,norm_compactPhaseCharacter,norm_crossoverSourceCompactFlatPhase _ _ hG,one_mul] using
      hvB n (R n z.2,P n z.1)
  have hD (n : ℕ) : Measurable (D n) := by
    let p (ω : Ω n) : G[k]×V[k,l n] := (a n ω,Z n ω)
    let g (z : G[k]×V[k,l n]) := @crossoverCenterPhysicalAngularLog k (l n) z.1 z.2
    have hp : Measurable p := (ha n).prodMk (hZ n)
    have hg : Measurable g := @measurable_crossoverCenterPhysicalAngularLog k (l n)
    have hY₁ : Measurable (g ∘ p) := hg.comp hp
    have hX : Measurable (X n) := measurable_ginibreFrameCloseCoordinates.comp measurable_ginibreFrameQuadraticReadout
    let Q (z : Ω n×U[k,l n]) := (X n z.2,(g ∘ p) z.1)
    let D₀ (z : (J[l n]→HermitianMatrixCoordinates (k+1))×(J[l n]→M[k])) :=
      @crossoverCenterPhysicalEdgeRatioPhaseRemoved k (l n) z.1 z.2
    have hQ : Measurable Q := (hX.comp measurable_snd).prodMk (hY₁.comp measurable_fst)
    have hd₀ : Measurable D₀ := measurable_crossoverCenterPhysicalEdgeRatioPhaseRemoved k (l n)
    have h : Measurable (D₀ ∘ Q) := hd₀.comp hQ
    change Measurable (D₀ ∘ Q)
    exact h
  obtain ⟨M₀,hM₀,hμ⟩ := hMass
  exact tendsto_integral_crossoverBoundedMarkedTest_of_probability μ hM₀ hμ D w hD hw c
    (hLeft a ha) (by positivity) (.of_forall hWb) fEdge hBase

end NHBandPoisson
