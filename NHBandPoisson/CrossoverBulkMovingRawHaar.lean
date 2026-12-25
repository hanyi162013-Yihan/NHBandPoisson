module

public import NHBandPoisson.CrossoverBulkMovingRawReference
public import NHBandPoisson.CrossoverBulkRawSchurMark
public import NHBandPoisson.CrossoverIntegratedSectionLimit
public import NHBandPoisson.CrossoverSpatialCompactPinComparison

/-! The comparison of moving Schur marks persists under Haar integration
and integration over a finite restriction of the strict Schur measure. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology ENNReal Matrix.Norms.L2Operator ComplexOrder BoundedContinuousFunction

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin (k+1)
local notation "J[" l "]" => Fin (l+1)
local notation "G" => ComplexUnitary F
local notation "M" => Matrix F F ℂ
local notation "I" => FlagLowerEntry (k+1)→ℂ
local notation "V[" l "]" => J[l]×(F×F)→ℝ
local notation "X" => HermitianMatrixCoordinates (k+1)
local notation "Y[" l "]" => J[l]→G
local notation "E[" l "]" => (J[l]→M)×(Y[l]×(Fin l→X))

set_option maxHeartbeats 14000000 in
set_option backward.isDefEq.respectTransparency false in
theorem CrossoverBulkCompactChartData.exists_crossoverBulkMovingRawHaar_comparison
    {δ τ εU : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hτ : 0<τ) (hεU : 0<εU)
    (a : ℕ→ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀)) (hA : δ≤1-‖a₀‖^2)
    (hBulk : ∀ n,δ≤1-‖a n‖^2)
    (l W : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hSize : ∀ n,3≤l n+1)
    (hW : ∀ n,0<W n) (hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    (d : ℕ→F→ℂ) (d₀ : F→ℂ) (hd : Tendsto d atTop (𝓝 d₀))
    (hDt : ∀ n,(diagonal (d n)).trace=0) (hD₀ : (diagonal d₀).trace=0)
    {V₀ : ℝ} (hV₀ : 0≤V₀) (hDn : ∀ n,‖d n‖≤V₀)
    (ζ : G→M) (hζ : Measurable ζ) (Z : ∀ n,Y[l n]→V[l n]) (hZ : ∀ n,Measurable (Z n))
    (hChart : CrossoverBulkCompactChartData (k+1) l (fun n ↦ ‖a n‖^2) εU ζ Z)
    (b : ℕ→ℝ) (hb₀ : ∀ n,0≤b n) (hb : Tendsto b atTop (𝓝 0)) :
    let q n := ‖a n‖^2
    let t n := crossoverBulkCompactHeatStep (W n) (q n)
    let ν n := (ginibreSpectralHeatBridge (k+1) (t n) (l n)).withDensity
      (crossoverBulkHardAngularLikelihood εU (t n) (W n) (q n) ζ (Z n))
    ∀ (hK : ∀ n,(ginibreCyclicComplexRowCovariance (l n) (q n) (W n:ℝ)).PosDef),
    ∃ ε₀>0,∀ ε>0,ε≤ε₀ →
      let κ n := (ginibreFrameHierarchicalLaw (l n) (q n) (W n:ℝ) (hK n) (k+1)).withDensity
        (crossoverBulkPositiveClippedReferenceDensity ε (q n) (W n))
      ∀ (μ : ∀ n,Measure (J[l n]→M)), (∀ n,SFinite (μ n)) →
      ∀ {R U P : ℝ≥0∞}, R≠⊤ → U≠⊤ → P≠⊤ →
      (∀ᶠ n in atTop,(μ n) univ≤R ∧ (ν n) univ≤U ∧ (κ n) univ≤P) →
      let ρ n := (μ n).prod ((ν n).prod (κ n))
      let Cut n (u : G) := crossoverBulkRetainedNormalizedChart (fun _ : Y[l n] ↦ u) (Z n) (b n)
      let S n (u : G) (v : E[l n]) := (Cut n u).indicator
        (fun z ↦ crossoverBulkNormalizedScalarFactor (a n) (ginibreFrameCloseCoordinates z.2.2) u (Z n z.2.1) z.1) v
      (∀ n,MeasurableSet (Cut n 1)) →
      ∀ {K : ℝ≥0∞},K≠⊤ →
      (∀ᶠ n in atTop,∀ u : G,(∫⁻ v,‖S n u v‖ₑ^2 ∂ρ n)≤K) →
      ∀ (η : Measure I) [IsFiniteMeasure η] (f : ℂ→ᵇℂ),UniformContinuous f →
      let H := complexUnitaryHaar F
      let A n (d : F→ℂ) (p : I×(G×E[l n])) :=
        crossoverBulkRawSchurMark (Z n) (b n) (W n) (a n) d (schurFlagUpperOfSpectral d p.1) f p.2
      let D n (p : I×(G×E[l n])) := A n (d n) p-A n d₀ p
      (∀ᶠ n in atTop,Integrable (D n) (η.prod (H.prod (ρ n)))) ∧
      Tendsto (fun n ↦ ∫ p,D n p ∂η.prod (H.prod (ρ n))) atTop (𝓝 0) := by
  intro q t ν hK
  obtain ⟨ε₀,hε₀,hRef⟩ := hChart.exists_crossoverBulkMovingRawReference_section hδ hδ₁ hτ hεU
    a a₀ ha hA hBulk l W hl hSize hW hWide hRatio d d₀ hd hDt hD₀ hV₀ hDn ζ hζ Z hZ b hb₀ hb hK
  refine ⟨ε₀,hε₀,?_⟩
  intro ε hε hε' κ μ hμ R U P hR hU hP hMass ρ Cut S hCut K hK₀ hSq η _ f hf H A D
  obtain ⟨J,hJ,hMom,hLimit⟩ := hRef ε hε hε' μ hR hU hP hMass
  let : ∀ n,SFinite (μ n) := hμ
  have ht n : 0<t n := crossoverBulkCompactHeatStep_pos (Nat.cast_pos.mpr (hW n))
    (by dsimp [q]; linarith only [hBulk n,hδ])
  let : ∀ n,IsProbabilityMeasure (ginibreSpectralHeatBridge (k+1) (t n) (l n)) :=
    fun n ↦ isProbabilityMeasure_ginibreSpectralHeatBridge _ (ht n) _
  let : ∀ n,IsProbabilityMeasure (ginibreFrameHierarchicalLaw (l n) (q n) (W n:ℝ) (hK n) (k+1)) :=
    fun n ↦ isProbabilityMeasure_ginibreFrameHierarchicalLaw _ _ (hK n) _
  let : ∀ n,SFinite (ν n) := fun _ ↦ Measure.withDensity.instSFinite
  let : ∀ n,SFinite (κ n) := fun _ ↦ Measure.withDensity.instSFinite
  let : ∀ n,SFinite (ρ n) := fun n ↦
    inferInstanceAs (SFinite ((μ n).prod ((ν n).prod (κ n))))
  let : IsProbabilityMeasure H := inferInstanceAs (IsProbabilityMeasure (complexUnitaryHaar F))
  have hCutU n u : MeasurableSet (Cut n u) := by
    rw [show Cut n u=Cut n 1 from crossoverBulkRetainedNormalizedChart_anchor_eq _ _ _ _]
    exact hCut n
  have hS n : Measurable (fun p : G×E[l n] ↦ S n p.1 p.2) :=
    measurable_crossoverBulkRetainedScalar_joint_anchor (a n) (Z n) (hZ n) (b n) (hCut n)
  let C n (v : E[l n]) := compactPhaseCharacter 1
    (ginibreCyclicOrdinaryAngularAction (finRotate (l n+1)).symm (W n) (q n)
      (ginibreCyclicCoordinateMatrix (Z n v.2.1))).im
  let φ n (u : G) (v : E[l n]) := Complex.exp (crossoverBulkScalarAngularPhase u (Z n v.2.1))
  let B n (u : G) (v : E[l n]) := C n v*φ n u v*S n u v
  have hB n u : Measurable (B n u) := by
    have hZ' : Measurable (fun v : E[l n] ↦ Z n v.2.1) := (hZ n).comp (measurable_fst.comp measurable_snd)
    have hC : Measurable (C n) := (measurable_compactPhaseCharacter 1).comp (Complex.measurable_im.comp
      ((measurable_ginibreCyclicOrdinaryAngularAction _ _ _).comp
        (measurable_crossoverCenterAngularChartMatrix hZ')))
    have hφ : Measurable (φ n u) := Complex.continuous_exp.measurable.comp
      (measurable_crossoverBulkScalarAngularPhase_comp measurable_const hZ')
    have hSec : Measurable (fun v : E[l n] ↦ (u,v)) := measurable_const.prodMk measurable_id
    have hs : Measurable (S n u) := by
      have hc := (hS n).comp hSec
      exact hc
    exact (hC.mul hφ).mul hs
  have hNB n u v : ‖B n u v‖=‖S n u v‖ := by
    simp only [B,norm_mul,C,φ,norm_compactPhaseCharacter,norm_exp_crossoverBulkScalarAngularPhase,one_mul]
  have hBSq : ∀ᶠ n in atTop,∀ u,(∫⁻ v,‖B n u v‖ₑ^2 ∂ρ n)≤K := by
    filter_upwards [hSq] with n hn u
    simp_rw [← ofReal_norm,hNB]
    exact by simpa only [← ofReal_norm] using hn u
  let γ n (y : Y[l n]) := crossoverCompactDecodedChartIncrements (Z n y)
  let x n := (ginibreFrameQuadraticReadoutEquiv (k+1) (l n)).symm
  let U₀ n (u : G) (d' : F→ℂ) (y : Y[l n]) :=
    Complex.exp (crossoverSchurShiftedRadialExponent (a n) d' (W n)
      (fun i : J[l n] ↦ u*ginibreGroupIntervalProduct (γ n y) 0 i.val))
  let P₀ n (T : M) (w : Fin (l n)→X) := (Real.exp (crossoverSourcePositiveShiftedExponent (W n) (a n) T (x n w)):ℂ)
  let V₁ n u d' T (v : E[l n]) := max 1 ‖U₀ n u d' v.2.1‖*max 1 ‖P₀ n T v.2.2‖
  let z n (d' : F→ℂ) (i : F) := a n+(((Real.sqrt ((l n+1:ℝ)*W n))⁻¹:ℝ):ℂ)*d' i
  let Q n (u : G) (d' : F→ℂ) (v : E[l n]) :=
    let Rad := crossoverBulkPhysicalShiftedRadialDeterminant (fun _ : Y[l n] ↦ u) (Z n) (a n)
    Rad (z n d') v/Rad (fun _ ↦ a n) v
  let mark n (u : G) (d' : F→ℂ) (T : M) (v : E[l n]) :=
    Q n u d' v*f (crossoverBulkPhysicalBorderDeterminant (a n) (z n d') (x n v.2.2)
      (ginibreClosedHeightReadout u (γ n v.2.1)) v.1 (W n) (diagonal d') T)*
      (U₀ n u d' v.2.1*P₀ n T v.2.2)
  let Raw n d' T := crossoverBulkRawSchurMark (Z n) (b n) (W n) (a n) d' T f
  have hRaw n u d' T v : Raw n d' T (u,v)=B n u v*mark n u d' T v := by
    unfold Raw crossoverBulkRawSchurMark B mark C φ S Q U₀ P₀ z γ x
    dsimp
    ring
  have hZero n u d' T v (hv : v∉Cut n u) : Raw n d' T (u,v)=0 := by
    rw [hRaw]
    simp [B,S,indicator_of_notMem hv]
  have hV n u d' T (hT : T.trace=0) : Measurable (V₁ n u d' T) := by
    have hγ : Measurable (fun v : E[l n] ↦ γ n v.2.1) :=
      (measurable_crossoverCompactDecodedChartIncrements.comp (hZ n)).comp (measurable_fst.comp measurable_snd)
    have hU : Measurable (fun v : E[l n] ↦ U₀ n u d' v.2.1) :=
      Complex.continuous_exp.measurable.comp ((measurable_crossoverSchurShiftedRadialExponent
        (a n) d' (W n)).comp (measurable_pi_iff.mpr fun i ↦ measurable_const.mul
          ((measurable_ginibreGroupIntervalProduct _ 0 i.val).comp hγ)))
    have hP : Measurable (fun v : E[l n] ↦ P₀ n T v.2.2) :=
      Complex.continuous_ofReal.measurable.comp (((measurable_crossoverSourcePositiveShiftedExponent
        (W n) (a n) T hT).comp ((x n).measurable.comp (measurable_snd.comp measurable_snd))).exp)
    exact (measurable_const.max hU.norm).mul (measurable_const.max hP.norm)
  have hInsideBulk n : ‖a n‖^2<1 := by linarith only [hBulk n,hδ]
  have hMRaw n d' T : Measurable (Raw n d' T) := by
    let read (p : G×E[l n]) : M×(G×E[l n]) := (T,p)
    have hRead : Measurable read := measurable_const.prodMk measurable_id
    let F₀ (p : M×(G×E[l n])) := Raw n d' p.1 p.2
    have hF₀ : Measurable F₀ := measurable_crossoverBulkRawSchurMark_joint (Z n) (hZ n) (b n) (W n)
      (a n) (hInsideBulk n) d' (id : M→M) measurable_id f f.continuous.measurable (hCut n)
    change Measurable (F₀ ∘ read)
    exact hF₀.comp hRead
  let L := (ENNReal.ofReal (2*‖f‖)*(K^(1/2:ℝ)*J^(1/2:ℝ))).toReal
  have hSingle n u d' T (hT : T.trace=0)
      (hQ : ∀ v∈Cut n u,‖Q n u d' v-1‖<1)
      (hB₂ : (∫⁻ v,‖B n u v‖ₑ^2 ∂ρ n)≤K)
      (hV₄ : (∫⁻ v in Cut n u,ENNReal.ofReal (V₁ n u d' T v)^4 ∂ρ n)≤J) :
      Integrable (fun v ↦ Raw n d' T (u,v)) (ρ n) ∧ (∫ v,‖Raw n d' T (u,v)‖ ∂ρ n)≤L := by
    have hPt : ∀ᵐ v ∂(ρ n).restrict (Cut n u),1≤V₁ n u d' T v ∧
        ‖Raw n d' T (u,v)‖≤(2*‖f‖)*(‖B n u v‖*V₁ n u d' T v) := by
      filter_upwards [ae_restrict_mem (hCutU n u)] with v hv
      have hV' : (1:ℝ)*1≤V₁ n u d' T v := mul_le_mul (le_max_left _ _) (le_max_left _ _) zero_le_one (by positivity)
      refine ⟨by simpa only [one_mul] using hV',?_⟩
      have hQ₂ : ‖Q n u d' v‖≤2 := by
        have h := norm_add_le (Q n u d' v-1) (1:ℂ)
        rw [sub_add_cancel,norm_one] at h
        linarith only [h,hQ v hv]
      rw [hRaw]
      unfold mark
      simp only [norm_mul]
      calc
        _ ≤ ‖B n u v‖*((2*‖f‖)*V₁ n u d' T v) :=
          mul_le_mul_of_nonneg_left (mul_le_mul
            (mul_le_mul hQ₂ (f.norm_coe_le_norm _) (norm_nonneg _) (by norm_num))
            (mul_le_mul (le_max_right _ _) (le_max_right _ _) (norm_nonneg _) (by positivity))
            (by positivity) (by positivity)) (norm_nonneg _)
        _ = _ := by ring
    have hRawSec : Measurable (fun v ↦ Raw n d' T (u,v)) := by
      have hSec : Measurable (fun v : E[l n] ↦ (u,v)) := measurable_const.prodMk measurable_id
      exact (hMRaw n d' T).comp hSec
    obtain ⟨hi,hb⟩ := integrable_and_integral_norm_le_of_crossoverSourceMoments ((ρ n).restrict (Cut n u))
      (fun v ↦ Raw n d' T (u,v)) (B n u) (V₁ n u d' T)
      hRawSec (hB n u) (hV n u d' T hT)
      (by positivity) hPt hK₀ hJ ((lintegral_mono' Measure.restrict_le_self le_rfl).trans hB₂) hV₄
    have hEq : (Cut n u).indicator (fun v ↦ Raw n d' T (u,v)) = fun v ↦ Raw n d' T (u,v) := by
      funext v
      by_cases hv : v∈Cut n u
      · exact indicator_of_mem hv _
      · rw [indicator_of_notMem hv,hZero n u d' T v hv]
    refine ⟨(integrable_indicator_iff (hCutU n u)).mpr hi |>.congr (.of_forall (congrFun hEq)),?_⟩
    have hNorm : (Cut n u).indicator (fun v ↦ ‖Raw n d' T (u,v)‖) = fun v ↦ ‖Raw n d' T (u,v)‖ := by
      funext v
      by_cases hv : v∈Cut n u
      · exact indicator_of_mem hv _
      · rw [indicator_of_notMem hv,hZero n u d' T v hv,norm_zero]
    rw [← hNorm,integral_indicator (hCutU n u)]
    exact hb
  have hNear₁ := eventually_crossoverBulkRetainedRadialCorrection_near_one_all_anchors_movingOffsets
    l hl hSize a hδ hBulk d hDt hV₀ (fun n ↦ by simpa only [l2_opNorm_diagonal] using hDn n)
    (fun n ↦ (W n:ℝ)) (fun n ↦ Nat.cast_pos.mpr (hW n)) hRatio Z b hb₀ hb zero_lt_one
  have hNear₀ := eventually_crossoverBulkRetainedRadialCorrection_near_one_all_anchors
    l hl hSize a hδ hBulk d₀ hD₀ (fun n ↦ (W n:ℝ)) (fun n ↦ Nat.cast_pos.mpr (hW n))
    hRatio Z b hb₀ hb zero_lt_one
  let E n (s : I) (p : G×E[l n]) := D n (s,p)
  have hDMeas n : Measurable (D n) := by
    have hA' d' : Measurable (A n d') := measurable_crossoverBulkRawSchurMark_joint
      (Z n) (hZ n) (b n) (W n) (a n) (by linarith only [hBulk n,hδ]) d' _
      (continuous_schurFlagUpperOfSpectral.measurable.comp (measurable_const.prodMk measurable_id))
      f f.continuous.measurable (hCut n)
    exact (hA' (d n)).sub (hA' d₀)
  have hDom : ∀ᶠ n in atTop,∀ s u,Integrable (fun v ↦ E n s (u,v)) (ρ n) ∧
      (∫ v,‖E n s (u,v)‖ ∂ρ n)≤L+L := by
    filter_upwards [hNear₁,hNear₀,hMom,hBSq] with n h₁ h₀ hm hb s u
    let T := schurFlagUpperOfSpectral (d n) s
    let T₀ := schurFlagUpperOfSpectral d₀ s
    have hT : T.trace=0 := (trace_schurFlagUpperOfSpectral k _ _).trans (hDt n)
    have hT₀ : T₀.trace=0 := (trace_schurFlagUpperOfSpectral k _ _).trans hD₀
    have hj := hm u T T₀ hT hT₀
    have ha := hSingle n u (d n) T hT (fun v hv ↦ (h₁ u v hv).2.2) (hb u) hj.1
    have hb' := hSingle n u d₀ T₀ hT₀ (fun v hv ↦ (h₀ u v hv).2.2) (hb u) hj.2
    refine ⟨ha.1.sub hb'.1,?_⟩
    refine (integral_mono (ha.1.sub hb'.1).norm (ha.1.norm.add hb'.1.norm) (fun v ↦ norm_sub_le _ _)).trans ?_
    exact (integral_add ha.1.norm hb'.1.norm).trans_le (add_le_add ha.2 hb'.2)
  have hEMeas n (s : I) : Measurable (E n s) := by
    have hs : Measurable (fun p : G×E[l n] ↦ (s,p)) := measurable_const.prodMk measurable_id
    exact (hDMeas n).comp hs
  rw [← (show (∫ _ : I,(0:ℂ) ∂η)=0 by simp)]
  apply eventually_integrable_and_tendsto_crossoverIntegratedSectionLimit η (fun n ↦ H.prod (ρ n)) D hDMeas (fun _ ↦ 0)
  · exact hDom.mono fun n hn s ↦ integrable_prod_and_integral_norm_le_of_uniform_sections H
      (ρ n) (E n s) (hEMeas n s) (hn s)
  · refine .of_forall fun s ↦ ?_
    have hHL := eventually_integrable_and_tendsto_crossoverIntegratedSectionLimit H ρ
      (fun n ↦ E n s) (fun n ↦ hEMeas n s) (fun _ ↦ 0) (hDom.mono fun n hn ↦ hn s)
    have hPt : ∀ᵐ u ∂H,Tendsto (fun n ↦ ∫ v,E n s (u,v) ∂ρ n) atTop (𝓝 0) := by
      refine .of_forall fun u ↦ ?_
      let T n := schurFlagUpperOfSpectral (d n) s
      let T₀ := schurFlagUpperOfSpectral d₀ s
      have hT : Tendsto T atTop (𝓝 T₀) := (continuous_schurFlagUpperOfSpectral.tendsto (d₀,s)).comp
        (hd.prodMk_nhds tendsto_const_nhds)
      have hTt n : (T n).trace=0 := (trace_schurFlagUpperOfSpectral k _ _).trans (hDt n)
      have hT₀ : T₀.trace=0 := (trace_schurFlagUpperOfSpectral k _ _).trans hD₀
      have h := hLimit u (fun n ↦ B n u) (fun n ↦ hB n u) hK₀
        (hBSq.mono fun n hn ↦ hn u) (fun n ↦ hCutU n u) T T₀ hT hTt hT₀ f hf
      have hEq n : (fun v ↦ E n s (u,v)) = (Cut n u).indicator
          (fun v ↦ B n u v*(mark n u (d n) (T n) v-mark n u d₀ T₀ v)) := by
        funext v
        change Raw n (d n) (T n) (u,v)-Raw n d₀ T₀ (u,v) = _
        by_cases hv : v∈Cut n u
        · rw [indicator_of_mem hv,hRaw,hRaw,mul_sub]
        · rw [indicator_of_notMem hv,hZero n u _ _ v hv,hZero n u _ _ v hv,sub_zero]
      refine h.2.congr fun n ↦ ?_
      rw [hEq n,integral_indicator (hCutU n u)]
      rfl
    simpa only [integral_zero] using (hHL hPt).2

end NHBandPoisson
