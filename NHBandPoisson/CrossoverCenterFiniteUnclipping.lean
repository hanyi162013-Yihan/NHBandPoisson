module

public import NHBandPoisson.CrossoverCenterFiniteNormBound
public import NHBandPoisson.CrossoverCenterFiniteClipTube
public import NHBandPoisson.CrossoverCenterFiniteClipError
public import NHBandPoisson.CrossoverCenterDecodedAngularTube
public import NHBandPoisson.CrossoverCenterPinNormChartException
public import NHBandPoisson.CrossoverSpatialPinNormTightness
public import NHBandPoisson.CrossoverRetainedIntegralComparison
public import NHBandPoisson.CrossoverCenterPinNormChangeOrder

/-! The finite pin is approximated in integral by the signed bounded
tests, with the error controlled by the physical tails. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ENNReal Topology BoundedContinuousFunction Matrix.Norms.L2Operator ComplexOrder

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k+1)
local notation "J[" l "]" => Fin (l+1)
local notation "I[" k "]" => FlagLowerEntry (k+1)→ℂ
local notation "G[" k "]" => ComplexUnitary F[k]
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "S[" k "," l "]" => (J[l]→M[k])
local notation "C[" k "," l "]" => (J[l]→HermitianMatrixCoordinates (k+1)) × (J[l]→G[k])
local notation "X[" k "," l "]" => GinibreHermitianComponent (k+1) → RingIncrements (l+1)
local notation "Ω[" k "," l "]" => (J[l]→G[k])
local notation "V[" k "," l "]" => (J[l]×(F[k]×F[k])→ℝ)
local notation "P[" k "]" => C(unitInterval,EuclideanSpace ℂ (F[k]×F[k]))

def crossoverCenterPhysicalPinTailDomain (k l : ℕ) (H K E : ℝ) :
    Set ((X[k,l]×I[k])×Ω[k,l]) :=
  {z | (∃ i,H<max ‖ginibreFrameAnchoredPrefix z.1.1 i‖ ‖(ginibreFrameAnchoredPrefix z.1.1 i)⁻¹‖) ∨
    z.1.2∉Metric.closedBall 0 K ∨ E≤crossoverSpatialMicroscopicEnergy k l 1 1 z.1.1 z.2}

theorem measurableSet_crossoverCenterPhysicalPinTailDomain (k l : ℕ) (H K E : ℝ) :
    MeasurableSet (crossoverCenterPhysicalPinTailDomain k l H K E) := by
  let X₀ := {x : X[k,l] | ∃ i,H<max ‖ginibreFrameAnchoredPrefix x i‖ ‖(ginibreFrameAnchoredPrefix x i)⁻¹‖}
  let S₀ := (Metric.closedBall (0 : I[k]) K)ᶜ
  let G₀ := {p : X[k,l]×Ω[k,l] | E≤crossoverSpatialMicroscopicEnergy k l 1 1 p.1 p.2}
  have hX₀ : MeasurableSet X₀ := measurableSet_crossoverSpatialAnchoredHeightBad k l H
  have hS₀ : MeasurableSet S₀ := Metric.isClosed_closedBall.measurableSet.compl
  have hG₀ : MeasurableSet G₀ := measurableSet_le measurable_const (measurable_crossoverSpatialMicroscopicEnergy k l 1 1)
  rw [show crossoverCenterPhysicalPinTailDomain k l H K E =
    ((fun z : (X[k,l]×I[k])×Ω[k,l] ↦ z.1.1) ⁻¹' X₀) ∪
    (((fun z : (X[k,l]×I[k])×Ω[k,l] ↦ z.1.2) ⁻¹' S₀) ∪
      ((fun z : (X[k,l]×I[k])×Ω[k,l] ↦ (z.1.1,z.2)) ⁻¹' G₀)) from rfl]
  exact (hX₀.preimage measurable_fst.fst).union ((hS₀.preimage measurable_fst.snd).union
    (hG₀.preimage (measurable_fst.fst.prodMk measurable_snd)))

theorem norm_crossoverCenterUncutMarkedIntegrand_sub_clipped_le
    {k l : ℕ} {Ω₀ : Type*} (W : ℕ) (d : F[k]→ℂ) (Z : Ω₀→V[k,l])
    (z : (G[k]×I[k])×((Ω₀×S[k,l])×X[k,l])) {r J : ℝ} (hr : 0<r) (hJ : 0<J) :
    let U := crossoverCenterUncutMarkedIntegrand W d z.1.1 z.1.2 (Z z.2.1.1) z.2.1.2 z.2.2
    let m := (crossoverCenterWishartFieldDetPower (k+1) z.2.1.2).toReal
    let F := crossoverCenterFiniteMarkedTest W d Z (fun _ ↦ (1:P[k]→ᵇℂ))
      (crossoverComplexClip r hr) (crossoverComplexClip J hJ) (crossoverComplexClip J hJ) z
    ‖U-m • F‖≤2*‖U‖ := by
  intro U m F
  refine (norm_sub_le _ _).trans ?_
  rw [two_mul]
  apply add_le_add le_rfl
  exact norm_crossoverCenterBoundedMarkedIntegrand_mul_angular_le_uncut
    W d z.1.1 z.1.2 Z z.2 hr hJ 1 (by simp) _ (norm_crossoverComplexClip_le hJ)

set_option maxHeartbeats 18000000 in
theorem CrossoverCenterAngularChart.exists_eventually_integral_finiteMarkedTest_approximates_pin
    {k : ℕ} {l W : ℕ→ℕ} {δ τ : ℝ}
    {ζ : G[k]→M[k]} {Z : ∀ n,Ω[k,l n]→V[k,l n]}
    (h : CrossoverCenterAngularChart (k+1) l δ ζ Z) (hδ : 0<δ)
    (hζ : Measurable ζ) (hZ : ∀ n,Measurable (Z n))
    (hW : ∀ n,0<W n) (hWidth : Tendsto W atTop atTop)
    (hl : Tendsto l atTop atTop) (hL : ∀ᶠ n in atTop,3≤l n+1)
    (hτ : 0<τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ))
    {C : ℝ≥0∞} (hC : C≠⊤) {a₀ a₁ : ℝ} (ha₀ : 0<a₀)
    (hθ : ∀ᶠ n in atTop, a₀≤(crossoverCenterRetainedOrdinaryCoefficient k (l n) (W n)).toReal ∧
      (crossoverCenterRetainedOrdinaryCoefficient k (l n) (W n)).toReal≤a₁)
    (dN : ℕ→F[k]→ℂ) (d : F[k]→ℂ) (hdN : Tendsto dN atTop (𝓝 d)) :
    let t n := 3/(2*(W n:ℝ))
    let ν (b : ℝ) n := (ginibreSpectralHeatBridge (k+1) (t n) (l n)).withDensity
      (fun u ↦ ENNReal.ofReal (crossoverCenterAngularCompactLikelihood b (t n) ζ (Z n) u))
    (∀ᶠ n in atTop,ν δ n univ≤C) →
    ∀ p>0, ∃ J₀>0, ∀ J≥J₀, ∀ hJ : 0<J,
      let η := (ENNReal.ofReal (Real.pi⁻¹))^Fintype.card (FlagLowerEntry (k+1)) • (volume : Measure I[k])
      let η₀ := (complexUnitaryHaar F[k]).prod (η.restrict (Metric.closedBall 0 J))
      let Q n := ginibreFrameNormalizedTrueTangentMeasure k (l n) (W n) 0
      let ρ n := Measure.pi (fun _ : J[l n] ↦ ginibreScaledWishartLaw (W n:ℝ) (W n) (k+1))
      let F₀ n := crossoverCenterFiniteMarkedTest (W n) (dN n) (Z n) (fun _ ↦ (1:P[k]→ᵇℂ))
        (crossoverComplexClip (crossoverCenterSourceWeightRadius d) (crossoverCenterSourceWeightRadius_pos d))
        (crossoverComplexClip J hJ) (crossoverComplexClip J hJ)
      ∃ b>0,b≤δ ∧ ∀ᶠ n in atTop,
        ‖(∫ z,crossoverSpatialPinCoordinateWeight k (l n) (W n) (dN n) 0 z
          ∂crossoverSpatialPinProductMeasure k (l n) (W n)) -
          (crossoverCenterRetainedOrdinaryCoefficient k (l n) (W n)).toReal •
            (∫ z,(crossoverCenterWishartFieldDetPower (k+1) z.2.1.2).toReal • F₀ n z
              ∂η₀.prod (((ν b n).prod (ρ n)).prod (Q n)))‖≤p := by
  classical
  intro t ν hMass p hp
  let e := p/8
  have he : 0<e := by positivity
  have heE := ENNReal.ofReal_pos.mpr he
  have ha₁ : 0<a₁ := by
    obtain ⟨n,h₁,h₂⟩ := hθ.exists
    exact ha₀.trans_le (h₁.trans h₂)
  have hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hWidth
  let B₀ := ‖diagonal d‖+1
  have hB₀ : 0<B₀ := by unfold B₀; positivity
  have hDiag : Continuous (diagonal : (F[k]→ℂ)→M[k]) := by
    apply continuous_matrix
    intro i j
    by_cases h : i=j
    · subst j
      simpa only [diagonal_apply_eq] using (continuous_apply i : Continuous (fun a : F[k]→ℂ ↦ a i))
    · simp only [diagonal_apply_ne _ h]
      exact continuous_const
  have hD : ∀ᶠ n in atTop,‖diagonal (dN n)‖≤B₀ :=
    ((hDiag.norm.continuousAt.tendsto.comp hdN).eventually_le_const (by unfold B₀; linarith))
  let D₀ := ((k+1:ℝ)*B₀)^2
  have hD₀ : 0≤D₀ := sq_nonneg _
  have hHS : ∀ᶠ n in atTop,ginibreHilbertSchmidtSq (diagonal (dN n))≤D₀ := by
    filter_upwards [hD] with n hn
    simpa only [D₀,norm_zero,add_zero,zero_smul,sub_zero] using
      ginibreHilbertSchmidtSq_diagonal_sub_scalar_le (dN n) 0 hn (show ‖(0:ℂ)‖≤0 by simp)
  obtain ⟨M,hM,hPin⟩ := exists_eventually_lintegral_norm_crossoverSpatialPinCoordinateWeight_le k
    (K:=0) hτ le_rfl hB₀.le l W hl hWidth hW hRatio
  have hPinBound := hPin dN (fun _ ↦ 0) (hD.mono fun _ hn ↦ ⟨hn,fun _ ↦ by simp⟩)
  obtain ⟨H₀,K₀,E₀,hH₀,hK₀,hE₀,hTight⟩ :=
    exists_eventually_crossoverSpatialPinNormMeasure_tight_height_strict_energy k
      hD₀ hτ l W hl hWidth hW hRatio dN hHS he
  obtain ⟨rT,B,BEdge,hrT,hB,hBE,hTube⟩ :=
    exists_crossoverCenterFiniteClipTube_border_edge_bounds k (A₀:=τ+1)
      hH₀ hK₀.le hE₀.le hB₀.le (by positivity)
  let J₀ := max 1 (max K₀ (max B BEdge))
  refine ⟨J₀,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro J hJJ hJ η η₀ Q ρ F₀
  have hJ₀ : K₀≤J := (le_max_left _ _).trans ((le_max_right _ _).trans hJJ)
  have hJB : B≤J := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hJJ))
  have hJEdge : BEdge≤J := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hJJ))
  let Sᵥ := Metric.closedBall (0 : I[k]) J
  let : IsFiniteMeasure (η.restrict Sᵥ) := by
    unfold η
    rw [Measure.restrict_smul]
    constructor
    rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ]
    have hs : IsCompact Sᵥ := isCompact_closedBall _ _
    exact ENNReal.mul_lt_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top).lt_top hs.measure_lt_top
  let : IsFiniteMeasure η₀ := by unfold η₀; infer_instance
  let A₀ := η₀.real univ
  let DClip := ‖crossoverComplexClip (crossoverCenterSourceWeightRadius d)
    (crossoverCenterSourceWeightRadius_pos d)‖*‖crossoverComplexClip J hJ‖^2
  have hDClip : 0≤DClip := by unfold DClip; positivity
  let εSrc := e/(2*(a₁+1)*(C.toReal+1)*(A₀+1)*(J+1)^2)
  let εOut := e/(2*(a₁+1)*(A₀+1)*(DClip+1))
  have hεSrc : 0<εSrc := by unfold εSrc A₀; positivity
  have hεOut : 0<εOut := by unfold εOut A₀; positivity
  obtain ⟨rS,hrS,N₀,hN₀,hSourceBound⟩ :=
    exists_norm_crossoverCenterFiniteSource_le_radius_add k (D₀:=B₀) (half_pos hεSrc)
  obtain ⟨H₁,hH₁,hOut⟩ := exists_eventually_crossoverCenterReferenceProduct_retained_exception
    k l W hl hW hWide hτ hRatio hC hεOut
  let H := max H₀ H₁
  have hH : 0<H := hH₀.trans_le (le_max_left _ _)
  obtain ⟨r₀,R,b₁,hr₀,hR,_,hb₁,hbδ,HT⟩ :=
    h.exists_integral_retainedPhysicalPin hδ hζ hZ hW hWidth hL hH (RMax:=1) zero_lt_one
  let r := min r₀ (min rT rS)
  have hr : 0<r := lt_min hr₀ (lt_min hrT hrS)
  let β := r/(Real.sqrt (Fintype.card (GinibreHermitianComponent (k+1)):ℝ)+1)
  have hβ : 0<β := by unfold β; positivity
  have hβ' : Real.sqrt (Fintype.card (GinibreHermitianComponent (k+1)):ℝ)*β≤r := by
    unfold β
    rw [← mul_div_assoc]
    exact (div_le_iff₀ (by positivity)).mpr (by nlinarith only [hr.le])
  obtain ⟨b₂,hb₂,_,hAng⟩ := h.exists_ae_decoded_angularTube hδ hζ hZ hr
  let b := min b₁ b₂
  have hb : 0<b := lt_min hb₁ hb₂
  have hb' : b≤b₁ := min_le_left _ _
  have hb₂' : b≤b₂ := min_le_right _ _
  have hbδ' := hb'.trans hbδ
  refine ⟨b,hb,hbδ',?_⟩
  let : ∀ n,IsProbabilityMeasure (ginibreSpectralHeatBridge (k+1) (t n) (l n)) :=
    fun n ↦ isProbabilityMeasure_ginibreSpectralHeatBridge _ (by unfold t; positivity [hW n]) _
  let : ∀ n,SFinite (ν b n) := fun n ↦
    Measure.withDensity.instSFinite (μ:=ginibreSpectralHeatBridge (k+1) (t n) (l n))
  let : ∀ n,IsFiniteMeasure (Q n) := fun n ↦
    ⟨(ginibreFrameNormalizedTrueTangentMeasure_univ_le_one _ _ _ _).trans_lt ENNReal.one_lt_top⟩
  have hMass' : ∀ᶠ n in atTop,ν b n univ≤C := hMass.mono fun n hn ↦
    (withDensity_mono (.of_forall fun u ↦ ENNReal.ofReal_le_ofReal
      (crossoverCenterAngularCompactLikelihood_mono hbδ' (t n) ζ (Z n) u)) univ).trans hn
  have hOff := tendsto_crossoverCenterPinNormMeasure_offChart k hD₀ hτ hβ hr hR hb l W hl hWidth
    hW hRatio dN hHS ((HT b hb hb').mono fun _ hn ↦ hn.1)
  have hRad := (continuous_crossoverCenterSourceWeightRadius k).continuousAt.tendsto.comp hdN
  have hRad' := hRad.eventually_le_const (show crossoverCenterSourceWeightRadius d <
    crossoverCenterSourceWeightRadius d+εSrc/2 by linarith)
  have hAsp := hRatio.eventually_le_const (show τ<τ+1 by linarith)
  have hN : ∀ᶠ n in atTop,N₀≤(l n+1:ℝ)*W n := (hWide.eventually_ge_atTop N₀).mono fun _ hn ↦
    hn.trans (le_mul_of_one_le_left (hN₀.le.trans hn)
      (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  let mass n := (∫⁻ R,crossoverCenterWishartFieldDetPower (k+1) R ∂ρ n)
  obtain ⟨hm,_,_,_,_⟩ := exists_tendsto_crossoverCenterWishartRadialTilt_tube k l W hW hWide hRatio
  filter_upwards [HT b hb hb',hOut H (le_max_right _ _) β hβ r hr (ν b) hMass',
    hMass',hPinBound,hθ,hTight,hOff.eventually_le_const heE,hD,hRad',hAsp,hN,hL,
    hm.eventually_const_lt (by simp : (0:ℝ≥0∞)<1),hm.eventually_lt_const (by norm_num : (1:ℝ≥0∞)<2)]
    with n hT hO hMn hPN hθn hTN hOffN hDN hRadN hAspN hNN hLN hM₀ hM₂
  -- At this point all cuts, physical tails, and reference bounds are at the same mesh.
  let Raw := (X[k,l n]×I[k])×C[k,l n]
  let Ref := (G[k]×I[k])×((Ω[k,l n]×S[k,l n])×X[k,l n])
  let X₀ := crossoverCenterRetainedFrameDomain k (l n) β H
  let R₀ := crossoverCenterRetainedWishartDomain k (l n) r
  let A := crossoverCenterPhysicalAngularChart k (l n) R b
  let T := ginibreCyclicHeightIncrements ⁻¹' A
  let read (z : C[k,l n]) := (crossoverSpatialRadialRead k (l n) z.1,z.2)
  let SRaw := (X₀×ˢSᵥ)×ˢ(read ⁻¹' (R₀×ˢT))
  let SRef := (univ : Set (G[k]×I[k]))×ˢ(((univ : Set Ω[k,l n])×ˢR₀)×ˢX₀)
  let Tube := ((univ : Set Ω[k,l n])×ˢR₀)×ˢX₀
  let φ := crossoverCenterWishartRadialTilt k (l n) (W n)
  let μP := ((Q n).prod η).prod (crossoverSpatialFullRadialAngularMeasure k (l n) (W n))
  let μ₀ := ((ν b n).prod (ρ n)).prod (Q n)
  let μ₁ := ((ν b n).prod φ).prod (Q n)
  let μ := η₀.prod μ₀
  let μ' := η₀.prod μ₁
  let θ := (crossoverCenterRetainedOrdinaryCoefficient k (l n) (W n)).toReal
  let rawEq : Raw≃ᵐ X[k,l n]×(I[k]×C[k,l n]) := MeasurableEquiv.prodAssoc
  let P₀ (z : Raw) := crossoverSpatialPinCoordinateWeight k (l n) (W n) (dN n) 0 (rawEq z)
  let d₀ (z : Ref) := (crossoverCenterWishartFieldDetPower (k+1) z.2.1.2).toReal
  let J₁ (z : Ref) := d₀ z • F₀ n z
  let Y (z : Ref) := ginibreClosedHeightReadout z.1.1 (crossoverCompactDecodedChartIncrements (Z n z.2.1.1))
  let U (z : Ref) := crossoverCenterUncutMarkedIntegrand (W n) (dN n) z.1.1 z.1.2
    (Z n z.2.1.1) z.2.1.2 z.2.2
  let Bad := crossoverCenterPhysicalPinTailDomain k (l n) H₀ K₀ E₀
  let badRaw (z : Raw) := (z.1,z.2.2)
  let badRef (z : Ref) := ((z.2.2,z.1.2),Y z)
  let PBad := badRaw ⁻¹' Bad
  let QBad := badRef ⁻¹' Bad
  let N := crossoverSpatialPinNormMeasure k (l n) (W n) (dN n) 0
  have hSᵥ : MeasurableSet Sᵥ := Metric.isClosed_closedBall.measurableSet
  have hX₀ := measurableSet_crossoverCenterRetainedFrameDomain k (l n) β H
  have hR₀ := measurableSet_crossoverCenterRetainedWishartDomain k (l n) r
  have hBad := measurableSet_crossoverCenterPhysicalPinTailDomain k (l n) H₀ K₀ E₀
  have hRead : Measurable read := ((continuous_crossoverSpatialRadialRead k (l n)).measurable.comp
    measurable_fst).prodMk measurable_snd
  have hSRaw : MeasurableSet SRaw :=
    (hX₀.prod hSᵥ).prod ((hR₀.prod (hT.1.preimage measurable_ginibreCyclicHeightIncrements)).preimage hRead)
  have hSRef : MeasurableSet SRef :=
    MeasurableSet.univ.prod ((MeasurableSet.univ.prod hR₀).prod hX₀)
  have hPBad : MeasurableSet PBad := hBad.preimage (measurable_fst.prodMk measurable_snd.snd)
  have hY : Measurable Y := (measurable_ginibreClosedHeightReadout (l n)).comp
    (measurable_fst.fst.prodMk ((measurable_crossoverCompactDecodedChartIncrements.comp (hZ n)).comp
      measurable_snd.fst.fst))
  have hQBad : MeasurableSet QBad := hBad.preimage
    ((measurable_snd.snd.prodMk measurable_fst.snd).prodMk hY)
  have hX (x : X[k,l n]) (hx : x∈X₀) :
      (∀ i,‖ginibreFrameAnchoredPrefix x i‖≤H ∧ ‖(ginibreFrameAnchoredPrefix x i)⁻¹‖≤H) ∧
      (∀ i,ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i)≤r₀) :=
    ⟨fun i ↦ max_le_iff.mp (hx.2 i),
      fun i ↦ (ginibreFrameCoordinateSize_le_clipping hβ.le x hx.1 i).trans (hβ'.trans (min_le_left _ _))⟩
  have hR' (x : S[k,l n]) (hx : x∈R₀) (i : J[l n]) : (x i).PosDef ∧ ‖x i-1‖≤r₀ :=
    ⟨(hx i).1,(hx i).2.trans (min_le_left _ _)⟩
  have hθpos : 0<θ := ha₀.trans_le hθn.1
  let : IsProbabilityMeasure φ := isProbabilityMeasure_crossoverCenterWishartRadialTilt _ _ _
  let : IsProbabilityMeasure (ginibreScaledWishartLaw (W n:ℝ) (W n) (k+1)) :=
    isProbabilityMeasure_ginibreScaledWishartLaw_self _ _
  let : IsProbabilityMeasure (ρ n) := inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  let : SFinite μ₀ := Measure.prod.instSFinite
  have hμ₁ : μ₁ univ≤C := by
    unfold μ₁
    rw [← univ_prod_univ,Measure.prod_prod,← univ_prod_univ,Measure.prod_prod,measure_univ (μ:=φ),mul_one]
    exact (mul_le_mul' hMn (ginibreFrameNormalizedTrueTangentMeasure_univ_le_one _ _ _ _)).trans_eq (mul_one _)
  let : IsFiniteMeasure μ₁ := ⟨hμ₁.trans_lt hC.lt_top⟩
  have hμ' : μ'.real univ≤A₀*C.toReal := by
    unfold μ' A₀
    rw [measureReal_def,← univ_prod_univ,Measure.prod_prod,ENNReal.toReal_mul,← measureReal_def]
    exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hC hμ₁) measureReal_nonneg
  let m₂ := mass n
  have hmF : m₂<⊤ := hM₂.trans (by norm_num)
  have hm₂ : m₂.toReal≤2 := by
    simpa only [ENNReal.toReal_ofNat] using ENNReal.toReal_mono (by norm_num : (2:ℝ≥0∞)≠⊤) hM₂.le
  have hFMeas : Measurable (F₀ n) :=
    measurable_crossoverCenterFiniteMarkedTest _ _ _ (hZ n) _ measurable_const _ _ _
  have hFNorm (z : Ref) : ‖F₀ n z‖≤DClip := by
    simpa only [DClip,pow_two,mul_assoc] using norm_crossoverCenterFiniteMarkedTest_le
      (W n) (dN n) (Z n) (fun _ ↦ (1:P[k]→ᵇℂ))
      (fun _ ↦ (BoundedContinuousFunction.norm_le zero_le_one).mpr (fun _ ↦ by simp)) _ _ _ z
  have hFInt : Integrable (F₀ n) μ' :=
    (integrable_const DClip).mono' hFMeas.aestronglyMeasurable (.of_forall hFNorm)
  have hTilt := crossoverCenterReferenceProduct_withDensity_rankDet η₀ (ν b n) (Q n) k (l n) (W n) hM₀ hmF
  let DRank (z : Ref) : ℝ≥0∞ := crossoverCenterWishartFieldDetPower (k+1) z.2.1.2
  have hDRank : Measurable DRank := (measurable_crossoverCenterWishartFieldDetPower _).comp measurable_snd.fst.snd
  have hDRankF : ∀ᵐ z ∂μ,DRank z<⊤ := .of_forall fun z ↦
    (ENNReal.prod_ne_top fun _ _ ↦ ENNReal.ofReal_ne_top).lt_top
  have hJInt : Integrable J₁ μ :=
    (integrable_withDensity_iff_integrable_smul' hDRank hDRankF).mp (hTilt.symm ▸ hFInt.smul_measure hmF.ne)
  have hDInt : Integrable d₀ μ := by
    have hI := (integrable_const (1:ℝ) : Integrable (fun _ : Ref ↦ (1:ℝ)) μ').smul_measure hmF.ne
    have hI' := (integrable_withDensity_iff_integrable_smul' hDRank hDRankF).mp (hTilt.symm ▸ hI)
    simpa only [smul_eq_mul,mul_one,d₀,DRank] using hI'
  have hPInt : Integrable (crossoverSpatialPinCoordinateWeight k (l n) (W n) (dN n) 0)
      (crossoverSpatialPinProductMeasure k (l n) (W n)) := by
    refine ⟨(measurable_crossoverSpatialPinCoordinateWeight _ _ _ _ _).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    exact hPN.trans_lt hM.lt_top
  have hMP := measurePreserving_crossoverSpatialPinProductAssoc k (l n) (W n)
  have hPInt' : Integrable P₀ μP := hMP.integrable_comp_of_integrable hPInt
  obtain ⟨hIntEq,hUInt₀⟩ :=
    hT.2 X₀ Sᵥ R₀ hX₀ hSᵥ hR₀ hX hR' (dN n) id measurable_id (fun _ _ _ ↦ rfl)
      (fun _ ↦ 1) measurable_const
  simp only [id_eq,one_mul] at hIntEq hUInt₀
  have hμEq : μ.restrict SRef =
      η₀.prod (((ν b n).prod ((ρ n).restrict R₀)).prod ((Q n).restrict X₀)) :=
    restrict_crossoverCenterReferenceProduct _ _ _ _ _ _
  have hUEq : (∫ z in SRaw,P₀ z ∂μP)=θ • ∫ z in SRef,U z ∂μ := by
    rw [hμEq]
    exact hIntEq
  have hUInt : IntegrableOn U SRef μ := by
    unfold IntegrableOn
    rw [hμEq]
    exact hUInt₀ hθpos.ne' hPInt'.integrableOn
  have hImageBad : rawEq '' PBad = {v : X[k,l n]×(I[k]×C[k,l n]) |
      (∃ i,H₀<max ‖ginibreFrameAnchoredPrefix v.1 i‖ ‖(ginibreFrameAnchoredPrefix v.1 i)⁻¹‖) ∨
      v.2.1∉Metric.closedBall 0 K₀ ∨ E₀≤crossoverSpatialMicroscopicEnergy k (l n) 1 1 v.1 v.2.2.2} := by
    rw [show PBad = rawEq ⁻¹'
      {v : X[k,l n]×(I[k]×C[k,l n]) |
        (∃ i,H₀<max ‖ginibreFrameAnchoredPrefix v.1 i‖ ‖(ginibreFrameAnchoredPrefix v.1 i)⁻¹‖) ∨
        v.2.1∉Metric.closedBall 0 K₀ ∨ E₀≤crossoverSpatialMicroscopicEnergy k (l n) 1 1 v.1 v.2.2.2} from rfl,
      image_preimage_eq _ rawEq.surjective]
  have hBadBound : N (rawEq '' PBad) ≤ ENNReal.ofReal e := by rw [hImageBad]; exact hTN
  have hImageOuter : rawEq '' SRawᶜ ⊆ (crossoverCenterRetainedPinChart k (l n) β r R b)ᶜ ∪ rawEq '' PBad := by
    rintro _ ⟨z,hz,rfl⟩
    by_contra hn
    apply hz
    have hc : rawEq z∈crossoverCenterRetainedPinChart k (l n) β r R b := not_not.mp (fun hy ↦ hn (Or.inl hy))
    have he : z∉PBad := fun hy ↦ hn (Or.inr ⟨z,hy,rfl⟩)
    have hHeight (i : J[l n]) : max ‖ginibreFrameAnchoredPrefix z.1.1 i‖
        ‖(ginibreFrameAnchoredPrefix z.1.1 i)⁻¹‖≤H₀ :=
      le_of_not_gt fun hi ↦ he (Or.inl ⟨i,hi⟩)
    have hStrict : z.1.2∈Metric.closedBall 0 K₀ :=
      not_not.mp fun hv ↦ he (Or.inr (Or.inl hv))
    exact ⟨⟨⟨hc.1,fun i ↦ (hHeight i).trans (le_max_left _ _)⟩,
      Metric.closedBall_subset_closedBall hJ₀ hStrict⟩,hc.2.2.1,hc.2.2.2⟩
  have hPOut : ‖∫ z in SRawᶜ,P₀ z ∂μP‖≤e+e := by
    have hRaw : N (rawEq '' SRawᶜ)≤ENNReal.ofReal (e+e) := by
      rw [ENNReal.ofReal_add he.le he.le]
      exact (measure_mono hImageOuter).trans ((measure_union_le _ _).trans (add_le_add hOffN hBadBound))
    refine (norm_integral_le_integral_norm _).trans ?_
    have hI : (∫ z in SRawᶜ,‖P₀ z‖ ∂μP)=(N (rawEq '' SRawᶜ)).toReal :=
      integral_crossoverSpatialFrameStrictPinNorm_eq_image k (l n) (W n) (dN n) 0 SRawᶜ hSRaw.compl hPInt
    rw [hI]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hRaw).trans_eq (ENNReal.toReal_ofReal (by positivity))
  let BadObs := Bad.indicator (fun _ ↦ (1:ℂ))
  let absC (z : ℂ) : ℂ := ‖z‖
  have hAbs : Measurable absC := Complex.continuous_ofReal.measurable.comp continuous_norm.measurable
  have hAbsSmul (c : ℝ) (hc : 0≤c) (z : ℂ) : absC (c • z)=c • absC z := by
    unfold absC
    rw [norm_smul,Real.norm_of_nonneg hc,Complex.real_smul,Complex.ofReal_mul]
  have hBadEq := (hT.2 X₀ Sᵥ R₀ hX₀ hSᵥ hR₀ hX hR' (dN n) absC hAbs hAbsSmul
    BadObs (measurable_const.indicator hBad)).1
  have hBadRaw (z : Raw) : BadObs (badRaw z)*absC (P₀ z) = PBad.indicator (fun z ↦ (‖P₀ z‖:ℂ)) z := by
    by_cases hz : z∈PBad
    · rw [indicator_of_mem hz,show BadObs (badRaw z)=1 from
      indicator_of_mem (show badRaw z∈Bad from hz) _,one_mul]
    · rw [indicator_of_notMem hz,show BadObs (badRaw z)=0 from
      indicator_of_notMem (show badRaw z∉Bad from hz) _,zero_mul]
  have hBadRef (z : Ref) : BadObs (badRef z)*absC (U z) = QBad.indicator (fun z ↦ (‖U z‖:ℂ)) z := by
    by_cases hz : z∈QBad
    · rw [indicator_of_mem hz,show BadObs (badRef z)=1 from
      indicator_of_mem (show badRef z∈Bad from hz) _,one_mul]
    · rw [indicator_of_notMem hz,show BadObs (badRef z)=0 from
      indicator_of_notMem (show badRef z∉Bad from hz) _,zero_mul]
  have hBadInt : θ*(∫ z in SRef,QBad.indicator (fun z ↦ ‖U z‖) z ∂μ)≤e := by
    have heq : (∫ z in SRaw,BadObs (badRaw z)*absC (P₀ z) ∂μP) =
        θ • ∫ z in SRef,BadObs (badRef z)*absC (U z) ∂μ := by
      rw [hμEq]
      exact hBadEq
    simp_rw [hBadRaw,hBadRef] at heq
    rw [integral_indicator hPBad,integral_indicator hQBad,Measure.restrict_restrict hPBad,
      Measure.restrict_restrict hQBad,integral_complex_ofReal,integral_complex_ofReal,
      Complex.real_smul,← Complex.ofReal_mul] at heq
    have heq' := Complex.ofReal_injective heq
    have hI : (∫ z in PBad∩SRaw,‖P₀ z‖ ∂μP)=(N (rawEq '' (PBad∩SRaw))).toReal :=
      integral_crossoverSpatialFrameStrictPinNorm_eq_image k (l n) (W n) (dN n) 0 _
        (hPBad.inter hSRaw) hPInt
    rw [integral_indicator hQBad,Measure.restrict_restrict hQBad,← heq',hI]
    have hB : N (rawEq '' (PBad∩SRaw))≤ENNReal.ofReal e :=
      (measure_mono (image_mono inter_subset_left)).trans hBadBound
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hB).trans_eq (ENNReal.toReal_ofReal he.le)
  have hAETube := hAng hb₂' n (t n)
  have hLift : QuasiMeasurePreserving (fun z : Ref ↦ z.2.1.1) μ (ν b n) :=
    (Measure.quasiMeasurePreserving_fst (μ:=ν b n) (ν:=ρ n)).comp
      ((Measure.quasiMeasurePreserving_fst (μ:=(ν b n).prod (ρ n)) (ν:=Q n)).comp
        (Measure.quasiMeasurePreserving_snd (μ:=η₀) (ν:=μ₀)))
  have hIntBound : ∀ᵐ z ∂μ.restrict SRef,
      ‖U z-J₁ z‖≤2*QBad.indicator (fun v ↦ ‖U v‖) z + (εSrc*J^2)*d₀ z := by
    filter_upwards [ae_restrict_of_ae (s:=SRef) (hLift.ae hAETube),
      ae_restrict_mem hSRef (μ:=μ)] with z hγ hzS
    by_cases hzB : z∈QBad
    · rw [indicator_of_mem hzB]
      exact (norm_crossoverCenterUncutMarkedIntegrand_sub_clipped_le _ _ _ z
        (crossoverCenterSourceWeightRadius_pos d) hJ).trans
        (le_add_of_nonneg_right (by positivity : 0≤(εSrc*J^2)*d₀ z))
    · rw [indicator_of_notMem hzB,mul_zero,zero_add,norm_sub_rev]
      let x := z.2.2
      let R' := z.2.1.2
      let T' := schurFlagUpperOfSpectral (dN n) z.1.2
      let Γ := crossoverCompactDecodedChartIncrements (Z n z.2.1.1)
      let Y' := Y z
      have hHeight (i : J[l n]) :
          ‖ginibreFrameAnchoredPrefix x i‖≤H₀ ∧ ‖(ginibreFrameAnchoredPrefix x i)⁻¹‖≤H₀ :=
        max_le_iff.mp (le_of_not_gt fun hi ↦ hzB (Or.inl ⟨i,hi⟩))
      have hStrict : ‖z.1.2‖≤K₀ := mem_closedBall_zero_iff.mp
        (not_not.mp fun hv ↦ hzB (Or.inr (Or.inl hv)))
      have hE : crossoverSpatialMicroscopicEnergy k (l n) 1 1 x Y'≤E₀ :=
        le_of_not_ge fun hv ↦ hzB (Or.inr (Or.inr hv))
      have hZr (i : J[l n]) : ‖ginibreCyclicCoordinateMatrix (Z n z.2.1.1) i‖≤r := (hγ.2 i).1
      have hΓ (i : J[l n]) : ‖(Γ i).val-1‖≤r := (hγ.2 i).2
      have hRr (i : J[l n]) : ‖R' i-1‖≤r := (hzS.2.1.2 i).2
      have hx (i : J[l n]) : ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i)≤r :=
        (ginibreFrameCoordinateSize_le_clipping hβ.le x hzS.2.2.1 i).trans hβ'
      have hrT' : r≤rT := (min_le_right _ _).trans (min_le_left _ _)
      have hrS' : r≤rS := (min_le_right _ _).trans (min_le_right _ _)
      obtain ⟨hbB,hbEdge⟩ := hTube hLN (hW n) hAspN (dN n) z.1.2 x z.1.1
        (Z n z.2.1.1) R' hDN hStrict hγ.1 hHeight
        (fun i ↦ (hx i).trans hrT') (fun i ↦ (hZr i).trans hrT')
        (fun i ↦ (hRr i).trans hrT') (fun i ↦ (hΓ i).trans hrT') hE
      have hSource := hSourceBound hLN (hW n) hNN (dN n) T' x R' Y' hDN
        (fun i ↦ (hRr i).trans hrS') (fun i ↦ by
          rw [norm_ginibreClosedHeightReadout_rotate_sub z.1.1 Γ hγ.1]
          exact (hΓ i).trans hrS')
      have hSource' := hSource.trans (add_le_add_left hRadN (εSrc/2))
      have hErr := norm_crossoverCenterFiniteMarkedTest_sub_uncut_le
        (W n) (dN n) (Z n) z (crossoverCenterSourceWeightRadius_pos d) hJ hJ hεSrc.le
        (hSource'.trans_eq (by ring)) (hbB.trans hJB) (hbEdge.trans hJEdge)
      simpa only [d₀,J₁,pow_two,mul_assoc,mul_left_comm,mul_comm] using hErr
  have hBoundD : (∫ z,d₀ z ∂μ)≤2*(A₀*C.toReal) := by
    have hI := integral_crossoverCenterReferenceProduct_rankDet_on η₀ (ν b n) (Q n) k (l n) (W n)
      hM₀ hmF univ MeasurableSet.univ (fun _ ↦ (1:ℂ))
    simp only [Measure.restrict_univ,mul_one,integral_const,Complex.real_smul] at hI
    have heq : (∫ z,(d₀ z:ℂ) ∂μ) = (m₂.toReal:ℂ)*((μ'.real univ:ℝ):ℂ) := by
      simpa only [μ,μ',d₀,m₂,measureReal_def,Complex.real_smul,smul_eq_mul,mul_one] using hI
    rw [integral_complex_ofReal,← Complex.ofReal_mul] at heq
    rw [Complex.ofReal_injective heq]
    exact mul_le_mul hm₂ hμ' measureReal_nonneg (by norm_num)
  have hInside : θ*(∫ z in SRef,‖U z-J₁ z‖ ∂μ)≤2*e+e := by
    have hG : IntegrableOn (fun z ↦ QBad.indicator (fun v ↦ ‖U v‖) z) SRef μ :=
      (integrableOn_indicator_iff hQBad.nullMeasurableSet).mpr
        (show IntegrableOn (fun z ↦ ‖U z‖) (QBad∩SRef) μ from
          (show IntegrableOn (fun z ↦ ‖U z‖) SRef μ from hUInt.norm).mono_set inter_subset_right)
    have hBound := integral_mono_ae (hUInt.sub hJInt.integrableOn).norm
      ((hG.const_mul 2).add (hDInt.integrableOn.const_mul (εSrc*J^2))) hIntBound
    refine (mul_le_mul_of_nonneg_left hBound hθpos.le).trans ?_
    change θ*(∫ z in SRef,
      ((fun z ↦ 2*QBad.indicator (fun v ↦ ‖U v‖) z)+(fun z ↦ (εSrc*J^2)*d₀ z)) z ∂μ)≤_
    rw [integral_add' (hG.const_mul 2) (hDInt.integrableOn.const_mul (εSrc*J^2)),
      integral_const_mul,integral_const_mul,mul_add,mul_left_comm θ]
    apply add_le_add (mul_le_mul_of_nonneg_left hBadInt (by norm_num))
    have hD := integral_mono_measure (Measure.restrict_le_self : μ.restrict SRef≤μ)
      (.of_forall fun _ ↦ ENNReal.toReal_nonneg : ∀ᵐ z ∂μ,0≤d₀ z) hDInt
    calc
      _ ≤ a₁*((εSrc*J^2)*(2*(A₀*C.toReal))) := by
        refine mul_le_mul hθn.2 (mul_le_mul_of_nonneg_left (hD.trans hBoundD) (by positivity)) ?_ ha₁.le
        exact mul_nonneg (by positivity) (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)
      _ = (2*a₁*C.toReal*A₀*J^2)*εSrc := by ring
      _ ≤ (2*(a₁+1)*(C.toReal+1)*(A₀+1)*(J+1)^2)*εSrc := by gcongr <;> linarith
      _ = e := by
        unfold εSrc
        rw [mul_comm,div_mul_cancel₀ _ (by positivity [measureReal_nonneg (μ:=η₀) (s:=univ)])]
  have hClipTail : θ*‖∫ z in SRefᶜ,J₁ z ∂μ‖≤e := by
    change θ*‖∫ z in SRefᶜ,(DRank z).toReal • F₀ n z ∂μ‖≤e
    rw [integral_crossoverCenterReferenceProduct_rankDet_on η₀ (ν b n) (Q n) k (l n) (W n)
      hM₀ hmF SRefᶜ hSRef.compl (F₀ n),norm_smul,Real.norm_of_nonneg ENNReal.toReal_nonneg]
    have hS : SRefᶜ=(univ : Set (G[k]×I[k]))×ˢTubeᶜ := by ext z; simp [SRef,Tube]
    have hO' : μ'.real SRefᶜ≤A₀*εOut := by
      rw [measureReal_def,hS,Measure.prod_prod,ENNReal.toReal_mul,← ENNReal.toReal_ofReal hεOut.le]
      exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono ENNReal.ofReal_ne_top hO) ENNReal.toReal_nonneg
    calc
      _ ≤ a₁*(2*(DClip*(A₀*εOut))) := by
        refine mul_le_mul hθn.2 (mul_le_mul hm₂ ?_ (norm_nonneg _) (by norm_num)) (by positivity) ha₁.le
        exact (norm_setIntegral_le_of_norm_le_const (measure_lt_top μ' SRefᶜ) (fun z _ ↦ hFNorm z)).trans
          (mul_le_mul_of_nonneg_left hO' hDClip)
      _ = (2*a₁*A₀*DClip)*εOut := by ring
      _ ≤ (2*(a₁+1)*(A₀+1)*(DClip+1))*εOut := by gcongr <;> linarith
      _ = e := by
        unfold εOut
        rw [mul_comm,div_mul_cancel₀ _ (by positivity [measureReal_nonneg (μ:=η₀) (s:=univ)])]
  have hFinal := norm_integral_sub_scaled_integral_le μP μ hSRaw hSRef hPInt' hJInt hUInt
    hθpos.le hUEq hPOut hInside hClipTail
  have hMap := hMP.integral_comp rawEq.measurableEmbedding
    (crossoverSpatialPinCoordinateWeight k (l n) (W n) (dN n) 0)
  change (∫ z,P₀ z ∂μP) =
    ∫ z,crossoverSpatialPinCoordinateWeight k (l n) (W n) (dN n) 0 z
      ∂crossoverSpatialPinProductMeasure k (l n) (W n) at hMap
  rw [hMap] at hFinal
  exact hFinal.trans (by unfold e; linarith)

end NHBandPoisson
