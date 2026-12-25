module

public import NHBandPoisson.CrossoverCenterRetainedPhysicalIntegral
public import NHBandPoisson.CrossoverCenterReferenceProduct
public import NHBandPoisson.CrossoverCenterFiniteMarkedTest
public import NHBandPoisson.CrossoverSpatialPinIntegrability
public import NHBandPoisson.GinibreClosedFrameIncrementBounds

/-! A bound for the finite clipped reference tests that is independent
of the strict-entry and determinant clipping thresholds. -/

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

set_option maxHeartbeats 15000000 in
theorem CrossoverCenterAngularChart.exists_eventually_norm_integral_finiteMarkedTest_le
    {k : ℕ} {l W : ℕ→ℕ} {δ τ : ℝ}
    {ζ : G[k]→M[k]} {Z : ∀ n,Ω[k,l n]→V[k,l n]}
    (h : CrossoverCenterAngularChart (k+1) l δ ζ Z) (hδ : 0<δ)
    (hζ : Measurable ζ) (hZ : ∀ n,Measurable (Z n))
    (hW : ∀ n,0<W n) (hWidth : Tendsto W atTop atTop)
    (hl : Tendsto l atTop atTop) (hL : ∀ᶠ n in atTop,3≤l n+1)
    (hτ : 0<τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ))
    {C M : ℝ≥0∞} (hC : C≠⊤) (hM : M≠⊤) {a₀ : ℝ} (ha₀ : 0<a₀)
    (hθ : ∀ᶠ n in atTop,a₀≤(crossoverCenterRetainedOrdinaryCoefficient k (l n) (W n)).toReal)
    (dN : ℕ→F[k]→ℂ) (hMpin : ∀ᶠ n in atTop,
      (∫⁻ p,ENNReal.ofReal ‖crossoverSpatialPinCoordinateWeight k (l n) (W n) (dN n) 0 p‖
        ∂crossoverSpatialPinProductMeasure k (l n) (W n))≤M) :
    let t n := 3/(2*(W n:ℝ))
    let ν (b : ℝ) n := (ginibreSpectralHeatBridge (k+1) (t n) (l n)).withDensity
      (fun u ↦ ENNReal.ofReal (crossoverCenterAngularCompactLikelihood b (t n) ζ (Z n) u))
    (∀ᶠ n in atTop,ν δ n univ≤C) →
    ∀ {K r₁ r₃ : ℝ} (_hK : 0<K) (h₁ : 0<r₁) (h₃ : 0<r₃)
      (g : G[k]→P[k]→ᵇℂ) (hg : Measurable (fun z : G[k]×P[k] ↦ g z.1 z.2)) (hg₁ : ∀ a,‖g a‖≤1)
      (f : ℂ→ᵇℂ) (hf : ∀ z,‖f z‖≤‖z‖),
      let η := (ENNReal.ofReal (Real.pi⁻¹))^Fintype.card (FlagLowerEntry (k+1)) • (volume : Measure I[k])
      let η₀ := (complexUnitaryHaar F[k]).prod (η.restrict (Metric.closedBall 0 K))
      let Q n := ginibreFrameNormalizedTrueTangentMeasure k (l n) (W n) 0
      let ρ n := Measure.pi (fun _ : J[l n] ↦ ginibreScaledWishartLaw (W n:ℝ) (W n) (k+1))
      let J₀ n := crossoverCenterFiniteMarkedTest (W n) (dN n) (Z n) g
        (crossoverComplexClip r₁ h₁) f (crossoverComplexClip r₃ h₃)
      ∃ b>0,b≤δ ∧ ∀ᶠ n in atTop,
        ‖∫ z,(crossoverCenterWishartFieldDetPower (k+1) z.2.1.2).toReal • J₀ n z
          ∂η₀.prod (((ν b n).prod (ρ n)).prod (Q n))‖≤M.toReal/a₀+1 := by
  classical
  intro t ν hMass K r₁ r₃ hK h₁ h₃ g hg hg₁ f hf η η₀ Q ρ J₀
  let c₁ := crossoverComplexClip r₁ h₁
  let c₃ := crossoverComplexClip r₃ h₃
  let B₀ := ‖c₁‖*‖f‖*‖c₃‖
  have hB₀ : 0≤B₀ := by unfold B₀; positivity
  let Sᵥ := Metric.closedBall (0 : I[k]) K
  have hSᵥ : MeasurableSet Sᵥ := Metric.isClosed_closedBall.measurableSet
  let : IsFiniteMeasure (η.restrict Sᵥ) := by
    unfold η
    rw [Measure.restrict_smul]
    constructor
    rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ]
    have hs : IsCompact Sᵥ := isCompact_closedBall _ _
    exact ENNReal.mul_lt_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top).lt_top hs.measure_lt_top
  let : IsFiniteMeasure η₀ := by unfold η₀; infer_instance
  let p := (2*(B₀+1)*(η₀.real univ+1))⁻¹
  have hp : 0<p := by unfold p; positivity
  have hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hWidth
  obtain ⟨H,hH,hExcept⟩ := exists_eventually_crossoverCenterReferenceProduct_retained_exception
    k l W hl hW hWide hτ hRatio hC hp
  obtain ⟨r,R,b₀,hr,hR,_,hb₀,hbδ,HT⟩ :=
    h.exists_integral_retainedPhysicalPin hδ hζ hZ hW hWidth hL hH (RMax:=1) zero_lt_one
  let β := r/(Real.sqrt (Fintype.card (GinibreHermitianComponent (k+1)):ℝ)+1)
  have hβ : 0<β := div_pos hr (by positivity)
  have hβ' : Real.sqrt (Fintype.card (GinibreHermitianComponent (k+1)):ℝ)*β≤r := by
    unfold β
    rw [← mul_div_assoc]
    exact (div_le_iff₀ (by positivity)).mpr (by nlinarith only [hr.le])
  let b := b₀
  have hb := hb₀
  have hbδ' : b≤δ := hbδ
  refine ⟨b,hb,hbδ',?_⟩
  let : ∀ n, IsProbabilityMeasure (ginibreSpectralHeatBridge (k+1) (t n) (l n)) :=
    fun n ↦ isProbabilityMeasure_ginibreSpectralHeatBridge _ (by unfold t; positivity [hW n]) _
  let : ∀ n,SFinite (ν b n) := fun n ↦
    Measure.withDensity.instSFinite (μ:=ginibreSpectralHeatBridge (k+1) (t n) (l n))
  let : ∀ n, IsFiniteMeasure (Q n) := fun n ↦
    ⟨(ginibreFrameNormalizedTrueTangentMeasure_univ_le_one _ _ _ _).trans_lt ENNReal.one_lt_top⟩
  let fMass n := (∫⁻ R,crossoverCenterWishartFieldDetPower (k+1) R ∂ρ n)
  obtain ⟨hm,_,_,_,_⟩ := exists_tendsto_crossoverCenterWishartRadialTilt_tube k l W hW hWide hRatio
  have hMass' : ∀ᶠ n in atTop,ν b n univ≤C := hMass.mono fun n hn ↦
    (withDensity_mono (.of_forall fun u ↦ ENNReal.ofReal_le_ofReal
      (crossoverCenterAngularCompactLikelihood_mono hbδ' (t n) ζ (Z n) u)) univ).trans hn
  filter_upwards [HT b hb le_rfl,hExcept H le_rfl β hβ r hr (ν b) hMass',
    hMass',hMpin,hθ,hm.eventually_const_lt (by simp : (0:ℝ≥0∞)<1),
    hm.eventually_lt_const (by norm_num : (1:ℝ≥0∞)<2)] with n hT hE hMn hMnPin hθn hm₀ hm₂
  let X₀ := crossoverCenterRetainedFrameDomain k (l n) β H
  let R₀ := crossoverCenterRetainedWishartDomain k (l n) r
  let A₀ := (univ : Set (G[k]×I[k]))×ˢ(((univ : Set Ω[k,l n])×ˢR₀)×ˢX₀)
  let A₁ := ((univ : Set Ω[k,l n])×ˢR₀)×ˢX₀
  let φ := crossoverCenterWishartRadialTilt k (l n) (W n)
  let μ := ((ν b n).prod (ρ n)).prod (Q n)
  let μ' := ((ν b n).prod φ).prod (Q n)
  let θ := crossoverCenterRetainedOrdinaryCoefficient k (l n) (W n)
  let d₀ (z : (G[k]×I[k])×((Ω[k,l n]×S[k,l n])×X[k,l n])) :=
    crossoverCenterWishartFieldDetPower (k+1) z.2.1.2
  let U (z : (G[k]×I[k])×((Ω[k,l n]×S[k,l n])×X[k,l n])) :=
    crossoverCenterUncutMarkedIntegrand (W n) (dN n) z.1.1 z.1.2
      (Z n z.2.1.1) z.2.1.2 z.2.2
  let F₀ (z : (G[k]×I[k])×((Ω[k,l n]×S[k,l n])×X[k,l n])) := (d₀ z).toReal • J₀ n z
  let : IsProbabilityMeasure φ := isProbabilityMeasure_crossoverCenterWishartRadialTilt _ _ _
  let : IsProbabilityMeasure (ginibreScaledWishartLaw (W n:ℝ) (W n) (k+1)) :=
    isProbabilityMeasure_ginibreScaledWishartLaw_self _ _
  let : IsProbabilityMeasure (ρ n) := inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  have hμ' : μ' univ≤C := by
    unfold μ'
    rw [← univ_prod_univ,Measure.prod_prod,← univ_prod_univ,Measure.prod_prod,measure_univ (μ:=φ),mul_one]
    exact (mul_le_mul' hMn (ginibreFrameNormalizedTrueTangentMeasure_univ_le_one _ _ _ _)).trans_eq (mul_one _)
  let : IsFiniteMeasure μ' := ⟨hμ'.trans_lt hC.lt_top⟩
  have hX₀ : MeasurableSet X₀ := measurableSet_crossoverCenterRetainedFrameDomain _ _ _ _
  have hR₀ : MeasurableSet R₀ := measurableSet_crossoverCenterRetainedWishartDomain _ _ _
  have hA₀ : MeasurableSet A₀ :=
    MeasurableSet.univ.prod ((MeasurableSet.univ.prod hR₀).prod hX₀)
  have hX (x : X[k,l n]) (hx : x∈X₀) :
      (∀ i,‖ginibreFrameAnchoredPrefix x i‖≤H ∧ ‖(ginibreFrameAnchoredPrefix x i)⁻¹‖≤H) ∧
      (∀ i,ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i)≤r) :=
    ⟨fun i ↦ max_le_iff.mp (hx.2 i),fun i ↦ (ginibreFrameCoordinateSize_le_clipping hβ.le x hx.1 i).trans hβ'⟩
  have hR' (R' : S[k,l n]) (hR' : R'∈R₀) (i : J[l n]) :
      (R' i).PosDef ∧ ‖R' i-1‖≤r := hR' i
  let absC (c : ℂ) : ℂ := ‖c‖
  have hAbs : Measurable absC := Complex.continuous_ofReal.measurable.comp continuous_norm.measurable
  have hAbsSmul (a : ℝ) (ha : 0≤a) (c : ℂ) : absC (a • c)=a • absC c := by
    unfold absC
    rw [norm_smul,Real.norm_of_nonneg ha,Complex.real_smul,Complex.ofReal_mul]
  obtain ⟨hRet,hRetInt⟩ :=
    hT.2 X₀ Sᵥ R₀ hX₀ hSᵥ hR₀ hX hR' (dN n) absC hAbs hAbsSmul (fun _ ↦ 1) measurable_const
  simp only [one_mul] at hRet hRetInt
  let P₀ (z : (X[k,l n]×I[k])×C[k,l n]) : ℂ :=
    crossoverSpatialPinCoordinateWeight k (l n) (W n) (dN n) 0 (z.1.1,z.1.2,z.2)
  let μP := ((Q n).prod η).prod (crossoverSpatialFullRadialAngularMeasure k (l n) (W n))
  have hIntP : Integrable (crossoverSpatialPinCoordinateWeight k (l n) (W n) (dN n) 0)
      (crossoverSpatialPinProductMeasure k (l n) (W n)) := by
    refine ⟨(measurable_crossoverSpatialPinCoordinateWeight _ _ _ _ _).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    exact hMnPin.trans_lt hM.lt_top
  have hMP := measurePreserving_crossoverSpatialPinProductAssoc k (l n) (W n)
  have hPInt : Integrable P₀ μP := hMP.integrable_comp_of_integrable hIntP
  have hPBound : ∫⁻ z,ENNReal.ofReal ‖P₀ z‖ ∂μP ≤ M := by
    have hMap := hMP.lintegral_comp
      ((measurable_crossoverSpatialPinCoordinateWeight k (l n) (W n) (dN n) 0).norm.ennreal_ofReal)
    exact hMap.trans_le hMnPin
  have hPAbs : Integrable (fun z ↦ absC (P₀ z)) μP := hPInt.norm.ofReal
  have hθ₀ : 0<θ.toReal := ha₀.trans_le hθn
  have hUAbs : IntegrableOn (fun z ↦ absC (U z)) A₀ (η₀.prod μ) := by
    rw [IntegrableOn,restrict_crossoverCenterReferenceProduct]
    exact hRetInt hθ₀.ne' hPAbs.integrableOn
  have hUInt : IntegrableOn (fun z ↦ ‖U z‖) A₀ (η₀.prod μ) := by
    have hRe := hUAbs.re
    change IntegrableOn (fun z ↦ (absC (U z)).re) A₀ (η₀.prod μ) at hRe
    simpa only [absC,Complex.ofReal_re] using hRe
  let APhys := (X₀×ˢSᵥ)×ˢ((fun z : C[k,l n] ↦ (crossoverSpatialRadialRead k (l n) z.1,z.2)) ⁻¹'
    (R₀×ˢ(ginibreCyclicHeightIncrements ⁻¹' crossoverCenterPhysicalAngularChart k (l n) R b)))
  have hNormRet : (∫ z in A₀,‖U z‖ ∂η₀.prod μ)≤M.toReal/a₀ := by
    have hEq : (∫ z in APhys,(‖P₀ z‖:ℂ) ∂μP) =
      θ.toReal • ∫ z,(‖U z‖:ℂ) ∂η₀.prod (((ν b n).prod ((ρ n).restrict R₀)).prod ((Q n).restrict X₀)) :=
      hRet
    rw [integral_complex_ofReal,integral_complex_ofReal,Complex.real_smul,← Complex.ofReal_mul,
      ← restrict_crossoverCenterReferenceProduct] at hEq
    have hEq' := Complex.ofReal_injective hEq
    have hPS : (∫ z in APhys,‖P₀ z‖ ∂μP)≤M.toReal := by
      rw [← ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
      apply ENNReal.toReal_mono hM
      rw [ofReal_integral_eq_lintegral_ofReal hPInt.norm.integrableOn (.of_forall fun _ ↦ norm_nonneg _)]
      calc
        _ ≤ ∫⁻ z in univ, ENNReal.ofReal ‖P₀ z‖ ∂μP := lintegral_mono_set (subset_univ _)
        _ ≤ _ := by simpa only [Measure.restrict_univ] using hPBound
    apply (le_div_iff₀ ha₀).mpr
    calc
      _ = a₀*(∫ z in A₀,‖U z‖ ∂η₀.prod μ) := mul_comm _ _
      _ ≤ θ.toReal*(∫ z in A₀,‖U z‖ ∂η₀.prod μ) :=
        mul_le_mul_of_nonneg_right hθn (integral_nonneg fun _ ↦ norm_nonneg _)
      _ = _ := hEq'.symm
      _ ≤ _ := hPS
  have hmF : fMass n<⊤ := hm₂.trans (by norm_num)
  have hFMeas : Measurable (J₀ n) :=
    measurable_crossoverCenterFiniteMarkedTest _ _ _ (hZ n) _ hg _ _ _
  have hFNorm (z : (G[k]×I[k])×((Ω[k,l n]×S[k,l n])×X[k,l n])) : ‖J₀ n z‖≤B₀ :=
    norm_crossoverCenterFiniteMarkedTest_le _ _ _ _ hg₁ _ _ _ z
  have hFInt : Integrable (J₀ n) (η₀.prod μ') :=
    (integrable_const B₀).mono' hFMeas.aestronglyMeasurable (.of_forall hFNorm)
  have hρEq := crossoverCenterReferenceProduct_withDensity_rankDet η₀ (ν b n) (Q n) k (l n) (W n) hm₀ hmF
  have hd₀ : Measurable d₀ := (measurable_crossoverCenterWishartFieldDetPower _).comp measurable_snd.fst.snd
  have hFInt' : Integrable F₀ (η₀.prod μ) :=
    (integrable_withDensity_iff_integrable_smul' hd₀ (.of_forall fun z ↦
      (ENNReal.prod_ne_top fun _ _ ↦ ENNReal.ofReal_ne_top).lt_top)).mp (hρEq.symm ▸ hFInt.smul_measure hmF.ne)
  have hClip : ‖∫ z in A₀,F₀ z ∂η₀.prod μ‖≤M.toReal/a₀ :=
    (norm_integral_le_of_norm_le hUInt (.of_forall fun z ↦
      norm_crossoverCenterBoundedMarkedIntegrand_mul_angular_le_uncut _ _ _ _ _ _
        h₁ h₃ _ ((g z.1.1).norm_coe_le_norm _ |>.trans (hg₁ _)) f hf)).trans hNormRet
  have hOut : ‖∫ z in A₀ᶜ,F₀ z ∂η₀.prod μ‖≤1 := by
    change ‖∫ z in A₀ᶜ,(d₀ z).toReal • J₀ n z ∂η₀.prod μ‖≤1
    rw [integral_crossoverCenterReferenceProduct_rankDet_on η₀ (ν b n) (Q n) k (l n) (W n)
      hm₀ hmF A₀ᶜ hA₀.compl (J₀ n),norm_smul,Real.norm_of_nonneg ENNReal.toReal_nonneg]
    have hSet : A₀ᶜ=(univ : Set (G[k]×I[k]))×ˢA₁ᶜ := by ext x; simp [A₀,A₁]
    have hO : (η₀.prod μ').real A₀ᶜ≤η₀.real univ*p := by
      rw [measureReal_def,hSet,Measure.prod_prod,ENNReal.toReal_mul,← ENNReal.toReal_ofReal hp.le]
      exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono ENNReal.ofReal_ne_top hE) ENNReal.toReal_nonneg
    have hTwo : (fMass n).toReal≤2 := by
      simpa only [ENNReal.toReal_ofNat] using ENNReal.toReal_mono (by norm_num : (2:ℝ≥0∞)≠⊤) hm₂.le
    refine (mul_le_mul hTwo ((norm_setIntegral_le_of_norm_le_const (measure_lt_top (η₀.prod μ') A₀ᶜ)
      (fun z _ ↦ hFNorm z)).trans (mul_le_mul_of_nonneg_left hO hB₀)) (norm_nonneg _) (by norm_num)).trans ?_
    calc
      _ = (2*B₀*η₀.real univ)*p := by ring
      _ ≤ (2*(B₀+1)*(η₀.real univ+1))*p := by gcongr <;> linarith
      _ = _ := by unfold p; exact mul_inv_cancel₀ (by positivity)
  change ‖∫ z,F₀ z ∂η₀.prod μ‖≤_
  rw [← integral_add_compl hA₀ hFInt']
  exact (norm_add_le _ _).trans (add_le_add hClip hOut)

end NHBandPoisson
