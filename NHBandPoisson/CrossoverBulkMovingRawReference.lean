module

public import NHBandPoisson.CrossoverBulkMovingClippedReference
public import NHBandPoisson.CrossoverBulkMovingRawSection
public import NHBandPoisson.CrossoverBulkMovingPairMoment
public import NHBandPoisson.CrossoverBulkMicroscopicSourceBounds

/-! On the exact retained reference, a moving source has the same
bounded determinant tests as its limiting source. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology ENNReal Matrix.Norms.L2Operator ComplexOrder BoundedContinuousFunction

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin (k+1)
local notation "J[" l "]" => Fin (l+1)
local notation "G" => ComplexUnitary F
local notation "M" => Matrix F F ℂ
local notation "V[" l "]" => J[l]×(F×F)→ℝ
local notation "X" => HermitianMatrixCoordinates (k+1)
local notation "Y[" l "]" => J[l]→G
local notation "E[" l "]" => (J[l]→M)×(Y[l]×(Fin l→X))

set_option maxHeartbeats 10000000 in
theorem CrossoverBulkCompactChartData.exists_crossoverBulkMovingRawReference_section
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
    let γ n (v : Y[l n]) := crossoverCompactDecodedChartIncrements (Z n v)
    let x n := (ginibreFrameQuadraticReadoutEquiv (k+1) (l n)).symm
    ∀ (hK : ∀ n,(ginibreCyclicComplexRowCovariance (l n) (q n) (W n:ℝ)).PosDef),
    ∃ ε₀>0,∀ ε>0,ε≤ε₀ →
      let κ n := (ginibreFrameHierarchicalLaw (l n) (q n) (W n:ℝ) (hK n) (k+1)).withDensity
        (crossoverBulkPositiveClippedReferenceDensity ε (q n) (W n))
      ∀ (μ : ∀ n,Measure (J[l n]→M)) {R U P : ℝ≥0∞}, R≠⊤ → U≠⊤ → P≠⊤ →
      (∀ᶠ n in atTop,(μ n) univ≤R ∧ (ν n) univ≤U ∧ (κ n) univ≤P) →
      let ρ n := (μ n).prod ((ν n).prod (κ n))
      let ΩCut n (u : G) := crossoverBulkRetainedNormalizedChart (fun _ : Y[l n] ↦ u) (Z n) (b n)
      let OAll n (u : G) (d : F→ℂ) (y : Y[l n]) :=
        Complex.exp (crossoverSchurShiftedRadialExponent (a n) d (W n)
          (fun i : J[l n] ↦ u*ginibreGroupIntervalProduct (γ n y) 0 i.val))
      let U₀ n (T : M) (v : Fin (l n)→X) := crossoverSourcePositiveShiftedExponent (W n) (a n) T (x n v)
      let Pexp n T v := (Real.exp (U₀ n T v):ℂ)
      let BndAll n u d T (v : E[l n]) := max 1 ‖OAll n u d v.2.1‖*max 1 ‖Pexp n T v.2.2‖
      ∃ M₁ : ℝ≥0∞,M₁≠⊤ ∧
      (∀ᶠ n in atTop,∀ (u : G) (T T₀ : M),T.trace=0 → T₀.trace=0 →
        (∫⁻ v in ΩCut n u,ENNReal.ofReal (BndAll n u (d n) T v)^4 ∂ρ n)≤M₁ ∧
        (∫⁻ v in ΩCut n u,ENNReal.ofReal (BndAll n u d₀ T₀ v)^4 ∂ρ n)≤M₁) ∧
      ∀ (u : G) (A : ∀ n,E[l n]→ℂ), (∀ n,Measurable (A n)) →
      ∀ {K : ℝ≥0∞}, K≠⊤ →
      (∀ᶠ n in atTop,(∫⁻ v,‖A n v‖ₑ^2 ∂ρ n)≤K) →
      let Cut n := crossoverBulkRetainedNormalizedChart (fun _ : Y[l n] ↦ u) (Z n) (b n)
      (∀ n,MeasurableSet (Cut n)) →
      ∀ (T : ℕ→M) (T₀ : M), Tendsto T atTop (𝓝 T₀) → (∀ n,(T n).trace=0) → T₀.trace=0 →
      ∀ (f : ℂ→ᵇℂ),UniformContinuous f →
      let z n (d : F→ℂ) (i : F) := crossoverMicroscopicTestPoint (l n+1) (W n) (a n) (d i)
      let mark n (d : F→ℂ) (T : M) (v : E[l n]) :=
        let y := ginibreClosedHeightReadout u (γ n v.2.1)
        let G₀ := crossoverBulkPhysicalShiftedRadialDeterminant (fun _ : Y[l n] ↦ u) (Z n) (a n)
        let Q := G₀ (z n d) v/G₀ (fun _ ↦ a n) v
        let O := Complex.exp (crossoverSchurShiftedRadialExponent (a n) d (W n)
          (fun i : J[l n] ↦ u*ginibreGroupIntervalProduct (γ n v.2.1) 0 i.val))
        let P₀ : ℂ := Real.exp (crossoverSourcePositiveShiftedExponent (W n) (a n) T (x n v.2.2))
        Q*f (crossoverBulkPhysicalBorderDeterminant (a n) (z n d) (x n v.2.2) y v.1
          (W n) (diagonal d) T)*(O*P₀)
      let diff n (v : E[l n]) := A n v*(mark n (d n) (T n) v-mark n d₀ T₀ v)
      (∀ᶠ n in atTop,IntegrableOn (diff n) (Cut n) (ρ n)) ∧
      Tendsto (fun n ↦ ∫ v in Cut n,diff n v ∂ρ n) atTop (𝓝 0) := by
  intro q t ν γ x hK
  have hq n : q n∈Icc (0:ℝ) (1-δ) := ⟨sq_nonneg _,by unfold q; linarith only [hBulk n]⟩
  have hq₀ : ‖a₀‖^2<1 := by linarith only [hA,hδ]
  have ht n : 0<t n := crossoverBulkCompactHeatStep_pos (Nat.cast_pos.mpr (hW n))
    ((hq n).2.trans_lt (sub_lt_self _ hδ))
  let ν₀ n := ginibreSpectralHeatBridge (k+1) (t n) (l n)
  let : ∀ n,IsProbabilityMeasure (ν₀ n) := fun n ↦ isProbabilityMeasure_ginibreSpectralHeatBridge _ (ht n) _
  let : ∀ n,SFinite (ν n) := fun _ ↦ Measure.withDensity.instSFinite
  have hWr n : 0<(W n:ℝ) := Nat.cast_pos.mpr (hW n)
  obtain ⟨ε₁,hε₁,hError⟩ := hChart.exists_crossoverBulkMovingClippedReference_errors hδ hδ₁ hτ hεU
    a a₀ ha hA hBulk l W hl hW hWide hRatio d d₀ hd hDt hD₀ ζ hζ Z hZ b hb₀ hb hK
  obtain ⟨ε₂,hε₂,Kp,hKp,hPositive⟩ := exists_lintegral_crossoverBulkClippedPositiveSource_pow_le
    (H:=τ+1) hδ hδ₁ k 4
  obtain ⟨e₁,he₁,he₁U,K₁,hK₁,hAng₁⟩ := hChart.exists_eventually_bulkHardSourceAbsoluteExponentMoment_movingOffsets
    hδ hδ₁ hτ a a₀ ha hA hBulk l hl (fun n ↦ (W n:ℝ)) hWr hWide hRatio
    d hDt hV₀ (.of_forall hDn) 4 (by decide) ζ hζ Z hZ hεU
  obtain ⟨e₂,he₂,he₂U,K₂,hK₂,hAng₂⟩ := hChart.exists_eventually_bulkHardSourceAbsoluteExponentMoment
    hδ hδ₁ hτ a a₀ ha hA hBulk l hl (fun n ↦ (W n:ℝ)) hWr hWide hRatio
    d₀ hD₀ 4 (by decide) ζ hζ Z hZ hεU
  let e := min e₁ e₂
  have he : 0<e := lt_min he₁ he₂
  have heU : e≤εU := (min_le_left _ _).trans he₁U
  refine ⟨min ε₁ ε₂,lt_min hε₁ hε₂,?_⟩
  intro ε hε hε' κ μ R U P hR hU hP hMass ρ ΩCut OAll U₀ Pexp BndAll
  let : ∀ n,SFinite (κ n) := fun _ ↦ Measure.withDensity.instSFinite
  let S (n : ℕ) : Set Y[l n] := crossoverRetainedAngularChart e
  have hS n : MeasurableSet (S n) := measurableSet_crossoverRetainedAngularChart e
  let M₀ := R*(U*P)
  have hM₀ : M₀≠⊤ := ENNReal.mul_ne_top hR (ENNReal.mul_ne_top hU hP)
  have hMass₀ : ∀ᶠ n in atTop,ρ n univ≤M₀ := by
    filter_upwards [hMass] with n hn
    change ((μ n).prod ((ν n).prod (κ n))) univ≤_
    rw [← univ_prod_univ,Measure.prod_prod,← univ_prod_univ,Measure.prod_prod]
    exact mul_le_mul' hn.1 (mul_le_mul' hn.2.1 hn.2.2)
  have hSupp n : ∀ᵐ v ∂ν n,v∈crossoverRetainedAngularChart εU := by
    let S₀ : Set Y[l n] := crossoverRetainedAngularChart εU
    have hS₀ : MeasurableSet S₀ := measurableSet_crossoverRetainedAngularChart εU
    rw [ae_iff]
    change ((ν₀ n).withDensity (crossoverBulkHardAngularLikelihood εU (t n) (W n) (q n) ζ (Z n))) S₀ᶜ=0
    rw [withDensity_apply _ hS₀.compl]
    refine setLIntegral_eq_zero hS₀.compl (fun y hy ↦ ?_)
    unfold crossoverBulkHardAngularLikelihood
    rw [indicator_of_notMem (show y∉crossoverRetainedAngularChart εU from hy),ENNReal.ofReal_zero]
    rfl
  have hOn : ∀ᶠ n in atTop,∀ (u : G),∀ᵐ v ∂ρ n,v∈ΩCut n u → v.2.1∈S n := by
    filter_upwards [eventually_crossoverBulkRetained_heatSteps_lt l (sub_nonneg.mpr hδ₁)
      (sub_lt_self _ hδ) he q hq ζ Z hChart b hb] with n hn u
    have hPr : ∀ᵐ v : E[l n] ∂ρ n,v.2.1∈crossoverRetainedAngularChart εU :=
      (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd).ae (hSupp n)
    exact hPr.mono fun v hv hc ↦ hn u v hc hv
  have hO n (u : G) d : Measurable (OAll n u d) :=
    Complex.continuous_exp.measurable.comp ((measurable_crossoverSchurShiftedRadialExponent
      (a n) d (W n)).comp (measurable_pi_iff.mpr fun i ↦ measurable_const.mul
        ((measurable_ginibreGroupIntervalProduct _ 0 i.val).comp
          (measurable_crossoverCompactDecodedChartIncrements.comp (hZ n)))))
  have hPexp n T (hT : T.trace=0) : Measurable (Pexp n T) :=
    Complex.continuous_ofReal.measurable.comp (((measurable_crossoverSourcePositiveShiftedExponent
      (W n) (a n) T hT).comp (x n).measurable).exp)
  let M₁ := R*((U+(K₁+K₂))*(P+Kp))
  have hM₁ : M₁≠⊤ := by unfold M₁; finiteness
  have hPairAll : ∀ᶠ n in atTop,∀ (u : G) (T T₀ : M),T.trace=0 → T₀.trace=0 →
      (∫⁻ v in ΩCut n u,ENNReal.ofReal (BndAll n u (d n) T v)^4 ∂ρ n)≤M₁ ∧
      (∫⁻ v in ΩCut n u,ENNReal.ofReal (BndAll n u d₀ T₀ v)^4 ∂ρ n)≤M₁ := by
    filter_upwards [hMass,hOn,hAng₁ e he (min_le_left _ _),hAng₂ e he (min_le_right _ _),
      hRatio.eventually_le_const (lt_add_one τ)] with n hm ho hU₁ hU₂ ht u T T₀ hTt hT₀
    let O n d := OAll n u d
    let Cut n := ΩCut n u
    let Bnd n d T := BndAll n u d T
    have hRef : ((ν₀ n).withDensity (crossoverBulkHardAngularLikelihood e (t n) (W n) (q n) ζ (Z n))) =
        (ν n).restrict (S n) :=
      withDensity_crossoverBulkHardAngularLikelihood_eq_restrict heU _ _ _ ζ (Z n) (ν₀ n)
    have hBound n₀ (d : F→ℂ) (T : M) (hT : T.trace=0)
        (hOd : (∫⁻ y in S n₀,‖O n₀ d y‖ₑ^4 ∂ν n₀)≤K₁+K₂)
        (hR₀ : (μ n₀) univ≤R) (hU₀ : (ν n₀) univ≤U) (hP₀ : (κ n₀) univ≤P)
        (hS₀ : ∀ᵐ v ∂ρ n₀,v∈Cut n₀ → v.2.1∈S n₀)
        (hHt : (l n₀+1:ℝ)/W n₀≤τ+1) :
        (∫⁻ v in Cut n₀,ENNReal.ofReal (Bnd n₀ d T v)^4 ∂ρ n₀)≤M₁ := by
      have hPT : (∫⁻ v,‖Pexp n₀ T v‖ₑ^4 ∂κ n₀)≤Kp := by
        simp_rw [Pexp,← ofReal_norm,Complex.norm_real,Real.norm_of_nonneg (Real.exp_nonneg _),
          ← ENNReal.ofReal_pow (Real.exp_nonneg _)]
        exact hPositive (hSize n₀) (hW n₀) hHt (hq n₀).2 hε (hε'.trans (min_le_right _ _)) T hT (hK n₀)
      let : IsFiniteMeasure (μ n₀) := ⟨hR₀.trans_lt (lt_top_iff_ne_top.mpr hR)⟩
      exact lintegral_crossoverRetainedSourcePair_fourth_le (μ n₀) (ν n₀) (κ n₀) (Cut n₀)
        (S n₀) hS₀ (O n₀ d) (Pexp n₀ T) (hO n₀ u d) (hPexp n₀ T hT) hR₀
        ((Measure.restrict_le_self univ).trans hU₀) hP₀ hOd hPT
    let E n (d : F→ℂ) (y : Y[l n]) :=
      crossoverSchurShiftedRadialExponent (a n) d (W n)
        (fun i : J[l n] ↦ u*ginibreGroupIntervalProduct (γ n y) 0 i.val)
    have hLe (d : F→ℂ) : (∫⁻ y in S n,‖O n d y‖ₑ^4 ∂ν n)≤
        ∫⁻ y in S n,ENNReal.ofReal (Real.exp ((4:ℝ)*‖E n d y‖)) ∂ν n := by
      refine lintegral_mono fun y ↦ ?_
      rw [← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _),
        show (4:ℝ)=((4:ℕ):ℝ) by norm_num,Real.exp_nat_mul]
      exact ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ (norm_nonneg _) (Complex.norm_exp_le_exp_norm (E n d y)) 4)
    have hA1 : (∫⁻ y in S n,‖O n (d n) y‖ₑ^4 ∂ν n)≤K₁ := (hLe _).trans (by rw [← hRef]; exact hU₁ u)
    have hA2 : (∫⁻ y in S n,‖O n d₀ y‖ₑ^4 ∂ν n)≤K₂ := (hLe _).trans (by rw [← hRef]; exact hU₂ u)
    exact ⟨hBound n (d n) T hTt (hA1.trans le_self_add) hm.1 hm.2.1 hm.2.2 (ho u) ht,
      hBound n d₀ T₀ hT₀ (hA2.trans le_add_self) hm.1 hm.2.1 hm.2.2 (ho u) ht⟩
  refine ⟨M₁,hM₁,hPairAll,?_⟩
  intro u A hMA K hK' hSq Cut hCut T T₀ hT hTt hT₀ f hf z mark diff
  let O n d := OAll n u d
  let Bnd n d T := BndAll n u d T
  have hPair := hPairAll.mono fun n hn ↦ hn u (T n) T₀ (hTt n) hT₀
  have hMass' : ∀ᶠ n in atTop,(μ n) univ*(ν n) univ≤R*U ∧ (μ n) univ*(κ n) univ≤R*P :=
    hMass.mono fun _ hn ↦ ⟨mul_le_mul' hn.1 hn.2.1,mul_le_mul' hn.1 hn.2.2⟩
  obtain ⟨hErrU,hErrP⟩ := hError ε hε (hε'.trans (min_le_left _ _)) μ
    (ENNReal.mul_ne_top hR hU) (ENNReal.mul_ne_top hR hP) hMass' u
  have hPE : ∀ᶠ n in atTop,(∫⁻ v in Cut n,ENNReal.ofReal
      (Real.exp (U₀ n T₀ v.2.2)) ∂ρ n)≤M₁ := by
    filter_upwards [hPair] with n hn
    refine (lintegral_mono fun v ↦ ?_).trans hn.2
    rw [← ENNReal.ofReal_pow (by unfold BndAll; positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hBd : 1≤Bnd n d₀ T₀ v := by
      unfold Bnd
      exact (one_mul (1:ℝ)).symm.trans_le
        (mul_le_mul (le_max_left _ _) (le_max_left _ _) zero_le_one (by positivity))
    have hS : Real.exp (U₀ n T₀ v.2.2)≤Bnd n d₀ T₀ v := by
      change Real.exp (U₀ n T₀ v.2.2)≤max 1 ‖O n d₀ v.2.1‖*max 1 ‖(Real.exp (U₀ n T₀ v.2.2):ℂ)‖
      rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact (le_max_right _ _).trans (le_mul_of_one_le_left (by positivity) (le_max_left _ _))
    exact hS.trans (le_self_pow₀ hBd (by decide))
  have hE₀ := tendsto_measure_crossoverMovingMark_exp_real_sub ρ Cut hCut
    (fun n (v : E[l n]) ↦ U₀ n (T n) v.2.2) (fun n v ↦ U₀ n T₀ v.2.2)
    (fun n ↦ (measurable_crossoverSourcePositiveShiftedExponent _ _ _ hT₀).comp
      ((x n).measurable.comp (measurable_snd.comp measurable_snd))) hM₁ hPE
    (hErrP T T₀ hT hTt hT₀)
  obtain ⟨_,_,hSpec⟩ := eventually_crossoverBulkMicroscopicSource_bounds_movingOffsets
    l W hW hWide hδ hδ₁ hτ hRatio a hBulk d hV₀ (.of_forall hDn)
  obtain ⟨_,_,hSpec₀⟩ := eventually_crossoverBulkMicroscopicSource_bounds
    l W hW hWide hδ hδ₁ hτ hRatio a hBulk d₀
  have hZ₁ e (he : 0<e) : ∀ᶠ n in atTop,∀ i,‖z n (d n) i‖≤1 ∧ ‖z n (d n) i-a n‖≤e :=
    (hSpec e he).mono fun n hn i ↦
      ⟨(hn.2.2.2 i).1,(hn.2.2.2 i).2.trans hn.2.1⟩
  have hZ₀ e (he : 0<e) : ∀ᶠ n in atTop,∀ i,‖z n d₀ i‖≤1 ∧ ‖z n d₀ i-a n‖≤e :=
    (hSpec₀ e he).mono fun n hn i ↦
      ⟨(hn.2.2.2 i).1,(hn.2.2.2 i).2.trans hn.2.1⟩
  have hTube s (hs : 0<s) := exists_crossoverBulkPositiveClipped_physicalFrameHeight_tube
    k q (sq_nonneg ‖a₀‖) hδ hδ₁ (fun n ↦ (hq n).1) (fun n ↦ (hq n).2) (ha.norm.pow 2)
    l W hl hW hWide hτ hRatio hK ε hs
  have hResult := eventually_integrable_and_tendsto_integral_crossoverBulkMovingRawSection l hl hSize a hδ hτ
    hBulk (fun n ↦ (W n:ℝ)) hWr hWide hRatio d d₀ hd hDt hD₀ hV₀ hDn T T₀ hT hTt hT₀
    u Z hZ b hb₀ hb μ ν κ (C:=(R*U).toReal) ENNReal.toReal_nonneg
    (by simpa only [ENNReal.ofReal_toReal (ENNReal.mul_ne_top hR hU)] using hMass'.mono fun _ h ↦ h.1)
    hTube A hMA f hf hCut hZ₁ hZ₀ hErrU hE₀ hM₀ hK' hM₁ hMass₀ hSq hPair
  have hNear₁ := eventually_crossoverBulkRetainedRadialCorrection_near_one_all_anchors_movingOffsets
    l hl hSize a hδ hBulk d hDt hV₀ (fun n ↦ by simpa only [l2_opNorm_diagonal] using hDn n)
    (fun n ↦ (W n:ℝ)) hWr hRatio Z b hb₀ hb zero_lt_one
  have hNear₀ := eventually_crossoverBulkRetainedRadialCorrection_near_one_all_anchors
    l hl hSize a hδ hBulk d₀ hD₀ (fun n ↦ (W n:ℝ)) hWr hRatio Z b hb₀ hb zero_lt_one
  have clip_eq (z : ℂ) (hz : ‖z-1‖<1) : crossoverComplexClip 2 (by norm_num) z=z := by
    apply crossoverComplexClip_eq_self_of_norm_le _
    have h := norm_add_le (z-1) (1:ℂ)
    rw [sub_add_cancel,norm_one] at h
    linarith only [h,hz]
  let markC n d T (v : E[l n]) :=
    let y := ginibreClosedHeightReadout u (γ n v.2.1)
    let G₀ := crossoverBulkPhysicalShiftedRadialDeterminant (fun _ : Y[l n] ↦ u) (Z n) (a n)
    let Q := crossoverComplexClip 2 (by norm_num) (G₀ (z n d) v/G₀ (fun _ ↦ a n) v)
    Q*f (crossoverBulkPhysicalBorderDeterminant (a n) (z n d) (x n v.2.2) y v.1
      (W n) (diagonal d) T)*(O n d v.2.1*Pexp n T v.2.2)
  let diffC n v := A n v*(markC n (d n) (T n) v-markC n d₀ T₀ v)
  change (∀ᶠ n in atTop,IntegrableOn (diffC n) (Cut n) (ρ n)) ∧
    Tendsto (fun n ↦ ∫ v in Cut n,diffC n v ∂ρ n) atTop (𝓝 0) at hResult
  have hEq : ∀ᶠ n in atTop,∀ᵐ v ∂(ρ n).restrict (Cut n),diffC n v = diff n v := by
    filter_upwards [hNear₁,hNear₀] with n h₁ h₀
    filter_upwards [ae_restrict_mem (hCut n)] with v hv
    simp only [diffC,markC,diff,mark,z,crossoverMicroscopicTestPoint]
    rw [clip_eq _ (h₁ u v hv).2.2,clip_eq _ (h₀ u v hv).2.2]
  exact ⟨(hResult.1.and hEq).mono fun n hn ↦ hn.1.congr hn.2,
    hResult.2.congr' (hEq.mono fun n hn ↦ integral_congr_ae hn)⟩

end NHBandPoisson
