module

public import NHBandPoisson.CrossoverBulkClippingSupport
public import NHBandPoisson.CrossoverBulkClippingBorderCap
public import NHBandPoisson.CrossoverBulkClippingErrorScales
public import NHBandPoisson.CrossoverBulkCompactHeatSchedule

/-! Uniform approximation of the unbounded retained Schur integral
by the bounded tests used in the Haar convergence theorem. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ENNReal Topology ComplexOrder Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "G" => ComplexUnitary F
local notation "J[" l "]" => Fin (l+1)
local notation "T" => FlagLowerEntry (k+1)→ℂ
local notation "Y[" l "]" => J[l]→G
local notation "R[" l "]" => J[l]→M
local notation "V[" l "]" => J[l]×(F×F)→ℝ
local notation "C[" l "]" => Fin l→HermitianMatrixCoordinates (k+1)
local notation "E[" l "]" => R[l]×(Y[l]×C[l])

set_option maxHeartbeats 950000 in
theorem exists_eventually_crossoverBulkRawSchurMark_clipping_error_le_movingOffsets
    {δ τ εU ρ eH eS ε : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hτ : 0<τ)
    (hρ : 0<ρ) (heH : 0<eH) (heHU : eH≤εU) (heHS : eH≤eS)
    (l W : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hL : ∀ n,3≤l n+1)
    (hW : ∀ n,0<W n) (hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    (a : ℕ→ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀)) (hA : δ≤1-‖a₀‖^2)
    (hBulk : ∀ n,δ≤1-‖a n‖^2) (d : ℕ→F→ℂ) (hd : ∀ n,(diagonal (d n)).trace=0)
    {V₀ : ℝ} (hV₀ : 0≤V₀) (hD : ∀ n,‖d n‖≤V₀)
    (ζ : G→M) (Z : ∀ n,Y[l n]→V[l n]) (hZ : ∀ n,Measurable (Z n))
    (hChart : CrossoverBulkCompactChartData (k+1) l (fun n ↦ ‖a n‖^2) εU ζ Z)
    (b : ℕ→ℝ) (hb₀ : ∀ n,0≤b n) (hb : Tendsto b atTop (𝓝 0)) :
    let H := complexUnitaryHaar F
    let q n := ‖a n‖^2
    let t n := crossoverBulkCompactHeatStep (W n) (q n)
    let μ n := Measure.pi (fun _ : J[l n] ↦ ginibreScaledWishartLaw (W n:ℝ) (W n) (k+1))
    let ν n := ginibreSpectralHeatBridge (k+1) (t n) (l n)
    let w n := crossoverBulkHardAngularLikelihood εU (t n) (W n) (q n) ζ (Z n)
    let ν' n := (ν n).withDensity (w n)
    let R n := (μ n).restrict (ginibreScalarWishartTube ρ)
    let U n := (ν' n).restrict (crossoverRetainedAngularChart eH)
    ∀ (hK : ∀ n,(ginibreCyclicComplexRowCovariance (l n) (q n) (W n:ℝ)).PosDef),
    let κ n := (ginibreFrameHierarchicalLaw (l n) (q n) (W n:ℝ) (hK n) (k+1)).withDensity
      (crossoverBulkPositiveClippedReferenceDensity ε (q n) (W n:ℝ))
    let g n (x : R[l n]) := ENNReal.ofReal (Real.exp (crossoverBulkShiftedScalarFirstTrace (a n) x).re)
    let N n := H.prod (((μ n).withDensity (g n)).prod ((ν' n).prod (κ n)))
    let P n := H.prod ((R n).prod ((U n).prod (κ n)))
    let x n := (ginibreFrameQuadraticReadoutEquiv (k+1) (l n)).symm
    let γ (n : ℕ) (y : Y[l n]) := crossoverCompactDecodedChartIncrements (Z n y)
    let z (n : ℕ) (i : F) := a n+(((Real.sqrt ((l n+1:ℝ)*W n))⁻¹:ℝ):ℂ)*d n i
    let A (n : ℕ) : Set Y[l n] := {y | (∀ i,ginibreAngularStepEnergy (y i)<eS) ∧ ginibreOrderedFinProduct y=1}
    let UA n (u : G) := (A n).indicator (fun y ↦ Complex.exp (crossoverSchurShiftedRadialExponent (a n) (d n) (W n)
      (fun i : J[l n] ↦ u*ginibreGroupIntervalProduct (γ n y) 0 i.val)))
    let tail n (r : ℝ) (p : G×E[l n]) := ginibreCanonicalSchurEnergyTail (a n) (z n) (W n:ℝ)
      r (x n p.2.2.2) p.2.1 (ginibreClosedHeightReadout p.1 (γ n p.2.2.1))
    let mark (n : ℕ) (f : ℂ→ℂ) (s : T) (p : G×E[l n]) :=
      crossoverBulkRawSchurMark (Z n) (b n) (W n) (a n) (d n) (schurFlagUpperOfSpectral (d n) s) f p
    (∀ n,MeasurableSet (crossoverBulkRetainedNormalizedChart (fun _ : Y[l n] ↦ (1:G)) (Z n) (b n))) →
    ∀ {Kmass Kpos Kα Ktail : ℝ≥0∞}, Kmass≠⊤ → Kpos≠⊤ → Kα≠⊤ → Ktail≠⊤ →
      (∀ᶠ n in atTop,(ν' n) univ≤Kmass) →
      (∀ᶠ n in atTop,(κ n) univ≤Kpos ∧
        ∀ r : ℝ,(∫⁻ p,(tail n r p)^4 ∂P n)≤ENNReal.ofReal (Real.exp (-r))*Ktail) →
      (∀ᶠ n in atTop,∀ u : G,(∫⁻ y,‖UA n u y‖ₑ^4 ∂ν' n)≤Kα) →
      ∀ e>0,∃ sMin≥(0:ℝ),∀ s₀≥sMin,∃ RMin>0,∀ R₀≥RMin,∀ hR : 0<R₀,
        ∀ᶠ n in atTop,(∫⁻ p : T×(G×E[l n]),
          ‖mark n id p.1 p.2-(Metric.closedBall (0:T) s₀).indicator
            (fun s ↦ mark n (crossoverComplexClip R₀ hR) s p.2) p.1‖ₑ
            ∂(crossoverMicroscopicStrictSchurMeasure k).prod (N n))≤ENNReal.ofReal e := by
  intro H q t μ ν w ν' R U hCov κ g N P x γ z A UA tail mark hCut Kmass Kpos Kα Ktail
    hKm hKp hKα hKt hMass hTail hAngular e he
  have hW₀ n : 0<(W n:ℝ) := Nat.cast_pos.mpr (hW n)
  have hq n : q n∈Icc (0:ℝ) (1-δ) := ⟨sq_nonneg _,by unfold q; linarith only [hBulk n]⟩
  have ht n : 0<t n := crossoverBulkCompactHeatStep_pos (hW₀ n) ((hq n).2.trans_lt (sub_lt_self _ hδ))
  let : ∀ n,IsProbabilityMeasure (ginibreSpectralHeatBridge (k+1) (t n) (l n)) :=
    fun n ↦ isProbabilityMeasure_ginibreSpectralHeatBridge _ (ht n) _
  let : ∀ n,IsProbabilityMeasure (ginibreScaledWishartLaw (W n:ℝ) (W n) (k+1)) :=
    fun n ↦ isProbabilityMeasure_ginibreScaledWishartLaw_self _ _
  let : ∀ n,IsProbabilityMeasure (μ n) := fun _ ↦ inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  let : ∀ n,IsProbabilityMeasure (ginibreFrameHierarchicalLaw (l n) (q n) (W n:ℝ) (hCov n) (k+1)) :=
    fun _ ↦ isProbabilityMeasure_ginibreFrameHierarchicalLaw _ _ (hCov _) _
  let : ∀ n,SFinite (κ n) := fun _ ↦ Measure.withDensity.instSFinite
  let : ∀ n,SFinite (ν' n) := fun _ ↦ Measure.withDensity.instSFinite
  let : IsProbabilityMeasure H := inferInstanceAs (IsProbabilityMeasure (complexUnitaryHaar F))
  have hS := eventually_crossoverBulkRawSchurMark_clipping_support_movingOffsets hδ hδ₁ hρ heH heHU heHS
    l W hl hL hW hRatio a hBulk d hd hV₀ hD t ht ζ Z hChart b hb₀ hb κ
  have hAmeas n : MeasurableSet (A n) :=
    (measurableSet_crossoverRetainedAngularChart eS).inter
      ((measurable_ginibreOrderedFinProduct (l n+1)) (measurableSet_singleton 1))
  let K := Kpos*Kα
  let M₀ := Kmass*Kpos
  have hK : K≠⊤ := ENNReal.mul_ne_top hKp hKα
  have hM : M₀≠⊤ := ENNReal.mul_ne_top hKm hKp
  obtain ⟨e₀,r,he₀,hr,hSmall⟩ := exists_crossoverBulkClippingErrorScales hK hKt hM he
  let eP := e₀/(Kmass.toReal+1)
  have heP : 0<eP := by unfold eP; positivity
  obtain ⟨B,hB,hHeight⟩ := exists_crossoverBulkPositiveClipped_physicalFrameHeight_tube
    k q (sq_nonneg ‖a₀‖) hδ hδ₁ (fun n ↦ (hq n).1) (fun n ↦ (hq n).2) (ha.norm.pow 2)
      l W hl hW hWide hτ hRatio hCov ε heP
  let sMin := B*Real.sqrt r
  have hsMin : 0≤sMin := mul_nonneg hB.le (Real.sqrt_nonneg _)
  refine ⟨sMin,hsMin,?_⟩
  intro s₀ hs₀
  have hs₀' : 0≤s₀ := hsMin.trans hs₀
  have hrS : r≤(s₀/B)^2 := by
    rw [← Real.sq_sqrt hr.le]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) ((le_div_iff₀ hB).mpr (by simpa only [mul_comm] using hs₀)) _
  obtain ⟨_,_,hSource⟩ := eventually_crossoverBulkMicroscopicSource_bounds_movingOffsets
    l W hW hWide hδ hδ₁ hτ hRatio a hBulk d hV₀ (.of_forall hD)
  have hZ' : ∀ ρ>0,∀ᶠ n in atTop,∀ i,‖z n i‖≤1 ∧ ‖z n i-a n‖≤ρ := fun ρ hρ ↦
    (hSource ρ hρ).mono fun n hn i ↦ ⟨(hn.2.2.2 i).1,(hn.2.2.2 i).2.trans hn.2.1⟩
  obtain ⟨RMin,hRMin,hCap⟩ := exists_eventually_crossoverBulkRawClippingBorderCap_movingOffsets
    hδ hτ hB l (.of_forall hL) a hBulk d hV₀ hD (fun n ↦ (W n:ℝ)) hW₀ hRatio Z b hb₀ hb hs₀' hrS hZ'
  refine ⟨RMin,hRMin,?_⟩
  intro R₀ hR₀ hR
  filter_upwards [hS,hMass,hTail,hAngular,hHeight,hCap] with n hSn hm ht₁ hAng hHn hCn
  have hRad : R n univ≤1 := (Measure.restrict_le_self univ).trans_eq (measure_univ : μ n univ=1)
  have hUm : U n univ≤Kmass := (Measure.restrict_le_self univ).trans hm
  have hPm' : P n univ≤M₀ := by
    change (H.prod ((R n).prod ((U n).prod (κ n)))) univ≤_
    rw [← Set.univ_prod_univ,Measure.prod_prod,measure_univ,one_mul,
      ← Set.univ_prod_univ,Measure.prod_prod,← Set.univ_prod_univ,Measure.prod_prod]
    exact ((mul_le_mul' hRad (mul_le_mul' hUm ht₁.1))).trans_eq (one_mul _)
  have hBad : P n ((fun p : G×E[l n] ↦ x n p.2.2.2) ⁻¹' crossoverPhysicalFrameHeightExit B)≤ENNReal.ofReal e₀ := by
    have hEq : P n ((fun p : G×E[l n] ↦ x n p.2.2.2) ⁻¹' crossoverPhysicalFrameHeightExit B)=
        R n univ*(U n univ*κ n ((x n) ⁻¹' crossoverPhysicalFrameHeightExit B)) :=
      crossoverBulkHardReference_heightExit_measure H (R n) (U n) (κ n) B
    rw [hEq]
    refine ((mul_le_mul' hRad (mul_le_mul' hUm hHn))).trans ?_
    rw [one_mul,← ENNReal.ofReal_toReal hKm,← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    apply ENNReal.ofReal_le_ofReal
    unfold eP
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith only [ENNReal.toReal_nonneg (a:=Kmass),he₀]
  let D (p : G×Y[l n]) := ‖UA n p.1 p.2‖ₑ
  have hD : Measurable D := ((Complex.continuous_exp.measurable.comp
    (measurable_crossoverSchurShiftedRadialExponent_joint_anchor (γ n)
      (measurable_crossoverCompactDecodedChartIncrements.comp (hZ n)) (a n) (d n) (W n))).indicator
    (measurable_snd (hAmeas n))).enorm
  let f (p : G×E[l n]) := D (p.1,p.2.2.1)
  have hf : Measurable f := hD.comp (measurable_fst.prodMk
    (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  have hF₄ : (∫⁻ p,(f p)^4 ∂P n)≤K := by
    have ht := lintegral_prod_of_angular_moment_bound H (R n) (U n) (κ n)
      (hD.pow_const 4) (K:=Kα) (fun u ↦ (lintegral_mono' Measure.restrict_le_self le_rfl).trans (hAng u))
    exact ht.trans ((mul_le_mul' hRad (mul_le_mul' ht₁.1 le_rfl)).trans_eq (one_mul _))
  have hf₂ := lintegral_pow_two_le_of_fourth (P n) hf hF₄ hPm'
  have hTm : Measurable (tail n r) := by
    let ins (p : G×E[l n]) : (GinibreHermitianComponent (k+1)→RingIncrements (l n+1))×R[l n]×Y[l n] :=
      (x n p.2.2.2,p.2.1,ginibreClosedHeightReadout p.1 (γ n p.2.2.1))
    have hx : Measurable (fun p : G×E[l n] ↦ x n p.2.2.2) := (x n).measurable.comp
      (measurable_snd.comp (measurable_snd.comp measurable_snd))
    have hU : Measurable (γ n) := measurable_crossoverCompactDecodedChartIncrements.comp (hZ n)
    have hy : Measurable (fun p : G×E[l n] ↦ ginibreClosedHeightReadout p.1 (γ n p.2.2.1)) :=
      (measurable_ginibreClosedHeightReadout (l n)).comp (measurable_fst.prodMk
       (hU.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))))
    have hi : Measurable ins := hx.prodMk ((measurable_fst.comp measurable_snd).prodMk hy)
    let fn (p : (GinibreHermitianComponent (k+1)→RingIncrements (l n+1))×R[l n]×Y[l n]) :=
      ginibreCanonicalSchurEnergyTail (a n) (z n) (W n:ℝ) r p.1 p.2.1 p.2.2
    have hfn : Measurable fn := measurable_ginibreCanonicalSchurEnergyTail (k:=k) (l:=l n) (a n) (z n) (W n:ℝ) r
    change Measurable (fn ∘ ins)
    exact hfn.comp hi
  have ht₂ := lintegral_pow_two_le_of_fourth (P n) hTm (ht₁.2 r) hPm'
  have ht₄ : (∫⁻ p,(tail n 0 p)^4 ∂P n)≤Ktail := by simpa using ht₁.2 0
  have hCmp := lintegral_crossoverBulkRawSchurMark_clipping_error_le_of_moments (Z n) (hZ n)
    (b n) (hW₀ n) (hL n) (a n) (by linarith only [hBulk n,hδ]) (d n) (hd n) (μ n) (ν' n) (κ n)
    (hAmeas n) (hCut n) r s₀ hR B hSn.1 (hSn.2.mono fun _ hp hs ↦ ⟨hp.1,hp.2.1,(hp.2.2 hs).1,(hp.2.2 hs).2⟩)
      (.of_forall fun p hp hb s hS ↦
        let h := hCn p.1 p.2 hp hb s hS
        ⟨h.1,h.2.trans hR₀⟩)
      _ _ _ _ hf₂ ht₂ hF₄ ht₄
  exact hCmp.trans ((add_le_add le_rfl (mul_le_mul' le_rfl
    (ENNReal.rpow_le_rpow hBad (by norm_num)))).trans hSmall)

set_option maxHeartbeats 950000 in
theorem exists_eventually_crossoverBulkRawSchurMark_clipping_error_le
    {δ τ εU ρ eH eS ε : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hτ : 0<τ)
    (hρ : 0<ρ) (heH : 0<eH) (heHU : eH≤εU) (heHS : eH≤eS)
    (l W : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hL : ∀ n,3≤l n+1)
    (hW : ∀ n,0<W n) (hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    (a : ℕ→ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀)) (hA : δ≤1-‖a₀‖^2)
    (hBulk : ∀ n,δ≤1-‖a n‖^2) (d : F→ℂ) (hd : (diagonal d).trace=0)
    (ζ : G→M) (Z : ∀ n,Y[l n]→V[l n]) (hZ : ∀ n,Measurable (Z n))
    (hChart : CrossoverBulkCompactChartData (k+1) l (fun n ↦ ‖a n‖^2) εU ζ Z)
    (b : ℕ→ℝ) (hb₀ : ∀ n,0≤b n) (hb : Tendsto b atTop (𝓝 0)) :
    let H := complexUnitaryHaar F
    let q n := ‖a n‖^2
    let t n := crossoverBulkCompactHeatStep (W n) (q n)
    let μ n := Measure.pi (fun _ : J[l n] ↦ ginibreScaledWishartLaw (W n:ℝ) (W n) (k+1))
    let ν n := ginibreSpectralHeatBridge (k+1) (t n) (l n)
    let w n := crossoverBulkHardAngularLikelihood εU (t n) (W n) (q n) ζ (Z n)
    let ν' n := (ν n).withDensity (w n)
    let R n := (μ n).restrict (ginibreScalarWishartTube ρ)
    let U n := (ν' n).restrict (crossoverRetainedAngularChart eH)
    ∀ (hK : ∀ n,(ginibreCyclicComplexRowCovariance (l n) (q n) (W n:ℝ)).PosDef),
    let κ n := (ginibreFrameHierarchicalLaw (l n) (q n) (W n:ℝ) (hK n) (k+1)).withDensity
      (crossoverBulkPositiveClippedReferenceDensity ε (q n) (W n:ℝ))
    let g n (x : R[l n]) := ENNReal.ofReal (Real.exp (crossoverBulkShiftedScalarFirstTrace (a n) x).re)
    let N n := H.prod (((μ n).withDensity (g n)).prod ((ν' n).prod (κ n)))
    let P n := H.prod ((R n).prod ((U n).prod (κ n)))
    let x n := (ginibreFrameQuadraticReadoutEquiv (k+1) (l n)).symm
    let γ (n : ℕ) (y : Y[l n]) := crossoverCompactDecodedChartIncrements (Z n y)
    let z (n : ℕ) (i : F) := a n+(((Real.sqrt ((l n+1:ℝ)*W n))⁻¹:ℝ):ℂ)*d i
    let A (n : ℕ) : Set Y[l n] := {y | (∀ i,ginibreAngularStepEnergy (y i)<eS) ∧ ginibreOrderedFinProduct y=1}
    let UA n (u : G) := (A n).indicator (fun y ↦ Complex.exp (crossoverSchurShiftedRadialExponent (a n) d (W n)
      (fun i : J[l n] ↦ u*ginibreGroupIntervalProduct (γ n y) 0 i.val)))
    let tail n (r : ℝ) (p : G×E[l n]) := ginibreCanonicalSchurEnergyTail (a n) (z n) (W n:ℝ)
      r (x n p.2.2.2) p.2.1 (ginibreClosedHeightReadout p.1 (γ n p.2.2.1))
    let mark (n : ℕ) (f : ℂ→ℂ) (s : T) (p : G×E[l n]) :=
      crossoverBulkRawSchurMark (Z n) (b n) (W n) (a n) d (schurFlagUpperOfSpectral d s) f p
    (∀ n,MeasurableSet (crossoverBulkRetainedNormalizedChart (fun _ : Y[l n] ↦ (1:G)) (Z n) (b n))) →
    ∀ {Kmass Kpos Kα Ktail : ℝ≥0∞}, Kmass≠⊤ → Kpos≠⊤ → Kα≠⊤ → Ktail≠⊤ →
      (∀ᶠ n in atTop,(ν' n) univ≤Kmass) →
      (∀ᶠ n in atTop,(κ n) univ≤Kpos ∧
        ∀ r : ℝ,(∫⁻ p,(tail n r p)^4 ∂P n)≤ENNReal.ofReal (Real.exp (-r))*Ktail) →
      (∀ᶠ n in atTop,∀ u : G,(∫⁻ y,‖UA n u y‖ₑ^4 ∂ν' n)≤Kα) →
      ∀ e>0,∃ sMin≥(0:ℝ),∀ s₀≥sMin,∃ RMin>0,∀ R₀≥RMin,∀ hR : 0<R₀,
        ∀ᶠ n in atTop,(∫⁻ p : T×(G×E[l n]),
          ‖mark n id p.1 p.2-(Metric.closedBall (0:T) s₀).indicator
            (fun s ↦ mark n (crossoverComplexClip R₀ hR) s p.2) p.1‖ₑ
            ∂(crossoverMicroscopicStrictSchurMeasure k).prod (N n))≤ENNReal.ofReal e :=
  exists_eventually_crossoverBulkRawSchurMark_clipping_error_le_movingOffsets hδ hδ₁ hτ hρ heH heHU heHS l W hl hL hW hWide hRatio a a₀ ha hA hBulk (fun _ ↦ d)
    (fun _ ↦ hd) (norm_nonneg _) (fun _ ↦ le_rfl) ζ Z hZ hChart b hb₀ hb

end NHBandPoisson
