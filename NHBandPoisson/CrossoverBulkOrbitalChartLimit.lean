module

public import NHBandPoisson.CrossoverBulkOrbitalCutoffError
public import NHBandPoisson.CrossoverBulkHardReferenceMoments
public import NHBandPoisson.CrossoverBulkRetainedOrbitalIntegral

/-! Convergence of the retained mark transfers to the canonical
orbital integral without the shrinking determinant chart. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Classical ENNReal Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "G" => ComplexUnitary F
local notation "J[" l "]" => Fin (l+1)
local notation "I" => FlagLowerEntry (k+1)→ℂ
local notation "Y[" l "]" => J[l]→G
local notation "R[" l "]" => J[l]→M
local notation "V[" l "]" => J[l]×(F×F)→ℝ
local notation "C[" l "]" => Fin l→HermitianMatrixCoordinates (k+1)
local notation "E[" l "]" => R[l]×(Y[l]×C[l])
local notation "X[" l "]" => GinibreHermitianComponent (k+1)→RingIncrements (l+1)

def crossoverBulkCanonicalOrbitalMark {l : ℕ}
    (Z : Y[l]→V[l]) (a : ℂ) (d : F→ℂ) (W : ℝ) (p : G×E[l]) : ℂ :=
  let γ := crossoverCompactDecodedChartIncrements (Z p.2.2.1)
  let Y := ginibreClosedHeightReadout p.1 γ
  let x := (ginibreFrameQuadraticReadoutEquiv (k+1) l).symm p.2.2.2
  let σ := (Real.sqrt ((l+1:ℝ)*W))⁻¹
  let z (i : F) := a+(σ:ℂ)*d i
  let v := compactPhaseCharacter 1 (ginibreCyclicOrdinaryAngularAction (finRotate (l+1)).symm W (‖a‖^2)
    (ginibreCyclicCoordinateMatrix (Z p.2.2.1))).im
  let A := Complex.exp (crossoverSchurShiftedRadialExponent a d W
    (fun i : J[l] ↦ p.1*ginibreGroupIntervalProduct γ 0 i.val))
  v*A*ginibreCanonicalShiftedSchurIntegral a z W x p.2.1 Y

set_option maxHeartbeats 1500000 in
theorem measurable_crossoverBulkCanonicalOrbitalMark {l : ℕ}
    (Z : Y[l]→V[l]) (hZ : Measurable Z) (a : ℂ) (d : F→ℂ) (W : ℝ) :
    Measurable (crossoverBulkCanonicalOrbitalMark Z a d W) := by
  let u (p : G×E[l]) := p.1
  let r (p : G×E[l]) := p.2.1
  let y (p : G×E[l]) := p.2.2.1
  let x (p : G×E[l]) := (ginibreFrameQuadraticReadoutEquiv (k+1) l).symm p.2.2.2
  let γ (p : Y[l]) := crossoverCompactDecodedChartIncrements (Z p)
  let Y (p : G×E[l]) := ginibreClosedHeightReadout (u p) (γ (y p))
  let z (i : F) := a+(((Real.sqrt ((l+1:ℝ)*W))⁻¹:ℝ):ℂ)*d i
  have hu : Measurable u := measurable_fst
  have hr : Measurable r := measurable_fst.comp measurable_snd
  have hy : Measurable y := measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hx : Measurable x := (ginibreFrameQuadraticReadoutEquiv (k+1) l).symm.measurable.comp
    (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hγ : Measurable γ := measurable_crossoverCompactDecodedChartIncrements.comp hZ
  have hY : Measurable Y := (measurable_ginibreClosedHeightReadout l).comp (hu.prodMk (hγ.comp hy))
  let Φ (p : X[l]×R[l]×Y[l]) := ginibreCanonicalShiftedSchurIntegral a z W p.1 p.2.1 p.2.2
  have hΦ : Measurable Φ := measurable_ginibreCanonicalShiftedSchurIntegral a z W
  let read (p : G×E[l]) : G×Y[l] := (u p,y p)
  have hRead : Measurable read := hu.prodMk hy
  let af (p : G×Y[l]) := crossoverSchurShiftedRadialExponent a d W
    (fun i : J[l] ↦ p.1*ginibreGroupIntervalProduct (γ p.2) 0 i.val)
  have haf : Measurable af := measurable_crossoverSchurShiftedRadialExponent_joint_anchor γ hγ a d W
  let A (p : G×E[l]) := Complex.exp (af (read p))
  have hA : Measurable A := Complex.continuous_exp.measurable.comp (haf.comp hRead)
  let φ (p : Y[l]) := (ginibreCyclicOrdinaryAngularAction (finRotate (l+1)).symm W (‖a‖^2)
    (ginibreCyclicCoordinateMatrix (Z p))).im
  have hφ : Measurable φ := Complex.measurable_im.comp
    ((measurable_ginibreCyclicOrdinaryAngularAction (finRotate (l+1)).symm W (‖a‖^2)).comp
      (measurable_crossoverCenterAngularChartMatrix hZ))
  let v (p : G×E[l]) := compactPhaseCharacter 1 (φ (y p))
  have hv : Measurable v := (measurable_compactPhaseCharacter 1).comp (hφ.comp hy)
  let ins (p : G×E[l]) : X[l]×R[l]×Y[l] := (x p,r p,Y p)
  have hi : Measurable ins := hx.prodMk (hr.prodMk hY)
  change Measurable (fun p ↦ (v p*A p)*(Φ ∘ ins) p)
  exact (hv.mul hA).mul (hΦ.comp hi)

set_option maxHeartbeats 7500000 in
theorem eventually_integrable_and_tendsto_crossoverBulkOrbital_of_retained_movingOffsets
    (l : ℕ→ℕ) (hL : ∀ n,3≤l n+1) (W : ℕ→ℝ) (hW : ∀ n,0<W n)
    (a : ℕ→ℂ) (ha : ∀ n,‖a n‖^2<1) (d : ℕ→F→ℂ) (hd : ∀ n,(diagonal (d n)).trace=0)
    (Z : ∀ n,Y[l n]→V[l n]) (hZ : ∀ n,Measurable (Z n)) (b : ℕ→ℝ)
    (μ : ∀ n,Measure R[l n]) (ν : ∀ n,Measure Y[l n]) (κ : ∀ n,Measure C[l n])
    [∀ n,IsProbabilityMeasure (μ n)] [∀ n,SFinite (ν n)] [∀ n,SFinite (κ n)]
    (r h e : ℝ) (hhe : h≤e) :
    let H := complexUnitaryHaar F
    let η := crossoverMicroscopicStrictSchurMeasure k
    let g (n : ℕ) (p : R[l n]) := ENNReal.ofReal (Real.exp (crossoverBulkShiftedScalarFirstTrace (a n) p).re)
    let N n := H.prod (((μ n).withDensity (g n)).prod ((ν n).prod (κ n)))
    let Rad n := (μ n).restrict (ginibreScalarWishartTube r)
    let Ang n := (ν n).restrict (crossoverRetainedAngularChart h)
    let P n := H.prod ((Rad n).prod ((Ang n).prod (κ n)))
    let Cut n (u : G) := crossoverBulkRetainedNormalizedChart (fun _ : Y[l n] ↦ u) (Z n) (b n)
    let z (n : ℕ) (i : F) := a n+(((Real.sqrt ((l n+1:ℝ)*W n))⁻¹:ℝ):ℂ)*d n i
    let x n := (ginibreFrameQuadraticReadoutEquiv (k+1) (l n)).symm
    let γ (n : ℕ) (y : Y[l n]) := crossoverCompactDecodedChartIncrements (Z n y)
    let A n : Set Y[l n] := {y | (∀ i,ginibreAngularStepEnergy (y i)<e) ∧ ginibreOrderedFinProduct y=1}
    let G₀ n (p : G×E[l n]) := crossoverBulkPhysicalShiftedRadialDeterminant (fun _ : Y[l n] ↦ p.1) (Z n) (a n)
    let f (n : ℕ) (p : I×(G×E[l n])) :=
      crossoverBulkRawSchurMark (Z n) (b n) (W n) (a n) (d n) (schurFlagUpperOfSpectral (d n) p.1) id p.2
    let v (n : ℕ) (u : G) (y : Y[l n]) := (A n).indicator (fun y₀ ↦
      Complex.exp (crossoverSchurShiftedRadialExponent (a n) (d n) (W n)
        (fun i : J[l n] ↦ u*ginibreGroupIntervalProduct (γ n y₀) 0 i.val))) y
    let tail n (p : G×E[l n]) := ginibreCanonicalSchurEnergyTail (a n) (z n) (W n) 0 (x n p.2.2.2)
      p.2.1 (ginibreClosedHeightReadout p.1 (γ n p.2.2.1))
    (∀ n,MeasurableSet (Cut n 1)) →
    (∀ᶠ n in atTop,∀ᵐ p : G×E[l n] ∂N n,p.2∈Cut n p.1 →
      p.2.1∈ginibreScalarWishartTube r ∧ p.2.2.1∈crossoverRetainedAngularChart h) →
    (∀ᶠ n in atTop,∀ᵐ p : G×E[l n] ∂P n,
      (∀ i,(p.2.1 i).IsHermitian) ∧ p.2.2.1∈A n ∧
      (p.2∈Cut n p.1 → IsUnit (G₀ n p (z n) p.2) ∧ IsUnit (G₀ n p (fun _ ↦ a n) p.2))) →
    Tendsto (fun n ↦ (N n) (Prod.snd ⁻¹' (Cut n 1)ᶜ)) atTop (𝓝 0) →
    ∀ {Ku Kp Kt Kα KI : ℝ≥0∞},Ku≠⊤ → Kp≠⊤ → Kt≠⊤ → Kα≠⊤ → KI≠⊤ →
      (∀ᶠ n in atTop,(ν n) univ≤Ku ∧ (κ n) univ≤Kp ∧ (∫⁻ x,(g n x)⁻¹ ∂μ n)≤KI) →
      (∀ᶠ n in atTop,(∫⁻ p,(tail n p)^4 ∂P n)≤Kt ∧
        ∀ u : G,(∫⁻ y,‖v n u y‖ₑ^4 ∂ν n)≤Kα) →
      ∀ {c : ℂ},(∀ᶠ n in atTop,Integrable (f n) (η.prod (N n))) →
        Tendsto (fun n ↦ ∫ p,f n p ∂η.prod (N n)) atTop (𝓝 c) →
        (∀ᶠ n in atTop,Integrable (crossoverBulkCanonicalOrbitalMark (Z n) (a n) (d n) (W n)) (P n)) ∧
        Tendsto (fun n ↦ ∫ p,crossoverBulkCanonicalOrbitalMark (Z n) (a n) (d n) (W n) p ∂P n) atTop (𝓝 c) := by
  intro H η g N Rad Ang P Cut z x γ A G₀ f v tail hCut hOn hGood hExit Ku Kp Kt Kα KI
    hKu hKp hKt hKa hKI hMass hMom c hI hLim
  let S (n : ℕ) : Set (G×E[l n]) := Prod.snd ⁻¹' Cut n 1
  let F₀ (n : ℕ) := crossoverBulkCanonicalOrbitalMark (Z n) (a n) (d n) (W n)
  let w (n : ℕ) (p : G×E[l n]) := ‖v n p.1 p.2.2.1‖ₑ
  have hS n : MeasurableSet (S n) := measurable_snd (hCut n)
  have hSc n : Prod.snd ⁻¹' (Cut n 1)ᶜ=(S n)ᶜ := rfl
  have hCutEq (n : ℕ) (p : G×E[l n]) : p.2∈Cut n p.1 ↔ p∈S n := by
    change p.2∈Cut n p.1 ↔ p.2∈Cut n 1
    unfold Cut
    rw [crossoverBulkRetainedNormalizedChart_anchor_eq (fun _ : Y[l n] ↦ p.1)
      (fun _ : Y[l n] ↦ (1:G)) (Z n) (b n)]
  have hg n : Measurable (g n) := ((Complex.measurable_re.comp
    (measurable_crossoverBulkShiftedScalarFirstTrace (k:=k) (l:=l n) (a n))).exp).ennreal_ofReal
  let : IsProbabilityMeasure H := inferInstanceAs (IsProbabilityMeasure (complexUnitaryHaar F))
  have hPu : Tendsto (fun n ↦ P n (S n)ᶜ) atTop (𝓝 0) := by
    have hTx := ENNReal.Tendsto.mul_const (b:=(KI*(Ku*Kp))^(1/2:ℝ)) (hExit.ennrpow_const (1/2:ℝ)) (Or.inr
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.mul_ne_top hKI (ENNReal.mul_ne_top hKu hKp))))
    rw [ENNReal.zero_rpow_of_pos (by norm_num),zero_mul] at hTx
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hTx (.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [hMass] with n hn
    rw [hSc]
    exact measure_hard_product_le_sqrt_tilted H (μ n) (ν n) (κ n) (hg n)
      (fun _ ↦ (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne') (fun _ ↦ ENNReal.ofReal_ne_top)
      (ginibreScalarWishartTube r) (crossoverRetainedAngularChart h) (hS n).compl hn.2.2 hn.1 hn.2.1
  have hA n : MeasurableSet (A n) := (measurableSet_crossoverRetainedAngularChart e).inter
    ((measurable_ginibreOrderedFinProduct (l n+1)) (measurableSet_singleton 1))
  have hγ n : Measurable (γ n) := measurable_crossoverCompactDecodedChartIncrements.comp (hZ n)
  have hv n : Measurable (fun p : G×Y[l n] ↦ ‖v n p.1 p.2‖ₑ) := by
    let V (p : G×Y[l n]) := crossoverSchurShiftedRadialExponent (a n) (d n) (W n)
      (fun i : J[l n] ↦ p.1*ginibreGroupIntervalProduct (γ n p.2) 0 i.val)
    have hVm : Measurable V := measurable_crossoverSchurShiftedRadialExponent_joint_anchor (γ n) (hγ n) (a n) (d n) (W n)
    have hAm : MeasurableSet (Prod.snd ⁻¹' A n : Set (G×Y[l n])) := measurable_snd (hA n)
    have h := (Complex.continuous_exp.measurable.comp hVm).indicator hAm
    have hEq (p : G×Y[l n]) : (Prod.snd ⁻¹' A n).indicator (Complex.exp ∘ V) p=v n p.1 p.2 := by
      change (Prod.snd ⁻¹' A n).indicator (Complex.exp ∘ V) p=(A n).indicator _ p.2
      by_cases hp : p.2∈A n
      · rw [indicator_of_mem hp,indicator_of_mem (show p∈Prod.snd ⁻¹' A n from hp)]
        rfl
      · rw [indicator_of_notMem hp,indicator_of_notMem (show p∉Prod.snd ⁻¹' A n from hp)]
    simpa only [hEq] using h.enorm
  have hw n : Measurable (w n) := by
    let read (p : G×E[l n]) : G×Y[l n] := (p.1,p.2.2.1)
    have hr : Measurable read := measurable_fst.prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_snd))
    change Measurable ((fun p : G×Y[l n] ↦ ‖v n p.1 p.2‖ₑ) ∘ read)
    exact (hv n).comp hr
  have ht n : Measurable (tail n) := by
    let ins (p : G×E[l n]) : X[l n]×R[l n]×Y[l n] :=
      (x n p.2.2.2,p.2.1,ginibreClosedHeightReadout p.1 (γ n p.2.2.1))
    have hx : Measurable (fun p : G×E[l n] ↦ x n p.2.2.2) := (x n).measurable.comp
      (measurable_snd.comp (measurable_snd.comp measurable_snd))
    have hy : Measurable (fun p : G×E[l n] ↦ ginibreClosedHeightReadout p.1 (γ n p.2.2.1)) :=
      (measurable_ginibreClosedHeightReadout (l n)).comp (measurable_fst.prodMk
       ((hγ n).comp (measurable_fst.comp (measurable_snd.comp measurable_snd))))
    have hi : Measurable ins := hx.prodMk ((measurable_fst.comp measurable_snd).prodMk hy)
    let T (p : X[l n]×R[l n]×Y[l n]) := ginibreCanonicalSchurEnergyTail (a n) (z n) (W n) 0 p.1 p.2.1 p.2.2
    have hT : Measurable T := measurable_ginibreCanonicalSchurEnergyTail (a n) (z n) (W n) 0
    change Measurable (T ∘ ins)
    exact hT.comp hi
  have hDom : ∀ᶠ n in atTop,∀ᵐ p ∂P n,‖F₀ n p‖ₑ≤w n p*tail n p := by
    filter_upwards [hGood] with n hn
    filter_upwards [hn] with p hp
    unfold F₀ crossoverBulkCanonicalOrbitalMark w v
    dsimp only
    rw [indicator_of_mem hp.2.1,enorm_mul,enorm_mul,← ofReal_norm (compactPhaseCharacter _ _),
      norm_compactPhaseCharacter,ENNReal.ofReal_one,one_mul]
    exact mul_le_mul' le_rfl (enorm_ginibreCanonicalShiftedSchurIntegral_le_tail_zero _ _
      (hW n).le _ _ _)
  have hM : ∀ᶠ n in atTop,P n univ≠⊤ ∧ (∫⁻ p,(w n p)^4 ∂P n)≤Kp*Kα ∧
      (∫⁻ p,(tail n p)^4 ∂P n)≤Kt := by
    filter_upwards [hMass,hMom] with n hMn htn
    have hR : Rad n univ≤1 := (Measure.restrict_le_self univ).trans_eq (measure_univ : μ n univ=1)
    have hU : Ang n univ≤Ku := (Measure.restrict_le_self univ).trans hMn.1
    have hP : P n univ≤Ku*Kp := by
      change (H.prod ((Rad n).prod ((Ang n).prod (κ n)))) univ≤_
      rw [← Set.univ_prod_univ,Measure.prod_prod,measure_univ,one_mul,
        ← Set.univ_prod_univ,Measure.prod_prod,← Set.univ_prod_univ,Measure.prod_prod]
      exact ((mul_le_mul' hR (mul_le_mul' hU hMn.2.1))).trans_eq (one_mul _)
    have hF := lintegral_prod_of_angular_moment_bound H (Rad n) (Ang n) (κ n)
      ((hv n).pow_const 4) (K:=Kα)
      (fun u ↦ (lintegral_mono' Measure.restrict_le_self le_rfl).trans (htn.2 u))
    exact ⟨(hP.trans_lt (ENNReal.mul_ne_top hKu hKp).lt_top).ne,
      hF.trans ((mul_le_mul' hR (mul_le_mul' hMn.2.1 le_rfl)).trans_eq (one_mul _)),htn.1⟩
  have hEquiv : ∀ᶠ n in atTop,(∫ p,f n p ∂η.prod (N n))=∫ p in S n,F₀ n p ∂P n := by
    filter_upwards [hOn,hGood,hI] with n hOnₙ hGoodₙ hIₙ
    have h := integral_crossoverBulkRetainedRawSchur_eq_orbital (Z n) (b n) (hW n) (hL n)
      (a n) (ha n) (d n) (hd n) (μ n) (ν n) (κ n) r h hOnₙ
      (hGoodₙ.mono fun p hp ↦ ⟨hp.1,hp.2.2⟩) hIₙ
    rw [← integral_indicator (hS n)]
    refine h.trans (integral_congr_ae (.of_forall fun p ↦ ?_))
    change (if p.2∈Cut n p.1 then F₀ n p else 0)=(S n).indicator (F₀ n) p
    by_cases hp : p∈S n
    · rw [ite_eq_left ((hCutEq n p).mpr hp),indicator_of_mem hp]
    · rw [ite_eq_right (fun hh ↦ hp ((hCutEq n p).mp hh)),indicator_of_notMem hp]
  exact eventually_integrable_and_tendsto_orbital_of_small_chart_compl
    P S hS F₀ (fun n ↦ measurable_crossoverBulkCanonicalOrbitalMark (Z n) (hZ n) (a n) (d n) (W n))
      w tail hw ht hDom (ENNReal.mul_ne_top hKp hKa) hKt hM hPu (hLim.congr' hEquiv)

set_option maxHeartbeats 7500000 in
theorem eventually_integrable_and_tendsto_crossoverBulkOrbital_of_retained
    (l : ℕ→ℕ) (hL : ∀ n,3≤l n+1) (W : ℕ→ℝ) (hW : ∀ n,0<W n)
    (a : ℕ→ℂ) (ha : ∀ n,‖a n‖^2<1) (d : F→ℂ) (hd : (diagonal d).trace=0)
    (Z : ∀ n,Y[l n]→V[l n]) (hZ : ∀ n,Measurable (Z n)) (b : ℕ→ℝ)
    (μ : ∀ n,Measure R[l n]) (ν : ∀ n,Measure Y[l n]) (κ : ∀ n,Measure C[l n])
    [∀ n,IsProbabilityMeasure (μ n)] [∀ n,SFinite (ν n)] [∀ n,SFinite (κ n)]
    (r h e : ℝ) (hhe : h≤e) :
    let H := complexUnitaryHaar F
    let η := crossoverMicroscopicStrictSchurMeasure k
    let g (n : ℕ) (p : R[l n]) := ENNReal.ofReal (Real.exp (crossoverBulkShiftedScalarFirstTrace (a n) p).re)
    let N n := H.prod (((μ n).withDensity (g n)).prod ((ν n).prod (κ n)))
    let Rad n := (μ n).restrict (ginibreScalarWishartTube r)
    let Ang n := (ν n).restrict (crossoverRetainedAngularChart h)
    let P n := H.prod ((Rad n).prod ((Ang n).prod (κ n)))
    let Cut n (u : G) := crossoverBulkRetainedNormalizedChart (fun _ : Y[l n] ↦ u) (Z n) (b n)
    let z (n : ℕ) (i : F) := a n+(((Real.sqrt ((l n+1:ℝ)*W n))⁻¹:ℝ):ℂ)*d i
    let x n := (ginibreFrameQuadraticReadoutEquiv (k+1) (l n)).symm
    let γ (n : ℕ) (y : Y[l n]) := crossoverCompactDecodedChartIncrements (Z n y)
    let A n : Set Y[l n] := {y | (∀ i,ginibreAngularStepEnergy (y i)<e) ∧ ginibreOrderedFinProduct y=1}
    let G₀ n (p : G×E[l n]) := crossoverBulkPhysicalShiftedRadialDeterminant (fun _ : Y[l n] ↦ p.1) (Z n) (a n)
    let f (n : ℕ) (p : I×(G×E[l n])) :=
      crossoverBulkRawSchurMark (Z n) (b n) (W n) (a n) d (schurFlagUpperOfSpectral d p.1) id p.2
    let v (n : ℕ) (u : G) (y : Y[l n]) := (A n).indicator (fun y₀ ↦
      Complex.exp (crossoverSchurShiftedRadialExponent (a n) d (W n)
        (fun i : J[l n] ↦ u*ginibreGroupIntervalProduct (γ n y₀) 0 i.val))) y
    let tail n (p : G×E[l n]) := ginibreCanonicalSchurEnergyTail (a n) (z n) (W n) 0 (x n p.2.2.2)
      p.2.1 (ginibreClosedHeightReadout p.1 (γ n p.2.2.1))
    (∀ n,MeasurableSet (Cut n 1)) →
    (∀ᶠ n in atTop,∀ᵐ p : G×E[l n] ∂N n,p.2∈Cut n p.1 →
      p.2.1∈ginibreScalarWishartTube r ∧ p.2.2.1∈crossoverRetainedAngularChart h) →
    (∀ᶠ n in atTop,∀ᵐ p : G×E[l n] ∂P n,
      (∀ i,(p.2.1 i).IsHermitian) ∧ p.2.2.1∈A n ∧
      (p.2∈Cut n p.1 → IsUnit (G₀ n p (z n) p.2) ∧ IsUnit (G₀ n p (fun _ ↦ a n) p.2))) →
    Tendsto (fun n ↦ (N n) (Prod.snd ⁻¹' (Cut n 1)ᶜ)) atTop (𝓝 0) →
    ∀ {Ku Kp Kt Kα KI : ℝ≥0∞},Ku≠⊤ → Kp≠⊤ → Kt≠⊤ → Kα≠⊤ → KI≠⊤ →
      (∀ᶠ n in atTop,(ν n) univ≤Ku ∧ (κ n) univ≤Kp ∧ (∫⁻ x,(g n x)⁻¹ ∂μ n)≤KI) →
      (∀ᶠ n in atTop,(∫⁻ p,(tail n p)^4 ∂P n)≤Kt ∧
        ∀ u : G,(∫⁻ y,‖v n u y‖ₑ^4 ∂ν n)≤Kα) →
      ∀ {c : ℂ},(∀ᶠ n in atTop,Integrable (f n) (η.prod (N n))) →
        Tendsto (fun n ↦ ∫ p,f n p ∂η.prod (N n)) atTop (𝓝 c) →
        (∀ᶠ n in atTop,Integrable (crossoverBulkCanonicalOrbitalMark (Z n) (a n) d (W n)) (P n)) ∧
        Tendsto (fun n ↦ ∫ p,crossoverBulkCanonicalOrbitalMark (Z n) (a n) d (W n) p ∂P n) atTop (𝓝 c) :=
  eventually_integrable_and_tendsto_crossoverBulkOrbital_of_retained_movingOffsets l hL W hW a ha (fun _ ↦ d) (fun _ ↦ hd) Z hZ b μ ν κ r h e hhe

end NHBandPoisson
