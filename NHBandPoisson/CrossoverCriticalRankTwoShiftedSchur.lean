module

public import NHBandPoisson.CrossoverCriticalSchurParameters
public import NHBandPoisson.CrossoverCriticalFullRadialSchur
public import NHBandPoisson.CrossoverSourceCompactJointChart
public import NHBandPoisson.CrossoverShiftedSchurAngularWeight
public import NHBandPoisson.CrossoverRetainedSchurSmallEvents
public import NHBandPoisson.GinibreMatrixNormComparison

/-! The physical microscopic rank-two Schur tail remains integrable
after inserting the translated radial phase and the angular action.
Both the full radial law and the exact complex multiplier are used. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology ENNReal Matrix.Norms.Operator BigOperators

namespace NHBandPoisson

local notation "F" => Fin 2
local notation "M" => Matrix F F ℂ
local notation "G" => ComplexUnitary F
local notation "J[" l "]" => Fin (l+1)
local notation "Y[" l "]" => (J[l]→G)
local notation "X[" l "]" => (GinibreHermitianComponent 2→RingIncrements (l+1))
local notation "S[" l "]" => (J[l]→M)
local notation "Ω[" l "]" => (X[l]×S[l]×Y[l])
local notation "V[" l "]" => (J[l]×(F×F)→ℝ)

set_option maxHeartbeats 8300000 in
theorem exists_crossoverCriticalRankTwo_shifted_schur_moments
    (l W : ℕ→ℕ) (a : ℕ→ℂ) (d : F→ℂ) (hd : (Matrix.diagonal d).trace=0)
    {δ τ q₀ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (hτ : 0<τ) (hq₀ : 0≤q₀)
    (hBulk : ∀ n,δ≤1-‖a n‖^2) (hQ : Tendsto (fun n ↦ ‖a n‖^2) atTop (𝓝 q₀))
    (hL : Tendsto l atTop atTop) (hW : ∀ n,0<W n) (hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ)) :
    let q n := ‖a n‖^2
    let t n := ((W n:ℝ)*(2*(1-q n)/3))⁻¹
    let z n (i : F) := crossoverMicroscopicTestPoint (l n+1:ℝ) (W n:ℝ) (a n) (d i)
    ∃ (b ε r₀ : ℝ) (ζ : G→M) (X : ∀ n,Y[l n]→V[l n]) (H K : ℝ≥0∞) (E : ℕ→ℝ≥0∞),
      Tendsto E atTop (𝓝 0) ∧ 0<b ∧ 0<ε ∧ 0<r₀ ∧ H≠⊤ ∧ K≠⊤ ∧ Measurable ζ ∧ (∀ n,Measurable (X n)) ∧
      (∀ u,ginibreAngularStepEnergy u<b → ζ u=ginibreHermitianLogNear u.val ∧
        ginibreMatrixExponential (Complex.I • ζ u)=u.val) ∧
      (∀ n (x : Y[l n]),
        let s := (finRotate (l n+1)).symm
        let h := ginibreAngularIncrementWeight (q n)
        ginibreCyclicCoordinateTransfer s h (1-h) (X n x)=ginibreCyclicCoordinateEncode (ζ ∘ x)) ∧
      let ξ n := crossoverRetainedAngularLog b (X n)
      let γ n (y : Y[l n]) i := ginibreHermitianExponential (ξ n y i)
        (isHermitian_crossoverRetainedAngularLog b (X n) y i)
      let v n (y : Y[l n]) := crossoverCompactChartLogAmplitude (t n) (W n:ℝ) (q n) (X n y) (ζ ∘ y) y
      let μ n (A : Set S[l n]) := crossoverCriticalSchurRadialSectorReference
        1 (l n) (W n) (q n) (t n) ε b (v n) A
      let Φ n (y : Y[l n]) := (ginibreCyclicOrdinaryAngularAction (finRotate (l n+1)).symm
        (W n:ℝ) (q n) (ginibreCyclicCoordinateMatrix (X n y))).im
      let U n (y : Y[l n]) (i : J[l n]) := ginibreGroupIntervalProduct (γ n y) 0 i.val
      let w n (y : Y[l n]) := compactPhaseCharacter 1 (Φ n y)*
        Complex.exp (crossoverSchurShiftedRadialExponent (a n) d (W n:ℝ) (U n y))
      (∀ n,Measurable (w n)) ∧
      ∀ᶠ n in atTop, μ n univ univ≤H ∧
        (∫⁻ x : Ω[l n],‖w n x.2.2‖ₑ^2 ∂μ n univ)≤K ∧ ∀ a₀ : Ω[l n]→G, ∀ r : ℝ,
        (∫⁻ x, (ginibreCanonicalSchurEnergyTail (a n) (z n) (W n:ℝ) r x.1 x.2.1
          (ginibreClosedHeightReadout (a₀ x) (γ n x.2.2)))^2 ∂μ n univ)≤
          ENNReal.ofReal (Real.exp (-r/2))*H ∧
        (∫⁻ x, (ginibreCanonicalSchurEnergyTail (a n) (z n) (W n:ℝ) r x.1 x.2.1
          (ginibreClosedHeightReadout (a₀ x) (γ n x.2.2)))^2 ∂μ n (crossoverWishartRadiusBadSet r₀))≤
          ENNReal.ofReal (Real.exp (-r/2))*(H*E n) := by
  intro q t z
  have hq (n : ℕ) : q n∈Icc (0:ℝ) (1-δ) := ⟨sq_nonneg _,by linarith only [hBulk n]⟩
  obtain ⟨hS,ht,htZero,hWt,hTime,hScale⟩ :=
    crossoverCriticalSchur_heat_schedule l W q hδ (fun n ↦ (hq n).2) hQ hW hWide hRatio
  let S := (2*(1-q₀)/3)⁻¹
  let T := τ*S
  have hT : 0<T := mul_pos hτ hS
  let A := Matrix.diagonal d
  let R₀ := ginibreHilbertSchmidtSq A
  let R₁ := Real.sqrt (τ+1)*∑ i, ‖d i‖
  have hR₀ : 0≤R₀ := by
    rw [show R₀=ginibreHilbertSchmidtSq A from rfl,ginibreHilbertSchmidtSq_eq_sum]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hR₁ : 0≤R₁ := mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  obtain ⟨R,hR,Htail⟩ := exists_eventually_ginibreCanonicalSchurEnergyTail_pow_le_full_radial
    1 2 hδ hδ' hτ hT hq₀ hR₀ hR₁ l W q t hL hW hWide hRatio ht htZero hTime hWt hScale hq hQ
  have hqMax : 0≤1-δ := sub_nonneg.mpr hδ'
  have hqMax' : 1-δ<1 := sub_lt_self _ hδ
  let Bₛ := Real.sqrt (2/τ)
  obtain ⟨δₛ,hδₛ,Hphase⟩ := exists_lintegral_sq_crossoverSchurShiftedAngularMultiplier_le
    (by decide : 0<2) d hd (A:=1) (B:=Bₛ) zero_le_one (Real.sqrt_nonneg _)
  obtain ⟨R₁',hR₁',Hclosure⟩ := exists_crossoverSourceCompactChart_closure 2 hqMax hqMax'
  let Rₛ := min R (min R₁' (δₛ/2))
  have hRₛ : 0<Rₛ := lt_min hR (lt_min hR₁' (half_pos hδₛ))
  obtain ⟨P,e,m,C,ζ,X,_,he,he₁,hm₀,hm,hC,hζ,hHerm,hζBound,_,hLog,_,hX,hSize,hTr,_,hMem,_⟩ :=
    exists_crossoverSourceCompact_jointChart 2 (by decide) hT hqMax hqMax' hRₛ
      (sMax:=Real.pi/3) (by positivity) (δMax:=1) zero_lt_one l t q ht htZero hTime hq
  have hζ' (u : G) : ‖ζ u‖≤Real.pi/((2:ℝ)+1) := by
    convert hζBound u using 2 <;> norm_num
  obtain ⟨r₀,ε,b₀,hr₀,hε,hb₀,hb₀e,H,hH,E,hE,Hbound⟩ :=
    Htail hm₀.le hm hC he ζ hζ hHerm (fun u ↦ by simpa only [Nat.cast_ofNat,Nat.reduceAdd] using hζ' u)
      hLog X hX (fun n y i ↦ (hSize n y i).trans (min_le_left _ _)) hTr hMem
  obtain ⟨b₁,L,hb₁,hb₁e,hL₀,Hlikelihood⟩ := exists_eventually_integral_sq_crossoverCompactChartLikelihood_le
    2 (by decide) hT hqMax hqMax' hm₀.le hm hC he l t (fun n ↦ (W n:ℝ)) q ht htZero
    (fun n ↦ by exact_mod_cast hW n) hTime hL hWt hScale hq ζ hζ hHerm hLog X hX hTr hMem
  let b := min b₀ b₁
  have hb : 0<b := lt_min hb₀ hb₁
  have hbe : b≤e := (min_le_left _ _).trans hb₀e
  let Cₐ := (C/(1-m))^2*((2:ℝ)*(Real.pi/2))^2
  have hCₐ : 0≤Cₐ := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  obtain ⟨t₀,ht₀,K,hK,Hphase'⟩ :=
    Hphase (Cₐ:=Cₐ) (K:=L) (aₜ:=T/2) (bₜ:=T+1) hCₐ (half_pos hT) (by linarith only [hT])
  refine ⟨b,ε,r₀,ζ,X,H,K,E,hE,hb,hε,hr₀,hH,hK,hζ,hX,fun u hu ↦ hLog u (hu.trans_le hbe),hTr,?_⟩
  dsimp only
  let ξ n := crossoverRetainedAngularLog b (X n)
  let γ n (y : Y[l n]) (i : J[l n]) :=
    ginibreHermitianExponential (ξ n y i) (isHermitian_crossoverRetainedAngularLog b (X n) y i)
  let U n (y : Y[l n]) (i : J[l n]) := ginibreGroupIntervalProduct (γ n y) 0 i.val
  let Φ n (y : Y[l n]) := (ginibreCyclicOrdinaryAngularAction (finRotate (l n+1)).symm
    (W n:ℝ) (q n) (ginibreCyclicCoordinateMatrix (X n y))).im
  let w n (y : Y[l n]) := compactPhaseCharacter 1 (Φ n y)*
    Complex.exp (crossoverSchurShiftedRadialExponent (a n) d (W n:ℝ) (U n y))
  have hMξ (n : ℕ) : Measurable (fun y : Y[l n] ↦ ginibreCyclicCoordinateMatrix (X n y)) :=
    measurable_pi_iff.mpr fun i ↦ (((ginibreHermitianCoordinateMap 2).continuous.comp
      (ginibreAngularCoordinateSlice 2 i).continuous).measurable).comp (hX n)
  have hM (n : ℕ) : Measurable (w n) := by
    have hMU : Measurable (U n) := measurable_pi_iff.mpr fun i ↦
      (measurable_ginibreGroupIntervalProduct _ 0 i.val).comp (measurable_crossoverRetainedAngularIncrements b (hX n))
    have hMΦ : Measurable (Φ n) := Complex.continuous_im.measurable.comp
      ((measurable_ginibreCyclicOrdinaryAngularAction (finRotate (l n+1)).symm (W n:ℝ) (q n)).comp (hMξ n))
    exact ((measurable_compactPhaseCharacter 1).comp hMΦ).mul
      (Complex.continuous_exp.measurable.comp ((measurable_crossoverSchurShiftedRadialExponent _ _ _).comp hMU))
  refine ⟨hM,?_⟩
  have hMarks := crossoverCriticalSchur_marked_diagonal d l W a hδ hr₀ hBulk hW hWide hRatio
  obtain ⟨_,hL₂⟩ := Hlikelihood b hb (min_le_right _ _)
  filter_upwards [Hbound ε b hε le_rfl hb (min_le_left _ _),hMarks,hL₂,
    hL.eventually_ge_atTop 2,hWide.eventually_ge_atTop (2:ℝ),htZero.eventually_le_const ht₀,
    hTime.eventually_const_le (half_lt_self hT),hTime.eventually_le_const (show T<T+1 by linarith),
    hRatio.eventually_const_le (half_lt_self hτ)] with n hn hz hLik hl hnW htt hLo hHi hRat
  obtain ⟨hMass,hMoment⟩ := hn
  obtain ⟨hz₁,hρ,hρr,hOff,hρR,hσ,hDiag⟩ := hz
  let ω := ginibreSpectralHeatBridge 2 (t n) (l n)
  let v (y : Y[l n]) := crossoverCompactChartLogAmplitude (t n) (W n:ℝ) (q n) (X n y) (ζ ∘ y) y
  let f := ginibreAngularAbsoluteLikelihood (ginibreAngularHeatCutoff b) v
  let μ := (ginibreFrameNormalizedTrueTangentMeasure 1 (l n) (W n) (q n)).restrict (ginibreFrameClippingBox ε)
  let ν := Measure.pi (fun _ : J[l n] ↦ ginibreScaledWishartLaw (W n:ℝ) (W n) 2)
  have hW' : 0<(W n:ℝ) := by exact_mod_cast hW n
  have hL' : 0<(l n+1:ℝ) := by positivity
  have hBₛ : (W n:ℝ)*(Real.sqrt ((W n:ℝ)*(l n+1:ℝ)))⁻¹≤Bₛ := by
    rw [crossover_microscopic_scale hW' hL']
    apply Real.sqrt_le_sqrt
    apply (div_le_iff₀ hL').mpr
    have he := (le_div_iff₀ hW').mp hRat
    apply (mul_le_mul_iff_of_pos_left hτ).mp
    have hk : τ*((2/τ)*(l n+1:ℝ))=2*(l n+1:ℝ) := by field_simp
    rw [hk]
    linarith only [he]
  have hMeasV : Measurable v := measurable_crossoverCompactChartLogAmplitude_comp
    (t n) (W n:ℝ) (q n) (X n) (fun y ↦ ζ ∘ y) id (hX n)
    (measurable_pi_iff.mpr fun i ↦ hζ.comp (measurable_pi_apply i)) measurable_id (hTr n)
  have hLϕ := lintegral_ginibreAngularAbsoluteLikelihood_sq_le_of_clipped ω hb v hLik.1 hLik.2
  have hDecode := crossoverRetainedAngularLog_bounds hm₀.le hm hC.le hδₛ.le hbe ζ hHerm
    (fun u hu ↦ (hLog u hu).2) (fun u ↦ by simpa only [Nat.cast_ofNat] using hζ' u) (X n)
    (fun y _ i ↦ by
      have hsmall : ‖ginibreCyclicCoordinateMatrix (X n y) i‖≤δₛ/2 :=
        (hSize n y i).trans ((min_le_right _ _).trans (min_le_right _ _))
      change ‖ginibreCyclicCoordinateMatrix (X n y) i‖≤δₛ
      exact hsmall.trans (half_le_self hδₛ.le))
    (hMem n)
  have hClosed : ∀ᵐ y ∂ω.restrict (crossoverRetainedAngularChart b),ginibreOrderedFinProduct (γ n y)=1 := by
    apply ae_crossoverRetainedAngularLog_closed (t n) (X n)
    intro y hy hClosed
    exact Hclosure (l n) (q n) (hq n) (X n y)
      (fun i ↦ (hSize n y i).trans ((min_le_right _ _).trans (min_le_left _ _))) ζ y (fun _ ↦ hHerm _)
      (fun i ↦ (hLog _ ((hy i).trans_le hbe)).2) (hTr n y) hClosed
  have ha : ‖a n‖≤1 := by nlinarith only [hδ,hBulk n,sq_nonneg (‖a n‖-1)]
  have hAngular := Hphase' (l:=l n) (by omega) (ht n) htt hLo hHi (a n) ha (W n:ℝ) hW' hnW hBₛ
    hb v hMeasV (ξ n) (isHermitian_crossoverRetainedAngularLog b (X n)) hDecode.1 hDecode.2 hLϕ hClosed (Φ n)
  have hω := isProbabilityMeasure_ginibreSpectralHeatBridge 2 (ht n) (l n)
  let _ : IsProbabilityMeasure ω := hω
  let _ : SFinite (ω.withDensity f) := Measure.withDensity.instSFinite (μ:=ω)
  let _ : IsProbabilityMeasure (ginibreScaledWishartLaw (W n:ℝ) (W n) 2) :=
    isProbabilityMeasure_ginibreScaledWishartLaw_self 2 (W n)
  let _ : IsProbabilityMeasure ν := by unfold ν; infer_instance
  let _ : IsFiniteMeasure μ := ⟨((Measure.restrict_le_self _).trans
    (ginibreFrameNormalizedTrueTangentMeasure_univ_le_one 1 (l n) (W n) (q n))).trans_lt ENNReal.one_lt_top⟩
  refine ⟨hMass,?_,show _ from ?_⟩
  swap
  · intro a₀ r
    simpa only [Nat.cast_ofNat,show (2:ℝ)*(-r/4)=-r/2 by ring] using
      hMoment (a n) (hBulk n) (z n) hz₁ _ hρ hρr hOff hρR A _ hσ le_rfl hDiag a₀ r
  · let g (y : Y[l n]) := ‖w n y‖ₑ^2
    have hg : Measurable g := (hM n).enorm.pow_const 2
    change (∫⁻ x : Ω[l n],g x.2.2 ∂μ.prod ((ν.restrict univ).prod (ω.withDensity f)))≤K
    rw [Measure.restrict_univ]
    have hG : Measurable (g ∘ Prod.snd : S[l n]×Y[l n]→ℝ≥0∞) := hg.comp measurable_snd
    rw [lintegral_prod (fun x : Ω[l n] ↦ g x.2.2) (hG.comp measurable_snd).aemeasurable]
    change (∫⁻ _ : X[l n],∫⁻ y : S[l n]×Y[l n],g y.2 ∂ν.prod (ω.withDensity f) ∂μ)≤K
    rw [lintegral_const]
    have hν : (∫⁻ y : S[l n]×Y[l n],g y.2 ∂ν.prod (ω.withDensity f))≤K := by
      rw [lintegral_prod (fun y : S[l n]×Y[l n] ↦ g y.2) hG.aemeasurable]
      change (∫⁻ _ : S[l n],∫⁻ y,g y ∂ω.withDensity f ∂ν)≤K
      rw [lintegral_const,measure_univ,mul_one]
      exact hAngular
    have hμ : μ univ≤1 := (Measure.restrict_le_self _).trans
      (ginibreFrameNormalizedTrueTangentMeasure_univ_le_one 1 (l n) (W n) (q n))
    exact (mul_le_mul' hν hμ).trans_eq (mul_one _)

end NHBandPoisson
