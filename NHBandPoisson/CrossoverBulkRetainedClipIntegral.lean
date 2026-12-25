module

public import NHBandPoisson.CrossoverBulkRetainedClipMeasure
public import NHBandPoisson.CrossoverSchurWeightedSmallEvents
public import NHBandPoisson.CrossoverBulkPhysicalFrameTightness

/-! Integration of the pointwise cutoff error under the retained
reference, including the exceptional positive frame configurations. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin (k+1)
local notation "J" => Fin (l+1)
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F
local notation "T" => FlagLowerEntry (k+1)→ℂ
local notation "X" => GinibreHermitianComponent (k+1)→RingIncrements (l+1)
local notation "C" => Fin l→HermitianMatrixCoordinates (k+1)
local notation "Y" => J→U
local notation "V" => J×(F×F)→ℝ
local notation "E" => (J→M)×(Y×C)

set_option maxHeartbeats 5500000 in
theorem lintegral_crossoverBulkRawSchurMark_clipping_error_le_of_moments
    (Z : Y→V) (hZ : Measurable Z) (b : ℝ) {W : ℝ} (hW : 0<W) (hL : 3≤l+1)
    (a : ℂ) (ha : ‖a‖^2<1) (d : F→ℂ) (hd : (Matrix.diagonal d).trace=0)
    (μ : Measure (J→M)) (ν : Measure Y) (κ : Measure C)
    [SFinite μ] [SFinite ν] [SFinite κ]
    {δR δU : ℝ} {A : Set Y} (hA : MeasurableSet A)
    (hCut : MeasurableSet (crossoverBulkRetainedNormalizedChart (fun _ : Y ↦ (1:U)) Z b))
    (r s₀ : ℝ) {R : ℝ} (hR : 0<R) (B : ℝ) :
    let H := complexUnitaryHaar F
    let P₀ := H.prod (μ.prod (ν.prod κ))
    let radial (x : J→M) := ENNReal.ofReal (Real.exp (crossoverBulkShiftedScalarFirstTrace a x).re)
    let N := H.prod ((μ.withDensity radial).prod (ν.prod κ))
    let P := H.prod ((μ.restrict (ginibreScalarWishartTube δR)).prod
      ((ν.restrict (crossoverRetainedAngularChart δU)).prod κ))
    let Cut (u : U) := crossoverBulkRetainedNormalizedChart (fun _ : Y ↦ u) Z b
    let σ := (Real.sqrt ((l+1:ℝ)*W))⁻¹
    let z (i : F) := a+(σ:ℂ)*d i
    let x (p : U×E) := (ginibreFrameQuadraticReadoutEquiv (k+1) l).symm p.2.2.2
    let γ (y : Y) := crossoverCompactDecodedChartIncrements (Z y)
    let y (p : U×E) := ginibreClosedHeightReadout p.1 (γ p.2.2.1)
    let G (p : U×E) := crossoverBulkPhysicalShiftedRadialDeterminant (fun _ : Y ↦ p.1) Z a
    let AU (p : U×E) := ‖A.indicator (fun y₀ ↦ Complex.exp (crossoverSchurShiftedRadialExponent a d W
      (fun i : J ↦ p.1*ginibreGroupIntervalProduct (γ y₀) 0 i.val))) p.2.2.1‖ₑ
    let tail (r₀ : ℝ) (p : U×E) := ginibreCanonicalSchurEnergyTail a z W r₀ (x p) p.2.1 (y p)
    let bad := x ⁻¹' crossoverPhysicalFrameHeightExit B
    let M₀ (f : ℂ→ℂ) (s : T) (p : U×E) :=
      crossoverBulkRawSchurMark Z b W a d (schurFlagUpperOfSpectral d s) f p
    let err (p : T×(U×E)) :=
      M₀ id p.1 p.2-(Metric.closedBall (0:T) s₀).indicator (fun s ↦ M₀ (crossoverComplexClip R hR) s p.2) p.1
    (∀ᵐ p ∂N,p.2∈Cut p.1 → p.2.1∈ginibreScalarWishartTube δR ∧
      p.2.2.1∈crossoverRetainedAngularChart δU) →
    (∀ᵐ p ∂P,p.2∈Cut p.1 → (∀ i,(p.2.1 i).IsHermitian) ∧ p.2.2.1∈A ∧
       IsUnit (G p z p.2) ∧ IsUnit (G p (fun _ ↦ a) p.2)) →
    (∀ᵐ p ∂P,p.2∈Cut p.1 → p∉bad → ∀ s,
      W*ginibreRingPhysicalSchurCost (x p) ((σ:ℂ) • schurFlagUpperOfSpectral d s)<r →
      s∈Metric.closedBall 0 s₀ ∧
        ‖crossoverBulkPhysicalBorderDeterminant a z (x p) (y p) p.2.1 W
          (Matrix.diagonal d) (schurFlagUpperOfSpectral d s)‖≤R) →
    ∀ K₂ H₂ K₄ H₄ : ℝ≥0∞,
      (∫⁻ p,(AU p)^2 ∂P)≤K₂ → (∫⁻ p,(tail r p)^2 ∂P)≤H₂ →
      (∫⁻ p,(AU p)^4 ∂P)≤K₄ → (∫⁻ p,(tail 0 p)^4 ∂P)≤H₄ →
      (∫⁻ p,‖err p‖ₑ ∂(crossoverMicroscopicStrictSchurMeasure k).prod N)≤
        K₂^(1/2:ℝ)*H₂^(1/2:ℝ)+(K₄^(1/2:ℝ)*H₄^(1/2:ℝ))^(1/2:ℝ)*(P bad)^(1/2:ℝ) := by
  intro H P₀ radial N P Cut σ z x γ y G AU tail bad M₀ err hOn hKeep hGood K₂ H₂ K₄ H₄ hK₂ hH₂ hK₄ hH₄
  let η := crossoverMicroscopicStrictSchurMeasure k
  let e (p : U×E) := ∫⁻ s,‖err (s,p)‖ₑ ∂η
  have hSrc : Measurable (schurFlagUpperOfSpectral d : T→M) :=
    continuous_schurFlagUpperOfSpectral.measurable.comp (measurable_const.prodMk measurable_id)
  have hE : Measurable err := by
    have hI := measurable_crossoverBulkRawSchurMark_joint Z hZ b W a ha d _ hSrc id measurable_id hCut
    have hC := measurable_crossoverBulkRawSchurMark_joint Z hZ b W a ha d _ hSrc
      (crossoverComplexClip R hR) (crossoverComplexClip R hR).continuous.measurable hCut
    have hD : MeasurableSet (Prod.fst ⁻¹' Metric.closedBall (0:T) s₀ : Set (T×(U×E))) :=
      measurable_fst Metric.isClosed_closedBall.measurableSet
    have h := hI.sub (hC.indicator hD)
    convert h using 1
    ext p
    change M₀ id p.1 p.2-((Prod.fst ⁻¹' Metric.closedBall (0:T) s₀ : Set (T×(U×E))).indicator
      (fun p ↦ M₀ (crossoverComplexClip R hR) p.1 p.2)) p=err p
    dsimp only [err]
    by_cases hs : p.1∈Metric.closedBall (0:T) s₀
    · rw [indicator_of_mem (show p∈Prod.fst ⁻¹' Metric.closedBall (0:T) s₀ from hs),indicator_of_mem hs]
    · rw [indicator_of_notMem (show p∉Prod.fst ⁻¹' Metric.closedBall (0:T) s₀ from hs),indicator_of_notMem hs]
  have he : Measurable e := (hE.enorm.comp measurable_swap).lintegral_prod_right'
  have hZero (p : U×E) (hp : p.2∉Cut p.1) : e p=0 := by
    have hM (f : ℂ→ℂ) (s : T) : M₀ f s p=0 := by
      unfold M₀ crossoverBulkRawSchurMark
      dsimp only
      rw [indicator_of_notMem hp,mul_zero]
    change (∫⁻ s,‖err (s,p)‖ₑ ∂η)=0
    have hz (s : T) : err (s,p)=0 := by
      by_cases hs : s∈Metric.closedBall (0:T) s₀ <;> simp [err,hM,hs]
    simp only [hz,enorm_zero,lintegral_zero]
  have hg : Measurable radial := ((Complex.measurable_re.comp
    (measurable_crossoverBulkShiftedScalarFirstTrace (k:=k) (l:=l) a)).exp).ennreal_ofReal
  have hAU : Measurable AU := by
    let read (p : U×E) : U×Y := (p.1,p.2.2.1)
    have hr : Measurable read := measurable_fst.prodMk (measurable_fst.comp (measurable_snd.comp measurable_snd))
    have hγ : Measurable γ := measurable_crossoverCompactDecodedChartIncrements.comp hZ
    have hv := (Complex.continuous_exp.measurable.comp
      (measurable_crossoverSchurShiftedRadialExponent_joint_anchor γ hγ a d W)).indicator (measurable_snd hA)
    exact hv.enorm.comp hr
  have hx : Measurable x := (ginibreFrameQuadraticReadoutEquiv (k+1) l).symm.measurable.comp
    (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hy : Measurable y := (measurable_ginibreClosedHeightReadout l).comp
    (measurable_fst.prodMk ((measurable_crossoverCompactDecodedChartIncrements.comp hZ).comp
      (measurable_fst.comp (measurable_snd.comp measurable_snd))))
  have ht (r₀ : ℝ) : Measurable (tail r₀) := by
    let read (p : U×E) : X×(J→M)×(J→U) := (x p,p.2.1,y p)
    have hr : Measurable read := hx.prodMk ((measurable_fst.comp measurable_snd).prodMk hy)
    change Measurable ((fun p : X×(J→M)×(J→U) ↦
      ginibreCanonicalSchurEnergyTail a z W r₀ p.1 p.2.1 p.2.2) ∘ read)
    exact (measurable_ginibreCanonicalSchurEnergyTail a z W r₀).comp hr
  have hBad : MeasurableSet bad := hx (measurableSet_crossoverPhysicalFrameHeightExit B)
  let : IsProbabilityMeasure H := inferInstanceAs (IsProbabilityMeasure (complexUnitaryHaar F))
  have hEq : (∫⁻ p,e p ∂N)=∫⁻ p,radial p.2.1*e p ∂P :=
    lintegral_retained_schur_restrict_tilt H μ ν κ hg
      (measurableSet_ginibreScalarWishartTube δR) (measurableSet_crossoverRetainedAngularChart δU)
      e he (hOn.mono fun p hp he₀ ↦ hp (by by_contra hm; exact he₀ (hZero p hm)))
  have hPoint (q : ℝ) : ∀ᵐ p ∂P,
      (p.2∈Cut p.1 → ∀ s,W*ginibreRingPhysicalSchurCost (x p) ((σ:ℂ) • schurFlagUpperOfSpectral d s)<q →
        s∈Metric.closedBall 0 s₀ ∧ ‖crossoverBulkPhysicalBorderDeterminant a z (x p) (y p) p.2.1 W
          (Matrix.diagonal d) (schurFlagUpperOfSpectral d s)‖≤R) →
        radial p.2.1*e p≤AU p*tail q p := by
    filter_upwards [hKeep] with p hp hp'
    by_cases hmem : p.2∈Cut p.1
    · obtain ⟨hHerm,hIn,hG,hG₀⟩ := hp hmem
      have hI := lintegral_crossoverBulkRawSchurMark_clipping_error_le_energyTail
        Z b hW hL a ha d hd p.1 p.2 hHerm hmem q s₀ hR hG hG₀ (hp' hmem)
      simpa only [indicator_of_mem hIn,AU,tail] using hI
    · rw [hZero p hmem,mul_zero]
      exact zero_le
  have hG : ∀ᵐ p ∂P.restrict badᶜ,radial p.2.1*e p≤AU p*tail r p := by
    rw [ae_restrict_iff' hBad.compl]
    filter_upwards [hPoint r,hGood] with p hp hq hNot
    exact hp (fun hin ↦ hq hin hNot)
  have hB : ∀ᵐ p ∂P.restrict bad,radial p.2.1*e p≤AU p*tail 0 p :=
    ae_mono Measure.restrict_le_self ((hPoint 0).mono fun p hp ↦
      hp (fun _ s hs ↦ (not_lt_of_ge (mul_nonneg hW.le (ginibreRingPhysicalSchurCost_nonneg _ _)) hs).elim))
  rw [lintegral_prod_symm' _ hE.enorm,hEq]
  exact lintegral_le_of_good_and_bad_schur_moments P hBad hAU (ht r) (ht 0) hG hB hK₂ hH₂ hK₄ hH₄

end NHBandPoisson
