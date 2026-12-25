module

public import NHBandPoisson.CrossoverBulkMicroscopicSchurTail
public import NHBandPoisson.CrossoverBulkRawSchurMark
public import NHBandPoisson.CrossoverBulkPhysicalSchurFactorization
public import NHBandPoisson.CrossoverBulkRetainedBorderBound

/-! At fixed exterior coordinates the error from simultaneous strict
coordinate and determinant truncation is bounded by the exact absolute Schur tail. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin (k+1)
local notation "J" => Fin (l+1)
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F
local notation "T" => FlagLowerEntry (k+1)→ℂ
local notation "V" => J×(F×F)→ℝ
local notation "Y" => HermitianMatrixCoordinates (k+1)
local notation "E[" Ω "]" => (J→M)×(Ω×(Fin l→Y))

set_option maxHeartbeats 3500000 in
theorem lintegral_crossoverBulkRawSchurMark_clipping_error_le_energyTail
    {Ω : Type*} (Z : Ω→V) (b : ℝ) {W : ℝ} (hW : 0<W) (hL : 3≤l+1)
    (a : ℂ) (ha : ‖a‖^2<1) (d : F→ℂ) (hd : (Matrix.diagonal d).trace=0)
    (u : U) (p : E[Ω]) (hHerm : ∀ i,(p.1 i).IsHermitian)
    (hCut : p∈crossoverBulkRetainedNormalizedChart (fun _ : Ω ↦ u) Z b)
    (r s₀ : ℝ) {R : ℝ} (hR : 0<R) :
    let σ := (Real.sqrt ((l+1:ℝ)*W))⁻¹
    let z (i : F) := a+(σ:ℂ)*d i
    let x := (ginibreFrameQuadraticReadoutEquiv (k+1) l).symm p.2.2
    let γ := crossoverCompactDecodedChartIncrements (Z p.2.1)
    let y := ginibreClosedHeightReadout u γ
    let G := crossoverBulkPhysicalShiftedRadialDeterminant (fun _ : Ω ↦ u) Z a
    let AU := Complex.exp (crossoverSchurShiftedRadialExponent a d W
      (fun i : J ↦ u*ginibreGroupIntervalProduct γ 0 i.val))
    let radial := ENNReal.ofReal (Real.exp (crossoverBulkShiftedScalarFirstTrace a p.1).re)
    let border (s : T) := crossoverBulkPhysicalBorderDeterminant a z x y p.1 W
      (Matrix.diagonal d) (schurFlagUpperOfSpectral d s)
    let M₀ (f : ℂ→ℂ) (s : T) := crossoverBulkRawSchurMark Z b W a d (schurFlagUpperOfSpectral d s) f (u,p)
    IsUnit (G z p) → IsUnit (G (fun _ ↦ a) p) →
    (∀ s,W*ginibreRingPhysicalSchurCost x ((σ:ℂ) • schurFlagUpperOfSpectral d s)<r →
      s∈Metric.closedBall 0 s₀ ∧ ‖border s‖≤R) →
    radial*(∫⁻ s,‖M₀ id s-(Metric.closedBall 0 s₀).indicator
        (M₀ (crossoverComplexClip R hR)) s‖ₑ ∂crossoverMicroscopicStrictSchurMeasure k)≤
      ‖AU‖ₑ*ginibreCanonicalSchurEnergyTail a z W r x p.1 y := by
  intro σ z x γ y G AU radial border M₀ hG hG₀ hBound
  let ρ := Real.exp (crossoverBulkShiftedScalarFirstTrace a p.1).re
  let v := compactPhaseCharacter 1 (ginibreCyclicOrdinaryAngularAction (finRotate (l+1)).symm W (‖a‖^2)
    (ginibreCyclicCoordinateMatrix (Z p.2.1))).im
  let Q := G z p/G (fun _ ↦ a) p
  let φ := Complex.exp (crossoverBulkScalarAngularPhase u (Z p.2.1))
  let S := crossoverBulkNormalizedScalarFactor a (ginibreFrameClosedTangentField x) u (Z p.2.1) p.1
  let P (s : T) : ℂ := Real.exp (crossoverSourcePositiveShiftedExponent W a (schurFlagUpperOfSpectral d s) x)
  let β (s : T) := P s*Q*(ρ:ℂ)*φ*S
  let f (s : T) := ginibreCanonicalShiftedSchurIntegrand a z W x p.1 y ((σ:ℂ) • s)
  let μ := crossoverMicroscopicStrictSchurMeasure k
  let D : Set T := Metric.closedBall 0 s₀
  have hS : ginibreFrameCloseCoordinates p.2.2=ginibreFrameClosedTangentField x := by
    let e := ginibreFrameQuadraticReadoutEquiv (k+1) l
    exact congrArg ginibreFrameCloseCoordinates (e.apply_symm_apply p.2.2).symm
  have hMark (g : ℂ→ℂ) (s : T) :
      (ρ:ℂ)*M₀ g s=(v*AU)*(β s*g (border s)) := by
    unfold M₀ crossoverBulkRawSchurMark
    dsimp only
    rw [indicator_of_mem hCut,hS]
    change (ρ:ℂ)*(((v*(Q*(AU*P s))*φ)*g (border s))*S)=_
    unfold β
    ring
  have hExact (s : T) : β s*border s=f s := by
    symm
    exact ginibreCanonicalShiftedSchurIntegrand_eq_bulkPhysicalFactors hL a ha d hd W x p.1 hHerm
      u (Z p.2.1) s hG hG₀
  let A : Set T := {s | r≤W*ginibreRingPhysicalSchurCost x ((σ:ℂ) • schurFlagUpperOfSpectral d s)}
  let w (s : T) : ℝ≥0∞ := ‖f s‖ₑ
  have hA : MeasurableSet A := by
    let read (s : T) := (x,(σ:ℂ) • schurFlagUpperOfSpectral d s)
    have hRead : Measurable read := measurable_const.prodMk
      ((continuous_schurFlagUpperOfSpectral.measurable.comp
        (measurable_const.prodMk measurable_id)).const_smul (σ:ℂ))
    let cost (q : (GinibreHermitianComponent (k+1)→RingIncrements (l+1))×M) :=
      ginibreRingPhysicalSchurCost q.1 q.2
    have hc : Measurable cost := measurable_ginibreRingPhysicalSchurCost
    exact measurableSet_le measurable_const ((hc.comp hRead).const_mul W)
  have hρ : ‖(ρ:ℂ)‖ₑ=radial := by
    rw [← ofReal_norm,Complex.norm_real,Real.norm_of_nonneg (Real.exp_nonneg _)]
  have hv : ‖v‖ₑ=1 := by rw [← ofReal_norm,norm_compactPhaseCharacter,ENNReal.ofReal_one]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (lintegral_mono (g := fun s ↦ ‖AU‖ₑ*A.indicator w s) fun s ↦ ?_).trans_eq ?_
  · change radial*‖M₀ id s-D.indicator (M₀ (crossoverComplexClip R hR)) s‖ₑ≤‖AU‖ₑ*A.indicator w s
    rw [← hρ,← enorm_mul,mul_sub,hMark]
    by_cases hs : s∈A
    · rw [indicator_of_mem hs]
      by_cases hs' : s∈D
      · rw [indicator_of_mem hs',hMark,← mul_sub,← mul_sub,enorm_mul,enorm_mul,hv,one_mul]
        apply mul_le_mul' le_rfl
        unfold w
        change ‖β s*(id (border s)-crossoverComplexClip R hR (border s))‖ₑ≤‖f s‖ₑ
        rw [← hExact]
        have hE : ‖id (border s)-crossoverComplexClip R hR (border s)‖ₑ≤‖border s‖ₑ := by
          simp only [← ofReal_norm, id_eq]
          apply ENNReal.ofReal_le_ofReal
          simpa only [sub_zero] using
            (norm_sub_crossoverComplexClip_le_of_norm_le (f:=border s) (g:=0) hR (by simpa using hR.le))
        simpa only [enorm_mul] using mul_le_mul' (b := ‖β s‖ₑ) le_rfl hE
      · rw [indicator_of_notMem hs',mul_zero,sub_zero,id_eq,hExact,enorm_mul,enorm_mul,hv,one_mul]
    · have hb := hBound s (lt_of_not_ge hs)
      rw [indicator_of_notMem hs,indicator_of_mem hb.1,hMark]
      simp only [id_eq,crossoverComplexClip_eq_self_of_norm_le hR hb.2,sub_self,enorm_zero,mul_zero,le_refl]
  · rw [lintegral_const_mul' _ _ (enorm_ne_top),lintegral_indicator hA]
    congr 1
    simpa only [ofReal_norm] using (ginibreCanonicalSchurEnergyTail_eq_microscopic a d hW r x p.1 y).symm

end NHBandPoisson
