module

public import NHBandPoisson.CrossoverBulkCompactChartData
public import NHBandPoisson.CrossoverBulkCompactWeightedTightness
public import NHBandPoisson.CrossoverSourceCompactWindingPressure
public import NHBandPoisson.CrossoverSourceCompactWeightedEvents
public import NHBandPoisson.CrossoverCenterAngularChartEnergy
public import NHBandPoisson.GinibreWeightedAngularChart

/-! The compact path and winding limits hold on the nonlinear decoder
used in the bulk determinant. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology Matrix.Norms.Operator BoundedContinuousFunction NNReal

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "V[" k "," l "]" => (J[l]×(Fin k×Fin k)→ℝ)
local notation "Path[" k "]" => C(unitInterval,EuclideanSpace ℂ (Fin k×Fin k))

set_option maxHeartbeats 11500000 in
theorem exists_tendsto_crossoverBulkCompactReferencePathTests_with_tightness
    (k : ℕ) (hk : 0<k) {qMax q₀ τ : ℝ} (hMax : 0≤qMax) (hMax₁ : qMax<1)
    (hq₀ : q₀∈Icc (0:ℝ) qMax) (hτ : 0<τ)
    (q : ℕ→ℝ) (hq : Tendsto q atTop (𝓝 q₀)) (hRange : ∀ n,q n∈Icc (0:ℝ) qMax)
    (L : ℕ→ℕ) (hL : Tendsto L atTop atTop)
    (t W : ℕ→ℝ) (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0)) (hW : ∀ n,0<W n)
    (hScale : ∀ n,W n*(2*(1-q n)/3)*t n=1)
    (hRatio : Tendsto (fun n ↦ ((1+L n+1:ℕ):ℝ)/W n) atTop (𝓝 τ)) :
    let l n := 1+L n
    let Ω n := J[l n]→G[k]
    let ν n := ginibreSpectralHeatBridge k (t n) (l n)
    let T := τ/(2*(1-q₀)/3)
    let S := (2*(1-q₀)/3)⁻¹
    let hT : 0<T := div_pos hτ (by linarith only [hq₀.2,hMax₁])
    ∀ {ε : ℝ},0<ε → ∀ (ζ : G[k]→M[k]) (Z : ∀ n,Ω n→V[k,l n]),
      CrossoverBulkCompactChartData k l q ε ζ Z → (∀ n,Measurable (Z n)) →
    let A n : Set (Ω n) := {u | ∀ i,ginibreAngularStepEnergy (u i)<ε}
    let U n (u : Ω n) := crossoverCompactChartLogAmplitude (t n) (W n) (q n) (Z n u) (ζ ∘ u) u
    let w n := (A n).indicator (Real.exp ∘ U n)
    let φ n (u : Ω n) := (ginibreCyclicOrdinaryAngularAction (finRotate (l n+1)).symm (W n) (q n)
      (ginibreCyclicCoordinateMatrix (Z n u))).im
    let Y n (u : Ω n) := crossoverCompactBridgeInterpolatedPath (l n) (crossoverCompactDecodedChartIncrements (Z n u))
    (∀ n,Measurable (w n)) → ∀ {D : ℝ},0≤D →
    (∀ᶠ n in atTop,Integrable (fun x ↦ (w n x)^2) (ν n) ∧ (∫ x,(w n x)^2 ∂ν n)≤D) →
    ∃ (σ : ℝ≥0) (B : ProbabilityMeasure Path[k]),
      crossoverCompactBridgeHasSchedules k hT B ∧
      (∀ᵐ x ∂(B:Measure Path[k]),x∈crossoverSourceCompactBasedLoopSet k) ∧
      (∀ ε>0,∃ K : Set Path[k],IsCompact K ∧
        ∀ᶠ n in atTop,(∫ u in (Y n) ⁻¹' Kᶜ,w n u ∂ν n)≤ε) ∧
      ∀ (a : ℕ→ℂ), (∀ᶠ n in atTop,‖a n‖<1) → ∀ f : BoundedContinuousFunction Path[k] ℂ,
        Tendsto (fun n ↦ ∫ u,(w n u:ℂ)*compactPhaseCharacter 1 (φ n u)*f (Y n u)*
          crossoverSourceCompactFlatPhase (a n) (Z n u) ∂ν n) atTop
          (𝓝 ((Real.exp (crossoverCompactLogAmplitudeLimit k T S q₀-τ*(σ:ℝ)/2):ℂ)*
            (∫ x,f x*crossoverSourceCompactWindingSignTest k k x ∂(B:Measure Path[k])))) := by
  intro l Ω ν T S hT ε hε ζ Z hChart hZ A U w φ Y hw D hD hW₂
  obtain ⟨R,hR,hAgree⟩ := hChart.exists_eq_on_small_steps_of_regular hk hMax hMax₁ l q hRange ζ Z hε
  obtain ⟨ε₀,ζ₀,Z₀,σ,B,hε₀,_,hZ₀,hLog,hTr,hBound,_,hB,hLoop,hLimit⟩ :=
    exists_tendsto_crossoverCompactBridge_windingPressureTests_on_regularChart_withRadius
      k hk hMax hMax₁ hq₀ hτ hR q hq hRange L hL t W ht ht₀ hW hScale hRatio
  obtain ⟨e,he,heε,he₀,hEq⟩ := hAgree ζ₀ Z₀ hε₀ hLog hTr hBound
  let C (n : ℕ) : Set (Ω n) := {u | ∀ i,ginibreAngularStepEnergy (u i)<e}
  have hC n : MeasurableSet (C n) := measurableSet_ginibreAngularSmallStepChart e
  let : ∀ n,IsProbabilityMeasure (ν n) := fun n ↦ isProbabilityMeasure_ginibreSpectralHeatBridge _ (ht n) _
  have hl : Tendsto l atTop atTop := tendsto_atTop_mono (fun n ↦ Nat.le_add_left _ _) hL
  have hT₀ : Tendsto (fun n ↦ (l n+1:ℝ)*t n) atTop (𝓝 T) := by
    have hA : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ) := by
      simpa only [l,Nat.cast_add,Nat.cast_one] using hRatio
    have hq₁ n : q n<1 := (hRange n).2.trans_lt hMax₁
    have hq₀₁ : q₀<1 := hq₀.2.trans_lt hMax₁
    have hS : Tendsto (fun n ↦ (2*(1-q n)/3)⁻¹) atTop (𝓝 S) :=
      (((hq.const_sub 1).const_mul 2).div_const 3).inv₀ (by linarith only [hq₀₁])
    have hWS n : W n*t n=(2*(1-q n)/3)⁻¹ := by
      apply mul_right_cancel₀ (show 2*(1-q n)/3≠0 by linarith only [hq₁ n])
      rw [inv_mul_cancel₀ (by linarith only [hq₁ n])]
      linear_combination (norm := ring) hScale n
    have h := hA.mul (hS.congr fun n ↦ (hWS n).symm)
    have hST : τ*S=T := by simp only [T,S,div_eq_mul_inv]
    rw [hST] at h
    exact h.congr fun n ↦ by field_simp [(hW n).ne']
  have hOff : Tendsto (fun n ↦ (ν n).real (C n)ᶜ) atTop (𝓝 0) := by
    refine (tendsto_measureReal_crossoverCompactBridge_exit_zero k hT he l t ht ht₀ hT₀ hl).congr fun n ↦ ?_
    congr 1
    ext u
    change (∃ i, e≤ginibreAngularStepEnergy (u i)) ↔ ¬∀ i,ginibreAngularStepEnergy (u i)<e
    simp only [not_forall,not_lt]
  have hNonneg (n : ℕ) (u : Ω n) : 0≤w n u := indicator_nonneg (fun _ _ ↦ Real.exp_nonneg _) u
  have hOffW := tendsto_integral_crossoverSource_weighted_event_zero ν w hw hNonneg (fun n ↦ (C n)ᶜ) hD hW₂ hOff
  have hWI : ∀ᶠ n in atTop,Integrable (w n) (ν n) := hW₂.mono fun n hn ↦
    ((memLp_two_iff_integrable_sq_norm (hw n).aestronglyMeasurable).mpr
      (by simpa only [Real.norm_of_nonneg (hNonneg n _)] using hn.1)).integrable (by norm_num)
  have hY n : Measurable (Y n) := (measurable_crossoverCompactBridgeInterpolatedPath _).comp
    (measurable_crossoverCompactDecodedChartIncrements.comp (hZ n))
  refine ⟨σ,B,hB,hLoop,?_,fun a ha f ↦ ?_⟩
  · let W₀ n := (C n).indicator (fun u ↦ Real.exp
      (crossoverCompactChartLogAmplitude (t n) (W n) (q n) (Z₀ n u) (ζ₀ ∘ u) u))
    let Y₀ n (u : Ω n) := crossoverCompactBridgeInterpolatedPath (l n)
      (crossoverCompactDecodedChartIncrements (Z₀ n u))
    have hY₀ n : Measurable (Y₀ n) := (measurable_crossoverCompactBridgeInterpolatedPath _).comp
      (measurable_crossoverCompactDecodedChartIncrements.comp (hZ₀ n))
    obtain ⟨_,_,hW₀,hTight⟩ := (hLimit e he he₀).2.2
    have hWnonneg n (u : Ω n) : 0≤W₀ n u := indicator_nonneg (fun _ _ ↦ Real.exp_nonneg _) u
    refine exists_crossoverCompactWeightedTightness_of_chart_agreement ν Y Y₀ hY hY₀ C hC
      w W₀ hNonneg hWnonneg (fun n u hu ↦ ?_) (hWI.and (hW₀.mono fun _ h ↦ h.1)) hOffW hTight
    obtain ⟨hζEq,hZEq⟩ := hEq n u hu
    have hAu : u∈A n := fun i ↦ (hu i).trans_le heε
    have hWu : w n u=Real.exp (U n u) := Set.indicator_of_mem hAu _
    simp only [Y,Y₀,W₀,hZEq,hζEq,hWu,U,indicator_of_mem hu,Function.comp_apply,and_self]
  · let H (n : ℕ) (u : Ω n) := (w n u:ℂ)*compactPhaseCharacter 1 (φ n u)*f (Y n u)*
      crossoverSourceCompactFlatPhase (a n) (Z n u)
    let H₀ (n : ℕ) (u : Ω n) := (Real.exp
        (crossoverCompactChartLogAmplitude (t n) (W n) (q n) (Z₀ n u) (ζ₀ ∘ u) u):ℂ)*
      compactPhaseCharacter 1 ((ginibreCyclicOrdinaryAngularAction (finRotate (l n+1)).symm (W n) (q n)
        (ginibreCyclicCoordinateMatrix (Z₀ n u))).im)*
      f (crossoverCompactBridgeInterpolatedPath (l n) (crossoverCompactDecodedChartIncrements (Z₀ n u)))*
      crossoverSourceCompactFlatPhase (a n) (Z₀ n u)
    have hE n (u : Ω n) (hu : u∈C n) : H₀ n u=H n u := by
      obtain ⟨hζEq,hZEq⟩ := hEq n u hu
      have hAu : u∈A n := fun i ↦ (hu i).trans_le heε
      have hWu : w n u=Real.exp (U n u) := Set.indicator_of_mem hAu _
      simp only [H₀,H,hZEq,hζEq,hWu,U,φ,Y]
    have hClip := (((hLimit e he he₀).1 a ha) f).congr fun n ↦
      setIntegral_congr_fun (hC n) (hE n)
    have hH n : Measurable (H n) := by
      have hφ : Measurable (φ n) := Complex.measurable_im.comp
        ((measurable_ginibreCyclicOrdinaryAngularAction _ _ _).comp
          (measurable_crossoverCenterAngularChartMatrix (hZ n)))
      exact (((Complex.continuous_ofReal.measurable.comp (hw n)).mul
        ((measurable_compactPhaseCharacter 1).comp hφ)).mul (f.continuous.measurable.comp (hY n))).mul
        ((measurable_crossoverSourceCompactFlatPhase (a n)).comp (hZ n))
    have hDisk : ∀ᶠ n in atTop,IsUnit (ginibreFlatAugmentedSiteEdge (l n+1) (a n)).det :=
      ha.mono fun n hn ↦ by
        have hq : ‖a n‖^2<1 := by
          simpa only [one_pow] using (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mpr hn
        exact (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le (l n) (a n) (sub_pos.mpr hq) le_rfl).1
    have hDom : ∀ᶠ n in atTop,∀ u,‖H n u‖≤‖f‖*w n u := by
      filter_upwards [hDisk] with n hn u
      simp only [H,norm_mul,Complex.norm_real,Real.norm_of_nonneg (hNonneg n u),
        norm_compactPhaseCharacter,norm_crossoverSourceCompactFlatPhase _ _ hn,mul_one]
      exact (mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (hNonneg n u)).trans_eq (mul_comm _ _)
    have hHI : ∀ᶠ n in atTop,Integrable (H n) (ν n) := by
      filter_upwards [hWI,hDom] with n hn hm
      exact (hn.const_mul ‖f‖).mono' (hH n).aestronglyMeasurable (.of_forall hm)
    have hOut : Tendsto (fun n ↦ ∫ u in (C n)ᶜ,H n u ∂ν n) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_
        (by simpa only [mul_zero] using hOffW.const_mul ‖f‖)
      filter_upwards [hWI,hHI,hDom] with n hn hi hm
      refine (norm_integral_le_integral_norm _).trans ((integral_mono hi.norm.restrict
        (hn.const_mul ‖f‖).restrict hm).trans_eq ?_)
      exact integral_const_mul ‖f‖ (w n)
    have h := hClip.add hOut
    simp only [add_zero] at h
    refine h.congr' ?_
    filter_upwards [hHI] with n hn
    exact integral_add_compl (hC n) hn

theorem exists_tendsto_crossoverBulkCompactReferencePathTests
    (k : ℕ) (hk : 0<k) {qMax q₀ τ : ℝ} (hMax : 0≤qMax) (hMax₁ : qMax<1)
    (hq₀ : q₀∈Icc (0:ℝ) qMax) (hτ : 0<τ)
    (q : ℕ→ℝ) (hq : Tendsto q atTop (𝓝 q₀)) (hRange : ∀ n,q n∈Icc (0:ℝ) qMax)
    (L : ℕ→ℕ) (hL : Tendsto L atTop atTop)
    (t W : ℕ→ℝ) (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0)) (hW : ∀ n,0<W n)
    (hScale : ∀ n,W n*(2*(1-q n)/3)*t n=1)
    (hRatio : Tendsto (fun n ↦ ((1+L n+1:ℕ):ℝ)/W n) atTop (𝓝 τ)) :
    let l n := 1+L n
    let Ω n := J[l n]→G[k]
    let ν n := ginibreSpectralHeatBridge k (t n) (l n)
    let T := τ/(2*(1-q₀)/3)
    let S := (2*(1-q₀)/3)⁻¹
    let hT : 0<T := div_pos hτ (by linarith only [hq₀.2,hMax₁])
    ∀ {ε : ℝ},0<ε → ∀ (ζ : G[k]→M[k]) (Z : ∀ n,Ω n→V[k,l n]),
      CrossoverBulkCompactChartData k l q ε ζ Z → (∀ n,Measurable (Z n)) →
    let A n : Set (Ω n) := {u | ∀ i,ginibreAngularStepEnergy (u i)<ε}
    let U n (u : Ω n) := crossoverCompactChartLogAmplitude (t n) (W n) (q n) (Z n u) (ζ ∘ u) u
    let w n := (A n).indicator (Real.exp ∘ U n)
    let φ n (u : Ω n) := (ginibreCyclicOrdinaryAngularAction (finRotate (l n+1)).symm (W n) (q n)
      (ginibreCyclicCoordinateMatrix (Z n u))).im
    let Y n (u : Ω n) := crossoverCompactBridgeInterpolatedPath (l n) (crossoverCompactDecodedChartIncrements (Z n u))
    (∀ n,Measurable (w n)) → ∀ {D : ℝ},0≤D →
    (∀ᶠ n in atTop,Integrable (fun x ↦ (w n x)^2) (ν n) ∧ (∫ x,(w n x)^2 ∂ν n)≤D) →
    ∃ (σ : ℝ≥0) (B : ProbabilityMeasure Path[k]),
      crossoverCompactBridgeHasSchedules k hT B ∧
      (∀ᵐ x ∂(B:Measure Path[k]),x∈crossoverSourceCompactBasedLoopSet k) ∧
      ∀ (a : ℕ→ℂ), (∀ᶠ n in atTop,‖a n‖<1) → ∀ f : BoundedContinuousFunction Path[k] ℂ,
        Tendsto (fun n ↦ ∫ u,(w n u:ℂ)*compactPhaseCharacter 1 (φ n u)*f (Y n u)*
          crossoverSourceCompactFlatPhase (a n) (Z n u) ∂ν n) atTop
          (𝓝 ((Real.exp (crossoverCompactLogAmplitudeLimit k T S q₀-τ*(σ:ℝ)/2):ℂ)*
            (∫ x,f x*crossoverSourceCompactWindingSignTest k k x ∂(B:Measure Path[k])))) := by
  intro l Ω ν T S hT ε hε ζ Z hChart hZ A U w φ Y hw D hD hW₂
  obtain ⟨σ,B,hB,hLoop,_,hTest⟩ :=
    exists_tendsto_crossoverBulkCompactReferencePathTests_with_tightness
      k hk hMax hMax₁ hq₀ hτ q hq hRange L hL t W ht ht₀ hW hScale hRatio hε ζ Z
      hChart hZ hw hD hW₂
  exact ⟨σ,B,hB,hLoop,hTest⟩

end NHBandPoisson
