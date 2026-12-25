module

public import NHBandPoisson.CrossoverSourceCompactWindingWeighted
public import NHBandPoisson.CrossoverSourceCompactWeightedPathTightness
public import NHBandPoisson.CrossoverCompactBridgePressure
public import NHBandPoisson.CrossoverSourceCompactMarkedComparison

/-! Compact pressure tests with the exact finite linear angular phase converge
to the determinant winding sign times the compact bridge test. -/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Topology NNReal Matrix.Norms.Operator

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "P[" k "]" => C(unitInterval,EuclideanSpace ℂ (Fin k×Fin k))
local notation "V[" k "," l "]" => (Fin (l+1)×(Fin k×Fin k)→ℝ)

set_option maxHeartbeats 20000000 in
theorem exists_tendsto_crossoverCompactBridge_windingPressureTests_on_regularChart_withRadius
    (k : ℕ) (hk : 0<k) {qMax q₀ τ : ℝ} (hqMax₀ : 0≤qMax) (hqMax₁ : qMax<1)
    (hq₀ : q₀∈Icc (0:ℝ) qMax) (hτ : 0<τ) {RMax : ℝ} (hRMax : 0<RMax)
    (q : ℕ→ℝ) (hq : Tendsto q atTop (𝓝 q₀)) (hRange : ∀ n,q n∈Icc (0:ℝ) qMax)
    (L : ℕ→ℕ) (hL : Tendsto L atTop atTop)
    (t W : ℕ→ℝ) (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0)) (hW : ∀ n,0<W n)
    (hScale : ∀ n,W n*(2*(1-q n)/3)*t n=1)
    (hRatio : Tendsto (fun n ↦ ((1+L n+1:ℕ):ℝ)/W n) atTop (𝓝 τ)) :
    let l n := 1+L n
    let Ω n := Fin (l n+1)→G[k]
    let ν n := ginibreSpectralHeatBridge k (t n) (l n)
    let T := τ/(2*(1-q₀)/3)
    let S := (2*(1-q₀)/3)⁻¹
    let hT : 0<T := div_pos hτ (by linarith only [hq₀.2,hqMax₁])
    ∃ (ε₀ : ℝ) (ζ : G[k]→M[k]) (X : ∀ n,Ω n→V[k,l n])
      (σ : ℝ≥0) (B : ProbabilityMeasure P[k]),
      0<ε₀ ∧ Measurable ζ ∧ (∀ n,Measurable (X n)) ∧
      (∀ u,ginibreAngularStepEnergy u<ε₀ → ζ u=ginibreHermitianLogNear u.val) ∧
      (∀ n (u : Ω n),
        let p := (finRotate (l n+1)).symm
        let a := ginibreAngularIncrementWeight (q n)
        ginibreCyclicCoordinateTransfer p a (1-a) (X n u)=ginibreCyclicCoordinateEncode (ζ ∘ u)) ∧
      (∀ n (u : Ω n) i,‖ginibreCyclicCoordinateMatrix (X n u) i‖≤RMax) ∧
      (q₀=0 → crossoverCompactLogAmplitudeLimit k T S q₀-τ*(σ:ℝ)/2=
        τ*((-14*(k:ℝ)^3+7*(k:ℝ))/48+(k:ℝ)^3/2)) ∧
      crossoverCompactBridgeHasSchedules k hT B ∧
      (∀ᵐ p ∂(B:Measure P[k]),p∈crossoverSourceCompactBasedLoopSet k) ∧
      ∀ ε : ℝ,0<ε → ε≤ε₀ →
      let A n : Set (Ω n) := {u | ∀ i,ginibreAngularStepEnergy (u i)<ε}
      let Z n (u : Ω n) :=
        crossoverCompactChartLogAmplitude (t n) (W n) (q n) (X n u) (ζ ∘ u) u
      let φ n (u : Ω n) :=
        (ginibreCyclicOrdinaryAngularAction (finRotate (l n+1)).symm (W n) (q n)
          (ginibreCyclicCoordinateMatrix (X n u))).im
      let Y n (u : Ω n) := crossoverCompactBridgeInterpolatedPath (l n)
        (crossoverCompactDecodedChartIncrements (X n u))
      let w n := (A n).indicator (Real.exp ∘ Z n)
      (∀ (a : ℕ→ℂ), (∀ᶠ n in atTop,‖a n‖<1) → ∀ f : BoundedContinuousFunction P[k] ℂ,
        Tendsto (fun n ↦ ∫ u in A n,(Real.exp (Z n u):ℂ)*compactPhaseCharacter 1 (φ n u)*
          f (Y n u)*crossoverSourceCompactFlatPhase (a n) (X n u) ∂ν n) atTop
          (𝓝 ((Real.exp (crossoverCompactLogAmplitudeLimit k T S q₀-τ*(σ:ℝ)/2):ℂ)*
            (∫ p,f p*crossoverSourceCompactWindingSignTest k k p ∂(B:Measure P[k]))))) ∧
      (∀ n,Measurable (w n)) ∧
      (∃ C≥0,
        (∀ᶠ n in atTop,Integrable (w n) (ν n) ∧ (∫ u,w n u ∂ν n)≤C) ∧
        ∀ ε>0,∃ K : Set P[k],IsCompact K ∧
          ∀ᶠ n in atTop,(∫ u in (Y n) ⁻¹' Kᶜ,w n u ∂ν n)≤ε) := by
  intro l Ω ν T S hT
  obtain ⟨R₀,hR₀,hInj⟩ := exists_ginibreCyclicCoordinateTransfer_regular (k:=k) hk hqMax₀ hqMax₁
    (show 0<(1:ℝ) by norm_num)
  let R := min R₀ RMax
  have hR : 0<R := lt_min hR₀ hRMax
  let c n := 2*(1-q n)/3
  have hc (n : ℕ) : 0<c n := by unfold c; linarith only [(hRange n).2,hqMax₁]
  have hc₀ : 0<2*(1-q₀)/3 := by linarith only [hq₀.2,hqMax₁]
  have hcLim : Tendsto c atTop (𝓝 (2*(1-q₀)/3)) := ((hq.const_sub 1).const_mul 2).div_const 3
  have hWidth : Tendsto (fun n ↦ W n*t n) atTop (𝓝 S) := by
    refine (hcLim.inv₀ hc₀.ne').congr fun n ↦ ?_
    symm
    apply mul_left_cancel₀ (hc n).ne'
    rw [mul_inv_cancel₀ (hc n).ne']
    calc
      c n*(W n*t n)=W n*c n*t n := by ring
      _=1 := hScale n
  have hTime : Tendsto (fun n ↦ (L n+2:ℝ)*t n) atTop (𝓝 T) := by
    have h := hRatio.mul hWidth
    rw [show τ*S=T by simp [S,T,div_eq_mul_inv]] at h
    refine h.congr fun n ↦ ?_
    push_cast
    field_simp [(hW n).ne']
    ring
  have hHeatScale (n : ℕ) : W n*(1-q n)/3=(2*t n)⁻¹ := by
    have hPos : 0<2*t n := mul_pos (by norm_num) (ht n)
    apply mul_right_cancel₀ hPos.ne'
    rw [inv_mul_cancel₀ hPos.ne']
    calc
      _=W n*(2*(1-q n)/3)*t n := by ring
      _=1 := hScale n
  obtain ⟨εw,η,Xw,Bw,hεw,_,hXw,hNearw,hRadw,hTrw,_,hWeakw,hWinding⟩ :=
    exists_crossoverSourceCompact_actualWindingSign_weighted_on_regularChart
      k hk hT hqMax₀ hqMax₁ hR L hL t W q ht ht₀ hW hTime hWidth hHeatScale hRange
  obtain ⟨εp,ζ,X,σ,B,hεp,hζ,_,hX,hNear,hTr,hRad,_,_,hPressure,hB,hTest⟩ :=
    exists_tendsto_crossoverCompactBridge_weightedPathTests_on_radius_with_pressure k hk
      hqMax₀ hqMax₁ hq₀ hτ hR q hq hRange L hL t W ht ht₀ hW hScale hRatio
  obtain ⟨B₀,hB₀,hSupport₀,_⟩ := exists_crossoverCompactBridgeLoopLimit k hk hT
  have hSupport : ∀ᵐ p ∂(B:Measure P[k]),p∈crossoverSourceCompactBasedLoopSet k := by
    rw [← eq_of_crossoverCompactBridgeHasSchedules k hT hB₀ hB]
    exact hSupport₀
  refine ⟨min εw εp,ζ,X,σ,B,lt_min hεw hεp,hζ,hX,
    (fun u hu ↦ (hNear u (hu.trans_le (min_le_right _ _))).1),hTr,
    (fun n u i ↦ (hRad n u i).trans (min_le_right _ _)),hPressure,hB,hSupport,?_⟩
  intro ε hε hε₀ A Z φ Y w
  have hεw' : ε≤εw := hε₀.trans (min_le_left _ _)
  have hεp' : ε≤εp := hε₀.trans (min_le_right _ _)
  have hCharts (n : ℕ) (u : Ω n) (hu : u∈A n) : η ∘ u=ζ ∘ u ∧ Xw n u=X n u := by
    have hLog : η ∘ u=ζ ∘ u := by
      funext i
      exact (hNearw _ ((hu i).trans_le hεw')).trans (hNear _ ((hu i).trans_le hεp')).1.symm
    refine ⟨hLog,(hInj (l n) (q n) (hRange n)).1
      (fun i ↦ (hRadw n u i).trans (min_le_left _ _))
      (fun i ↦ (hRad n u i).trans (min_le_left _ _)) ?_⟩
    exact (hTrw n u).trans ((congrArg ginibreCyclicCoordinateEncode hLog).trans (hTr n u).symm)
  have hA (n : ℕ) : MeasurableSet (A n) := by
    rw [show A n=⋂ i : Fin (l n+1),{u : Ω n | ginibreAngularStepEnergy (u i)<ε} by
      ext u; simp [A]]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_lt (measurable_ginibreAngularStepEnergy.comp (measurable_pi_apply i)) measurable_const
  obtain ⟨⟨C,hC,hSqw⟩,hErrw⟩ := hWinding ε hε hεw'
  let Zw n (u : Ω n) := crossoverCompactChartLogAmplitude (t n) (W n) (q n) (Xw n u) (η ∘ u) u
  let ww n := (A n).indicator (Real.exp ∘ Zw n)
  have hEqW (n : ℕ) (u : Ω n) : ww n u=w n u := by
    by_cases hu : u∈A n
    · obtain ⟨hLog,hXeq⟩ := hCharts n u hu
      simp only [w,ww,Set.indicator_of_mem hu,Function.comp_apply,Z,Zw,hLog,hXeq]
    · simp only [w,ww,Set.indicator_of_notMem hu]
  have hSq : ∀ᶠ n in atTop,Integrable (fun u ↦ (w n u)^2) (ν n) ∧
      (∫ u,(w n u)^2 ∂ν n)≤C := by
    filter_upwards [hSqw] with n hn
    have hEq : (fun u ↦ (ww n u)^2)=(fun u ↦ (w n u)^2) :=
      funext fun u ↦ congrArg (fun x : ℝ ↦ x^2) (hEqW n u)
    change Integrable (fun u ↦ (ww n u)^2) (ν n) ∧
      (∫ u,(ww n u)^2 ∂ν n)≤C at hn
    rw [← hEq]
    exact hn
  have hZ (n : ℕ) : Measurable (Z n) :=
    measurable_crossoverCompactChartLogAmplitude_comp (t n) (W n) (q n)
      (X n) (fun u ↦ ζ ∘ u) id (hX n)
      (measurable_pi_iff.mpr fun i ↦ hζ.comp (measurable_pi_apply i)) measurable_id (hTr n)
  have hw (n : ℕ) : Measurable (w n) := (hZ n).exp.indicator (hA n)
  have hw₀ (n : ℕ) (u : Ω n) : 0≤w n u := by
    by_cases hu : u∈A n <;> simp [w,hu,Real.exp_nonneg]
  have hY (n : ℕ) : Measurable (Y n) :=
    (measurable_crossoverCompactBridgeInterpolatedPath _).comp
      (measurable_crossoverCompactDecodedChartIncrements.comp (hX n))
  let : ∀ n, IsProbabilityMeasure (ν n) := fun n ↦
    isProbabilityMeasure_ginibreSpectralHeatBridge k (ht n) (l n)
  have hIw : ∀ᶠ n in atTop,Integrable (w n) (ν n) := by
    filter_upwards [hSq] with n hn
    exact (hn.1.add (integrable_const (1:ℝ))).mono'
      (hw n).aestronglyMeasurable (.of_forall fun u ↦ by
        rw [Real.norm_of_nonneg (hw₀ n u)]
        change w n u≤(w n u)^2+1
        nlinarith only [sq_nonneg (w n u-1)])
  refine ⟨?_,hw,?_⟩
  · intro a ha f
    let a₀ n (u : Ω n) := crossoverSourceCompactFlatPhase (a n) (X n u)
    let s := crossoverSourceCompactWindingSignTest k k
    let b n (u : Ω n) := s (Y n u)
    let v n (u : Ω n) := compactPhaseCharacter 1 (φ n u)*f (Y n u)
    have hErrSet : Tendsto (fun n ↦ ∫ u in A n,Real.exp (Z n u)*‖a₀ n u-b n u‖ ∂ν n)
        atTop (𝓝 0) := by
      refine (hErrw a ha).congr fun n ↦ setIntegral_congr_fun (hA n) (fun u hu ↦ ?_)
      obtain ⟨hLog,hXeq⟩ := hCharts n u hu
      simp only [a₀,b,s,Y,Z,l,hLog,hXeq]
    have hmA (n : ℕ) : Measurable (a₀ n) := (measurable_crossoverSourceCompactFlatPhase _).comp (hX n)
    have hmB (n : ℕ) : Measurable (b n) := s.continuous.measurable.comp (hY n)
    have hv (n : ℕ) : Measurable (v n) := by
      have hφ : Measurable (φ n) := Complex.continuous_im.measurable.comp
        (measurable_crossoverCompactChartAction_comp (W n) (q n) (X n) (hX n))
      exact ((measurable_compactPhaseCharacter 1).comp hφ).mul (f.continuous.measurable.comp (hY n))
    have hB₁ (n : ℕ) (u : Ω n) : ‖b n u‖≤1 :=
      (s.norm_coe_le_norm _).trans (norm_crossoverSourceCompactWindingSignTest_le k k)
    have hV (n : ℕ) (u : Ω n) : ‖v n u‖≤‖f‖ := by
      simpa only [v,norm_mul,norm_compactPhaseCharacter,one_mul] using f.norm_coe_le_norm (Y n u)
    have hI : ∀ᶠ n in atTop,Integrable (w n) (ν n) ∧
        Integrable (fun u ↦ w n u*‖a₀ n u‖) (ν n) := by
      filter_upwards [hIw,ha] with n hIn hAn
      have hGap : 0<1-‖a n‖^2 := by
        nlinarith only [mul_pos (sub_pos.mpr hAn) (show 0<1+‖a n‖ by positivity)]
      have hG := (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le
        (l n) (a n) hGap le_rfl).1
      refine ⟨hIn,hIn.congr (.of_forall fun u ↦ ?_)⟩
      change w n u=w n u*‖crossoverSourceCompactFlatPhase (a n) (X n u)‖
      rw [norm_crossoverSourceCompactFlatPhase _ _ hG,mul_one]
    have hErr : Tendsto (fun n ↦ ∫ u,w n u*‖a₀ n u-b n u‖ ∂ν n) atTop (𝓝 0) := by
      refine hErrSet.congr fun n ↦ ?_
      rw [← integral_indicator (hA n)]
      apply integral_congr_ae
      exact .of_forall fun u ↦ by by_cases hu : u∈A n <;> simp [w,hu]
    have hLim := (hTest ε hε hεp' (f*s)).2.1
    have hLim' : Tendsto (fun n ↦ ∫ u,(w n u:ℂ)*v n u*b n u ∂ν n) atTop
        (𝓝 ((Real.exp (crossoverCompactLogAmplitudeLimit k T S q₀-τ*(σ:ℝ)/2):ℂ)*
          (∫ p,f p*s p ∂(B:Measure P[k])))) := by
      refine hLim.congr fun n ↦ ?_
      change (∫ u in A n,(Real.exp (Z n u):ℂ)*compactPhaseCharacter 1 (φ n u)*(f*s) (Y n u) ∂ν n) =
        ∫ u,(w n u:ℂ)*v n u*b n u ∂ν n
      rw [← integral_indicator (hA n)]
      apply integral_congr_ae
      exact .of_forall fun u ↦ by by_cases hu : u∈A n <;>
        simp [w,hu,v,b,BoundedContinuousFunction.mul_apply,mul_assoc]
    refine (tendsto_integral_crossoverSourceCompact_marked_of_weightedMean ν w hw hw₀
      a₀ b v hmA hmB hv hB₁ hV hI hErr hLim').congr fun n ↦ ?_
    rw [← integral_indicator (hA n)]
    apply integral_congr_ae
    exact .of_forall fun u ↦ by by_cases hu : u∈A n <;> simp [w,hu,v,a₀,mul_assoc]
  · let Yw n (u : Ω n) := crossoverCompactBridgeInterpolatedPath (l n)
      (crossoverCompactDecodedChartIncrements (Xw n u))
    have hYw (n : ℕ) : Measurable (Yw n) :=
      (measurable_crossoverCompactBridgeInterpolatedPath _).comp
        (measurable_crossoverCompactDecodedChartIncrements.comp (hXw n))
    let one (n : ℕ) (_ : Ω n) : ℂ := 1
    have hOne (n : ℕ) : Measurable (one n) := measurable_const
    have hI : ∀ᶠ n in atTop,Integrable (w n) (ν n) ∧
        Integrable (fun u ↦ w n u*‖one n u‖) (ν n) := by
      filter_upwards [hIw] with n hn
      exact ⟨hn,by simpa [one] using hn⟩
    have hErr : Tendsto (fun n ↦ ∫ u,w n u*‖one n u-one n u‖ ∂ν n) atTop (𝓝 0) := by
      simpa only [sub_self,norm_zero,mul_zero,integral_zero] using tendsto_const_nhds
    obtain ⟨M,hM,hMass,hTight⟩ := exists_crossoverSourceCompact_absoluteTightness_of_weightedMean
      ν Yw hYw hWeakw w hw hw₀ one one hOne hOne hC (B:=1)
      (fun _ _ ↦ by simp [one]) hSq hI hErr
    refine ⟨M,hM,hIw.and (hMass.mono fun n hn ↦ ?_),?_⟩
    · simpa [one] using hn
    · intro ε' hε'
      obtain ⟨K,hK,hTail⟩ := hTight ε' hε'
      refine ⟨K,hK,hTail.mono fun n hn ↦ ?_⟩
      rw [← integral_indicator (hYw n hK.isClosed.measurableSet.compl)] at hn
      rw [← integral_indicator (hY n hK.isClosed.measurableSet.compl)]
      refine le_trans (le_of_eq ?_) hn
      apply integral_congr_ae
      exact .of_forall fun u ↦ by
        by_cases hu : u∈A n
        · have hEq : Yw n u=Y n u := by
            simp only [Yw,Y,(hCharts n u hu).2]
          simp only [one,norm_one,mul_one]
          change Set.indicator ((Y n) ⁻¹' Kᶜ) (w n) u =
            Set.indicator ((Yw n) ⁻¹' Kᶜ) (w n) u
          by_cases hmem : Y n u∈K
          · have h₁ : u∉(Y n) ⁻¹' Kᶜ := fun h ↦ h hmem
            have h₂ : u∉(Yw n) ⁻¹' Kᶜ := fun h ↦ h (hEq.symm ▸ hmem)
            rw [Set.indicator_of_notMem h₁,Set.indicator_of_notMem h₂]
          · have h₁ : u∈(Y n) ⁻¹' Kᶜ := hmem
            have h₂ : u∈(Yw n) ⁻¹' Kᶜ := by simpa only [mem_preimage,mem_compl_iff,hEq]
            rw [Set.indicator_of_mem h₁,Set.indicator_of_mem h₂]
        · have hz : w n u=0 := Set.indicator_of_notMem hu _
          simp only [Set.indicator, hz,zero_mul,ite_self]

theorem exists_tendsto_crossoverCompactBridge_windingPressureTests_on_regularChart
    (k : ℕ) (hk : 0<k) {qMax q₀ τ : ℝ} (hqMax₀ : 0≤qMax) (hqMax₁ : qMax<1)
    (hq₀ : q₀∈Icc (0:ℝ) qMax) (hτ : 0<τ) {RMax : ℝ} (hRMax : 0<RMax)
    (q : ℕ→ℝ) (hq : Tendsto q atTop (𝓝 q₀)) (hRange : ∀ n,q n∈Icc (0:ℝ) qMax)
    (L : ℕ→ℕ) (hL : Tendsto L atTop atTop)
    (t W : ℕ→ℝ) (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0)) (hW : ∀ n,0<W n)
    (hScale : ∀ n,W n*(2*(1-q n)/3)*t n=1)
    (hRatio : Tendsto (fun n ↦ ((1+L n+1:ℕ):ℝ)/W n) atTop (𝓝 τ)) :
    let l n := 1+L n
    let Ω n := Fin (l n+1)→G[k]
    let ν n := ginibreSpectralHeatBridge k (t n) (l n)
    let T := τ/(2*(1-q₀)/3)
    let S := (2*(1-q₀)/3)⁻¹
    let hT : 0<T := div_pos hτ (by linarith only [hq₀.2,hqMax₁])
    ∃ (ε₀ : ℝ) (ζ : G[k]→M[k]) (X : ∀ n,Ω n→V[k,l n])
      (σ : ℝ≥0) (B : ProbabilityMeasure P[k]),
      0<ε₀ ∧ Measurable ζ ∧ (∀ n,Measurable (X n)) ∧
      (∀ u,ginibreAngularStepEnergy u<ε₀ → ζ u=ginibreHermitianLogNear u.val) ∧
      (∀ n (u : Ω n),
        let p := (finRotate (l n+1)).symm
        let a := ginibreAngularIncrementWeight (q n)
        ginibreCyclicCoordinateTransfer p a (1-a) (X n u)=ginibreCyclicCoordinateEncode (ζ ∘ u)) ∧
      (q₀=0 → crossoverCompactLogAmplitudeLimit k T S q₀-τ*(σ:ℝ)/2=
        τ*((-14*(k:ℝ)^3+7*(k:ℝ))/48+(k:ℝ)^3/2)) ∧
      crossoverCompactBridgeHasSchedules k hT B ∧
      (∀ᵐ p ∂(B:Measure P[k]),p∈crossoverSourceCompactBasedLoopSet k) ∧
      ∀ ε : ℝ,0<ε → ε≤ε₀ →
      let A n : Set (Ω n) := {u | ∀ i,ginibreAngularStepEnergy (u i)<ε}
      let Z n (u : Ω n) :=
        crossoverCompactChartLogAmplitude (t n) (W n) (q n) (X n u) (ζ ∘ u) u
      let φ n (u : Ω n) :=
        (ginibreCyclicOrdinaryAngularAction (finRotate (l n+1)).symm (W n) (q n)
          (ginibreCyclicCoordinateMatrix (X n u))).im
      let Y n (u : Ω n) := crossoverCompactBridgeInterpolatedPath (l n)
        (crossoverCompactDecodedChartIncrements (X n u))
      ∀ (a : ℕ→ℂ), (∀ᶠ n in atTop,‖a n‖<1) → ∀ f : BoundedContinuousFunction P[k] ℂ,
      Tendsto (fun n ↦ ∫ u in A n,(Real.exp (Z n u):ℂ)*compactPhaseCharacter 1 (φ n u)*
        f (Y n u)*crossoverSourceCompactFlatPhase (a n) (X n u) ∂ν n) atTop
        (𝓝 ((Real.exp (crossoverCompactLogAmplitudeLimit k T S q₀-τ*(σ:ℝ)/2):ℂ)*
          (∫ p,f p*crossoverSourceCompactWindingSignTest k k p ∂(B:Measure P[k])))) := by
  intro l Ω ν T S hT
  obtain ⟨ε₀,ζ,X,σ,B,hε₀,hζ,hX,hNear,hTr,_,hPressure,hB,hSupport,H⟩ :=
    exists_tendsto_crossoverCompactBridge_windingPressureTests_on_regularChart_withRadius k hk hqMax₀ hqMax₁ hq₀ hτ hRMax q hq hRange L hL t W ht ht₀ hW hScale hRatio
  exact ⟨ε₀,ζ,X,σ,B,hε₀,hζ,hX,hNear,hTr,hPressure,hB,hSupport,fun ε hε hε₀ ↦ (H ε hε hε₀).1⟩

end NHBandPoisson
