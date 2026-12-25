module

public import NHBandPoisson.CrossoverCompactBridgePressure
public import NHBandPoisson.CrossoverSourceCompactActualAngularLimit
public import NHBandPoisson.CrossoverSourceCompactMarkedComparison
public import NHBandPoisson.CrossoverSourceCompactOrbitalWeight

/-! The exact microscopic angular source on a fixed regular chart converges
jointly with the compact phase pressure and every bounded continuous path test. -/

@[expose] public noncomputable section

open Matrix Filter MeasureTheory Set
open scoped NNReal Topology Matrix.Norms.Operator

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "V[" k "," l "]" => (Fin (l+1) × (Fin k × Fin k) → ℝ)
local notation "Path[" k "]" => C(unitInterval,EuclideanSpace ℂ (Fin k × Fin k))

set_option maxHeartbeats 18000000 in
theorem exists_crossoverCompactBridge_shiftedSourceWeightedLaw_on_regularChart
    (k : ℕ) (hk : 0<k) (d : Fin k→ℂ) (hd : (Matrix.diagonal d).trace=0)
    {qMax q₀ τ K : ℝ} (hqMax₀ : 0≤qMax) (hqMax₁ : qMax<1)
    (hq₀ : q₀∈Icc (0:ℝ) qMax) (hτ : 0<τ) (hK : 0≤K)
    (q : ℕ→ℝ) (hq : Tendsto q atTop (𝓝 q₀)) (hRange : ∀ n,q n∈Icc (0:ℝ) qMax)
    (L : ℕ→ℕ) (hL : Tendsto L atTop atTop)
    (t W : ℕ→ℝ) (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0)) (hW : ∀ n,0<W n)
    (hWide : Tendsto W atTop atTop)
    (hScale : ∀ n,W n*(2*(1-q n)/3)*t n=1)
    (hRatio : Tendsto (fun n ↦ ((1+L n+1:ℕ):ℝ)/W n) atTop (𝓝 τ))
    (c : ℕ→ℂ) (hc : ∀ᶠ n in atTop, ‖c n‖≤K) :
    let l n := 1+L n
    let Ω n := Fin (l n+1)→G[k]
    let ν n := ginibreSpectralHeatBridge k (t n) (l n)
    let T := τ/(2*(1-q₀)/3)
    let S := (2*(1-q₀)/3)⁻¹
    let hT : 0<T := div_pos hτ (by linarith only [hq₀.2,hqMax₁])
    let e n := (Real.sqrt (W n * (l n+1 : ℝ)))⁻¹
    ∃ (ε₀ : ℝ) (ζ : G[k]→M[k]) (X : ∀ n,Ω n→V[k,l n])
      (σ : ℝ≥0) (B : ProbabilityMeasure Path[k]),
      0<ε₀ ∧ Measurable ζ ∧ (∀ n,Measurable (X n)) ∧
      (∀ u,ginibreAngularStepEnergy u<ε₀ → ζ u=ginibreHermitianLogNear u.val ∧
        ginibreMatrixExponential (Complex.I • ζ u)=u.val) ∧
      (∀ n (u : Ω n),
        let p := (finRotate (l n+1)).symm
        let a := ginibreAngularIncrementWeight (q n)
        ginibreCyclicCoordinateTransfer p a (1-a) (X n u)=ginibreCyclicCoordinateEncode (ζ ∘ u)) ∧
      (q₀=0 → crossoverCompactLogAmplitudeLimit k T S q₀-τ*(σ:ℝ)/2=
        τ*((-14*(k:ℝ)^3+7*(k:ℝ))/48+(k:ℝ)^3/2)) ∧
      crossoverCompactBridgeHasSchedules k hT B ∧
      ∀ ε : ℝ,0<ε → ε≤ε₀ →
      let A n : Set (Ω n) := {u | ∀ i,ginibreAngularStepEnergy (u i)<ε}
      let Z n (u : Ω n) := crossoverCompactChartLogAmplitude
        (t n) (W n) (q n) (X n u) (ζ ∘ u) u
      let φ n (u : Ω n) :=
        (ginibreCyclicOrdinaryAngularAction (finRotate (l n+1)).symm (W n) (q n)
          (ginibreCyclicCoordinateMatrix (X n u))).im
      let γ n (u : Ω n) := crossoverCompactDecodedChartIncrements (X n u)
      let U n (u : Ω n) (i : Fin (l n+1)) := ginibreGroupIntervalProduct (γ n u) 0 i.val
      let F n (u : Ω n) := ((W n-k : ℝ):ℂ) * ∑ i,
        ((ginibreRingRadialShift (fun v ↦ c n+(e n:ℂ)*d v) (U n u) i).trace -
          (ginibreRingRadialShift (fun _ ↦ c n) (U n u) i).trace)
      let O := crossoverSourceCompactOrbitalExponent (Matrix.diagonal d)
      let P n (u : Ω n) := crossoverCompactBridgeInterpolatedPath (l n) (γ n u)
      let D n := (A n).indicator (fun u ↦ (Real.exp (Z n u):ℂ)*compactPhaseCharacter 1 (φ n u)*
        Complex.exp (F n u))
      (∀ n,Measurable (D n)) ∧
      (∃ M≥0,(∀ᶠ n in atTop,Integrable (D n) (ν n) ∧ (∫ u,‖D n u‖ ∂ν n)≤M) ∧
        ∀ ε'>0,∃ K' : Set Path[k],IsCompact K' ∧
          ∀ᶠ n in atTop,(∫ u in (P n) ⁻¹' (K')ᶜ,‖D n u‖ ∂ν n)≤ε') ∧
      ∀ f : BoundedContinuousFunction Path[k] ℂ,
      Tendsto (fun n ↦ ∫ u in A n,
        (Real.exp (Z n u):ℂ) * compactPhaseCharacter 1 (φ n u) *
          f (crossoverCompactBridgeInterpolatedPath (l n) (γ n u)) * Complex.exp (F n u) ∂ν n)
        atTop (𝓝 ((Real.exp (crossoverCompactLogAmplitudeLimit k T S q₀-τ*(σ:ℝ)/2):ℂ) *
          (∫ p,Complex.exp (O p) * f p ∂(B:Measure Path[k])))) := by
  intro l Ω ν T S hT e
  obtain ⟨R,hR,hInj⟩ :=
    exists_ginibreCyclicCoordinateTransfer_regular (k:=k) hk hqMax₀ hqMax₁
      (show 0<(1:ℝ) by norm_num)
  let a n := 2*(1-q n)/3
  have ha (n : ℕ) : 0<a n := by dsimp [a]; linarith only [(hRange n).2,hqMax₁]
  have ha₀ : 0<2*(1-q₀)/3 := by linarith only [hq₀.2,hqMax₁]
  have haLim : Tendsto a atTop (𝓝 (2*(1-q₀)/3)) :=
    ((hq.const_sub 1).const_mul 2).div_const 3
  have hWidth : Tendsto (fun n ↦ W n*t n) atTop (𝓝 S) := by
    refine (haLim.inv₀ ha₀.ne').congr fun n ↦ ?_
    symm
    apply mul_left_cancel₀ (ha n).ne'
    rw [mul_inv_cancel₀ (ha n).ne']
    calc
      a n*(W n*t n)=W n*a n*t n := by ring
      _=1 := hScale n
  have hScale' (n : ℕ) : W n*(1-q n)/3=(2*t n)⁻¹ := by
    have hPos : 0<2*t n := mul_pos (by norm_num) (ht n)
    apply mul_right_cancel₀ hPos.ne'
    rw [inv_mul_cancel₀ hPos.ne']
    calc
      _ = W n*(2*(1-q n)/3)*t n := by ring
      _ = 1 := hScale n
  have hRatio' : Tendsto (fun n ↦ (L n+2:ℝ)/W n) atTop (𝓝 τ) := by
    refine hRatio.congr fun n ↦ ?_
    push_cast
    ring_nf
  have hTime : Tendsto (fun n ↦ (L n+2:ℝ)*t n) atTop (𝓝 T) := by
    have h := hRatio'.mul hWidth
    rw [show τ*S=T by simp [T,S,div_eq_mul_inv]] at h
    refine h.congr fun n ↦ ?_
    field_simp [(hW n).ne']
  obtain ⟨εA,η,Y,hεA,hNearA,hη,hY,hNormA,hTrA,hSource⟩ :=
    exists_tendsto_integral_crossoverSourceCompact_actualAngularSource_on_radius_with_tightness k hk d hd
      hT hqMax₀ hqMax₁ hK hτ hR L hL t W q ht ht₀ hW hWide hTime hRatio' hWidth hScale' hRange c hc
  obtain ⟨εB,ζ,X,σ,B,hεB,hζ,_,hX,hNear,hTr,hNorm,_,_,hPressure,hB,hTest⟩ :=
    exists_tendsto_crossoverCompactBridge_weightedPathTests_on_radius_with_pressure
      k hk hqMax₀ hqMax₁ hq₀ hτ hR q hq hRange L hL t W ht ht₀ hW hScale hRatio
  obtain ⟨B',hB',hBSupport,_⟩ := exists_crossoverCompactBridgeLoopLimit k hk hT
  have hBB : B'=B := eq_of_crossoverCompactBridgeHasSchedules k hT hB' hB
  have hSupport : ∀ᵐ p ∂(B:Measure Path[k]),
      ∀ s,p s∈range (crossoverCompactUnitaryEmbedding (k:=k)) := by
    rw [← hBB]
    exact hBSupport.mono fun _ hp ↦ hp.1
  refine ⟨min εA εB,ζ,X,σ,B,lt_min hεA hεB,hζ,hX,fun u hu ↦
    hNear u (hu.trans_le (min_le_right _ _)),hTr,hPressure,hB,?_⟩
  intro ε hε hε₀ A Z φ γ U F O P D
  have hεA' := hε₀.trans (min_le_left _ _)
  have hεB' := hε₀.trans (min_le_right _ _)
  let E n : Set (Ω n) := {u | (∀ i,ginibreAngularStepEnergy (u i)<ε) ∧ ginibreOrderedFinProduct u=1}
  let w n := (E n).indicator (fun u ↦ Real.exp (Z n u))
  let m := crossoverSourceCompactOrbitalWeight (Matrix.diagonal d)
  let aF n := (E n).indicator (fun u ↦ Complex.exp (F n u))
  let aO n := (E n).indicator (fun u ↦ m (P n u))
  let J := Real.exp (crossoverCompactLogAmplitudeLimit k T S q₀-τ*(σ:ℝ)/2)
  have hSame (n : ℕ) {u : Ω n} (hu : u∈A n) : η ∘ u=ζ ∘ u ∧ Y n u=X n u := by
    have hLog : η ∘ u=ζ ∘ u := by
      funext i
      exact (hNearA _ ((hu i).trans_le hεA')).trans (hNear _ ((hu i).trans_le hεB')).1.symm
    refine ⟨hLog,(hInj (l n) (q n) (hRange n)).1 (hNormA n u) (hNorm n u) ?_⟩
    exact (hTrA n u).trans ((congrArg ginibreCyclicCoordinateEncode hLog).trans (hTr n u).symm)
  have hA (n : ℕ) : MeasurableSet (A n) := by
    have heq : A n = ⋂ i : Fin (l n+1), {u : Ω n | ginibreAngularStepEnergy (u i)<ε} := by
      ext u
      simp [A]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_lt (measurable_ginibreAngularStepEnergy.comp (measurable_pi_apply i)) measurable_const
  have hE (n : ℕ) : MeasurableSet (E n) :=
    (hA n).inter (measurable_ginibreOrderedFinProduct (l n+1) (measurableSet_singleton 1))
  have hClosed (n : ℕ) : ∀ᵐ u ∂ν n, u∈E n ↔ u∈A n :=
    (ae_ginibreSpectralHeatBridge_product_one k (t n) (l n)).mono fun _ h ↦ ⟨fun hu ↦ hu.1,fun hu ↦ ⟨hu,h⟩⟩
  have hMζ (n : ℕ) : Measurable (fun u : Ω n ↦ ζ ∘ u) :=
    measurable_pi_iff.mpr fun i ↦ hζ.comp (measurable_pi_apply i)
  have hZ (n : ℕ) : Measurable (Z n) :=
    measurable_crossoverCompactChartLogAmplitude_comp (t n) (W n) (q n) (X n) (fun u ↦ ζ ∘ u)
      id (hX n) (hMζ n) measurable_id (hTr n)
  have hw (n : ℕ) : Measurable (w n) := (hZ n).exp.indicator (hE n)
  have hw₀ (n : ℕ) (u : Ω n) : 0≤w n u := by
    by_cases hu : u∈E n
    · simp only [w,Set.indicator_of_mem hu,Real.exp_nonneg]
    · simp only [w,Set.indicator_of_notMem hu,le_refl]
  have hγ (n : ℕ) : Measurable (γ n) :=
    measurable_crossoverCompactDecodedChartIncrements.comp (hX n)
  have hP (n : ℕ) : Measurable (P n) := (measurable_crossoverCompactBridgeInterpolatedPath _).comp (hγ n)
  have hF (n : ℕ) : Measurable (F n) := by
    have hU : Measurable (U n) := measurable_pi_iff.mpr fun i ↦
      (measurable_ginibreGroupIntervalProduct _ 0 i.val).comp (hγ n)
    apply Measurable.const_mul
    apply Finset.measurable_sum
    intro i _
    have hTrace : Measurable (Matrix.trace : M[k]→ℂ) := continuous_id.matrix_trace.measurable
    exact (hTrace.comp ((measurable_ginibreRingRadialShift _ i).comp hU)).sub
      (hTrace.comp ((measurable_ginibreRingRadialShift _ i).comp hU))
  have hmF (n : ℕ) : Measurable (aF n) := (Complex.continuous_exp.measurable.comp (hF n)).indicator (hE n)
  have hmO (n : ℕ) : Measurable (aO n) := (m.continuous.measurable.comp (hP n)).indicator (hE n)
  have hOeq (n : ℕ) (u : Ω n) : m (P n u)=Complex.exp (O (P n u)) :=
    crossoverSourceCompactOrbitalWeight_eq_exp_of_interpolated _ _ _
  have hObound (n : ℕ) (u : Ω n) : ‖aO n u‖≤‖m‖ := by
    by_cases hu : u∈E n
    · simpa only [aO,Set.indicator_of_mem hu] using BoundedContinuousFunction.norm_coe_le_norm m (P n u)
    · simp only [aO,Set.indicator_of_notMem hu,norm_zero,norm_nonneg]
  let wA n := (E n).indicator (fun u ↦ Real.exp
    (crossoverCompactChartLogAmplitude (t n) (W n) (q n) (Y n u) (η ∘ u) u))
  let FA n (u : Ω n) := ((W n-k : ℝ):ℂ) * ∑ i,
    ((ginibreRingRadialShift (fun v ↦ c n+(e n:ℂ)*d v)
      (fun j : Fin (l n+1) ↦ ginibreGroupIntervalProduct (crossoverCompactDecodedChartIncrements (Y n u)) 0 j.val) i).trace -
      (ginibreRingRadialShift (fun _ ↦ c n)
        (fun j : Fin (l n+1) ↦ ginibreGroupIntervalProduct (crossoverCompactDecodedChartIncrements (Y n u)) 0 j.val) i).trace)
  let OA n (u : Ω n) := O (crossoverCompactBridgeInterpolatedPath (l n)
    (crossoverCompactDecodedChartIncrements (Y n u)))
  let aFA n := (E n).indicator (fun u ↦ Complex.exp (FA n u))
  let PA n (u : Ω n) :=
    crossoverCompactBridgeInterpolatedPath (l n) (crossoverCompactDecodedChartIncrements (Y n u))
  have hPA (n : ℕ) : Measurable (PA n) := (measurable_crossoverCompactBridgeInterpolatedPath _).comp
    (measurable_crossoverCompactDecodedChartIncrements.comp (hY n))
  have hSource' : (∀ᶠ n in atTop, Integrable (wA n) (ν n) ∧
      Integrable (fun u ↦ wA n u * ‖aFA n u‖) (ν n)) ∧
      (∃ M≥0,(∀ᶠ n in atTop,(∫ u,wA n u*‖aFA n u‖ ∂ν n)≤M) ∧
        ∀ ε'>0,∃ K' : Set Path[k],IsCompact K' ∧
          ∀ᶠ n in atTop,(∫ u in (PA n) ⁻¹' (K')ᶜ,wA n u*‖aFA n u‖ ∂ν n)≤ε') ∧
      Tendsto (fun n ↦ ∫ u,wA n u *
        ‖(E n).indicator (fun u ↦ Complex.exp (FA n u)-Complex.exp (OA n u)) u‖ ∂ν n) atTop (𝓝 0) :=
    hSource ε hε hεA'
  obtain ⟨hI,hTight,hErr⟩ := hSource'
  have hWI : ∀ᶠ n in atTop, Integrable (w n) (ν n) ∧
      Integrable (fun u ↦ w n u * ‖aF n u‖) (ν n) := by
    filter_upwards [hI] with n hn
    constructor
    · apply hn.1.congr
      exact .of_forall fun u ↦ by
        by_cases hu : u∈E n
        · obtain ⟨h₁,h₂⟩ := hSame n hu.1
          simp only [w,wA,Set.indicator_of_mem hu,Z,h₁,h₂]
        · simp only [w,wA,Set.indicator_of_notMem hu]
    · apply hn.2.congr
      exact .of_forall fun u ↦ by
        by_cases hu : u∈E n
        · obtain ⟨h₁,h₂⟩ := hSame n hu.1
          simp only [w,wA,aF,aFA,Set.indicator_of_mem hu,Z,F,FA,U,γ,h₁,h₂]
        · simp only [w,wA,Set.indicator_of_notMem hu,zero_mul]
  have hMean : Tendsto (fun n ↦ ∫ u,w n u * ‖aF n u-aO n u‖ ∂ν n) atTop (𝓝 0) := by
    apply hErr.congr
    intro n
    apply integral_congr_ae
    exact .of_forall fun u ↦ by
      by_cases hu : u∈E n
      · obtain ⟨h₁,h₂⟩ := hSame n hu.1
        simp only [w,wA,aF,aO,Set.indicator_of_mem hu,Z,F,FA,U,γ,hOeq,OA,P,h₁,h₂]
      · simp only [w,wA,Set.indicator_of_notMem hu,zero_mul]
  have hφ (n : ℕ) : Measurable (φ n) := Complex.continuous_im.measurable.comp
    (measurable_crossoverCompactChartAction_comp (W n) (q n) (X n) (hX n))
  have hDM (n : ℕ) : Measurable (D n) :=
    (((Complex.continuous_ofReal.measurable.comp (hZ n).exp).mul
      ((measurable_compactPhaseCharacter 1).comp (hφ n))).mul
      (Complex.continuous_exp.measurable.comp (hF n))).indicator (hA n)
  have hDN (n : ℕ) : (fun u ↦ ‖D n u‖) =ᵐ[ν n] fun u ↦ wA n u*‖aFA n u‖ := by
    filter_upwards [hClosed n] with u hu
    by_cases h : u∈A n
    · obtain ⟨h₁,h₂⟩ := hSame n h
      simp only [D,wA,aFA,Z,F,FA,U,γ,h₁,h₂,Set.indicator_of_mem h,Set.indicator_of_mem (hu.mpr h),
        norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_nonneg _),norm_compactPhaseCharacter,mul_one]
    · simp only [D,wA,Set.indicator_of_notMem h,Set.indicator_of_notMem (fun he ↦ h (hu.mp he)),norm_zero,zero_mul]
  refine ⟨hDM,?_,?_⟩
  · obtain ⟨M,hM,hMass,hT⟩ := hTight
    refine ⟨M,hM,?_,?_⟩
    · filter_upwards [hI,hMass] with n hn hMN
      refine ⟨(integrable_norm_iff (hDM n).aestronglyMeasurable).mp (hn.2.congr (hDN n).symm),?_⟩
      exact (integral_congr_ae (hDN n)).le.trans hMN
    · intro ε' hε'
      obtain ⟨K',hK',hT⟩ := hT ε' hε'
      refine ⟨K',hK',?_⟩
      have hKm := hK'.isClosed.measurableSet.compl
      filter_upwards [hT] with n hn
      refine (le_of_eq ?_).trans hn
      rw [← integral_indicator ((hP n) hKm),← integral_indicator ((hPA n) hKm)]
      apply integral_congr_ae
      filter_upwards [hDN n] with u hDNu
      change ‖D n u‖=wA n u*‖aFA n u‖ at hDNu
      by_cases hu : u∈A n
      · have hPAu : PA n u=P n u := by
          simp only [PA,P,γ,(hSame n hu).2]
        by_cases h : u∈(P n) ⁻¹' (K')ᶜ
        · have h' : u∈(PA n) ⁻¹' (K')ᶜ := by
            change PA n u∈(K')ᶜ
            rw [hPAu]
            exact h
          simpa only [Set.indicator_of_mem h,Set.indicator_of_mem h'] using hDNu
        · have h' : u∉(PA n) ⁻¹' (K')ᶜ := by
            change PA n u∉(K')ᶜ
            rw [hPAu]
            exact h
          simp only [Set.indicator_of_notMem h,Set.indicator_of_notMem h']
      · have hd : ‖D n u‖=0 := by simp only [D,Set.indicator_of_notMem hu,norm_zero]
        have hd' : wA n u*‖aFA n u‖=0 := hDNu.symm.trans hd
        rw [Set.indicator,Set.indicator,hd,hd']
        split_ifs <;> rfl
  intro f
  let v n (u : Ω n) := compactPhaseCharacter 1 (φ n u) * f (P n u)
  have hv (n : ℕ) : Measurable (v n) := by
    exact ((measurable_compactPhaseCharacter 1).comp (hφ n)).mul (f.continuous.measurable.comp (hP n))
  have hVbound (n : ℕ) (u : Ω n) : ‖v n u‖≤‖f‖ := by
    simpa only [v,norm_mul,norm_compactPhaseCharacter,one_mul] using
      BoundedContinuousFunction.norm_coe_le_norm f (P n u)
  have hExact : (∫ p,(m*f) p ∂(B:Measure Path[k])) =
      ∫ p,Complex.exp (O p)*f p ∂(B:Measure Path[k]) := by
    apply integral_congr_ae
    exact hSupport.mono fun p hp ↦ by
      change m p * f p=_
      rw [crossoverSourceCompactOrbitalWeight_eq_exp_of_unitary_path _ _ hp]
  have hV : Tendsto (fun n ↦ ∫ u,(w n u:ℂ)*v n u*aO n u ∂ν n) atTop
      (𝓝 ((J:ℂ)*(∫ p,Complex.exp (O p)*f p ∂(B:Measure Path[k])))) := by
    have h := (hTest ε hε hεB' (m*f)).2.1
    rw [hExact] at h
    apply h.congr
    intro n
    change (∫ u in A n,(Real.exp (Z n u):ℂ)*compactPhaseCharacter 1 (φ n u)*(m*f) (P n u) ∂ν n) = _
    rw [← integral_indicator (hA n)]
    apply integral_congr_ae
    exact (hClosed n).mono fun u hu ↦ by
      by_cases h : u∈A n
      · simp only [w,v,aO,Set.indicator_of_mem h,Set.indicator_of_mem (hu.mpr h)]
        change (Real.exp (Z n u):ℂ) * compactPhaseCharacter 1 (φ n u) * (m (P n u) * f (P n u))=_
        ring
      · simp only [w,aO,Set.indicator_of_notMem h,Set.indicator_of_notMem (fun he ↦ h (hu.mp he)),
          Complex.ofReal_zero,zero_mul]
  apply (tendsto_integral_crossoverSourceCompact_marked_of_weightedMean ν w hw hw₀ aF aO v
    hmF hmO hv hObound hVbound hWI hMean hV).congr
  intro n
  rw [← integral_indicator (hA n)]
  apply integral_congr_ae
  exact (hClosed n).mono fun u hu ↦ by
    by_cases h : u∈A n
    · simp only [w,v,aF,Set.indicator_of_mem h,Set.indicator_of_mem (hu.mpr h),P,mul_assoc]
    · simp only [w,aF,Set.indicator_of_notMem h,Set.indicator_of_notMem (fun he ↦ h (hu.mp he)),
        Complex.ofReal_zero,zero_mul,mul_zero]

set_option maxHeartbeats 6500000 in
theorem exists_tendsto_crossoverCompactBridge_shiftedSourceTests_on_regularChart
    (k : ℕ) (hk : 0<k) (d : Fin k→ℂ) (hd : (Matrix.diagonal d).trace=0)
    {qMax q₀ τ K : ℝ} (hqMax₀ : 0≤qMax) (hqMax₁ : qMax<1)
    (hq₀ : q₀∈Icc (0:ℝ) qMax) (hτ : 0<τ) (hK : 0≤K)
    (q : ℕ→ℝ) (hq : Tendsto q atTop (𝓝 q₀)) (hRange : ∀ n,q n∈Icc (0:ℝ) qMax)
    (L : ℕ→ℕ) (hL : Tendsto L atTop atTop)
    (t W : ℕ→ℝ) (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0)) (hW : ∀ n,0<W n)
    (hWide : Tendsto W atTop atTop)
    (hScale : ∀ n,W n*(2*(1-q n)/3)*t n=1)
    (hRatio : Tendsto (fun n ↦ ((1+L n+1:ℕ):ℝ)/W n) atTop (𝓝 τ))
    (c : ℕ→ℂ) (hc : ∀ᶠ n in atTop, ‖c n‖≤K) :
    let l n := 1+L n
    let Ω n := Fin (l n+1)→G[k]
    let ν n := ginibreSpectralHeatBridge k (t n) (l n)
    let T := τ/(2*(1-q₀)/3)
    let S := (2*(1-q₀)/3)⁻¹
    let hT : 0<T := div_pos hτ (by linarith only [hq₀.2,hqMax₁])
    let e n := (Real.sqrt (W n * (l n+1 : ℝ)))⁻¹
    ∃ (ε₀ : ℝ) (ζ : G[k]→M[k]) (X : ∀ n,Ω n→V[k,l n])
      (σ : ℝ≥0) (B : ProbabilityMeasure Path[k]),
      0<ε₀ ∧ Measurable ζ ∧ (∀ n,Measurable (X n)) ∧
      (∀ u,ginibreAngularStepEnergy u<ε₀ → ζ u=ginibreHermitianLogNear u.val ∧
        ginibreMatrixExponential (Complex.I • ζ u)=u.val) ∧
      (∀ n (u : Ω n),
        let p := (finRotate (l n+1)).symm
        let a := ginibreAngularIncrementWeight (q n)
        ginibreCyclicCoordinateTransfer p a (1-a) (X n u)=ginibreCyclicCoordinateEncode (ζ ∘ u)) ∧
      (q₀=0 → crossoverCompactLogAmplitudeLimit k T S q₀-τ*(σ:ℝ)/2=
        τ*((-14*(k:ℝ)^3+7*(k:ℝ))/48+(k:ℝ)^3/2)) ∧
      crossoverCompactBridgeHasSchedules k hT B ∧
      ∀ ε : ℝ,0<ε → ε≤ε₀ → ∀ f : BoundedContinuousFunction Path[k] ℂ,
      let A n : Set (Ω n) := {u | ∀ i,ginibreAngularStepEnergy (u i)<ε}
      let Z n (u : Ω n) := crossoverCompactChartLogAmplitude
        (t n) (W n) (q n) (X n u) (ζ ∘ u) u
      let φ n (u : Ω n) :=
        (ginibreCyclicOrdinaryAngularAction (finRotate (l n+1)).symm (W n) (q n)
          (ginibreCyclicCoordinateMatrix (X n u))).im
      let γ n (u : Ω n) := crossoverCompactDecodedChartIncrements (X n u)
      let U n (u : Ω n) (i : Fin (l n+1)) := ginibreGroupIntervalProduct (γ n u) 0 i.val
      let F n (u : Ω n) := ((W n-k : ℝ):ℂ) * ∑ i,
        ((ginibreRingRadialShift (fun v ↦ c n+(e n:ℂ)*d v) (U n u) i).trace -
          (ginibreRingRadialShift (fun _ ↦ c n) (U n u) i).trace)
      let O := crossoverSourceCompactOrbitalExponent (Matrix.diagonal d)
      Tendsto (fun n ↦ ∫ u in A n,
        (Real.exp (Z n u):ℂ) * compactPhaseCharacter 1 (φ n u) *
          f (crossoverCompactBridgeInterpolatedPath (l n) (γ n u)) * Complex.exp (F n u) ∂ν n)
        atTop (𝓝 ((Real.exp (crossoverCompactLogAmplitudeLimit k T S q₀-τ*(σ:ℝ)/2):ℂ) *
          (∫ p,Complex.exp (O p) * f p ∂(B:Measure Path[k])))) := by
  intro l Ω ν T S hT e
  obtain ⟨ε₀,ζ,X,σ,B,hε₀,hζ,hX,hNear,hTr,hPressure,hB,hTest⟩ :=
    exists_crossoverCompactBridge_shiftedSourceWeightedLaw_on_regularChart k hk d hd hqMax₀ hqMax₁ hq₀ hτ hK
      q hq hRange L hL t W ht ht₀ hW hWide hScale hRatio c hc
  exact ⟨ε₀,ζ,X,σ,B,hε₀,hζ,hX,hNear,hTr,hPressure,hB,fun ε hε hε₀' ↦ (hTest ε hε hε₀').2.2⟩

end NHBandPoisson

