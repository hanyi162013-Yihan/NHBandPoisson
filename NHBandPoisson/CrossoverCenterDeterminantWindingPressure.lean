module

public import NHBandPoisson.CrossoverCenterPhysicalTrueLikelihood
public import NHBandPoisson.CrossoverCenterCompactChartAgreement
public import NHBandPoisson.CrossoverSourceCompactWindingPressure

/-! The same compact coordinates support the signed physical edge
determinant limit and the compact winding-weighted pressure limit. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal NNReal Matrix.Norms.Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "G[" k "]" => ComplexUnitary (Fin (k+1))
local notation "M[" k "]" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ
local notation "U[" k "," l "]" => GinibreHermitianComponent (k+1)→RingIncrements (l+1)
local notation "V[" k "," l "]" => (J[l]×(Fin (k+1)×Fin (k+1))→ℝ)
local notation "Path[" k "]" => C(unitInterval,EuclideanSpace ℂ (Fin (k+1)×Fin (k+1)))

set_option maxHeartbeats 13500000 in
theorem exists_crossoverCenterDeterminant_and_WindingPressure
    (k : ℕ) (L W : ℕ→ℕ) (hL : Tendsto L atTop atTop) (hW : ∀ n,0<W n)
    (hWidth : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    {τ : ℝ} (hτ : 0<τ) (hRatio : Tendsto (fun n ↦ ((1+L n+1:ℕ):ℝ)/(W n:ℝ)) atTop (𝓝 τ)) :
    let l n := 1+L n
    let t n := 3/(2*(W n:ℝ))
    let Ω n := J[l n]→G[k]
    let ν n := ginibreSpectralHeatBridge (k+1) (t n) (l n)
    let Q n := ginibreFrameNormalizedTrueTangentMeasure k (l n) (W n) 0
    let T := τ/(2/3)
    let hT : 0<T := div_pos hτ (by norm_num)
    let c := Complex.exp ((-τ*(k+1:ℝ)^3/2:ℝ):ℂ)
    let cU := Real.exp (τ*((-14*(k+1:ℝ)^3+7*(k+1:ℝ))/48+(k+1:ℝ)^3/2))
    ∃ (δ : ℝ) (ζ : G[k]→M[k]) (Z : ∀ n,Ω n→V[k,l n]) (B : ProbabilityMeasure Path[k]),
      0<δ ∧ Measurable ζ ∧ (∀ n,Measurable (Z n)) ∧
      CrossoverCenterAngularChart (k+1) l δ ζ Z ∧
      crossoverCompactBridgeHasSchedules (k+1) hT B ∧
      (∀ᵐ p ∂(B:Measure Path[k]),p∈crossoverSourceCompactBasedLoopSet (k+1)) ∧
      ∀ b,0<b → b≤δ →
      let νU n := (ν n).withDensity (fun ω ↦ ENNReal.ofReal (crossoverCenterAngularCompactLikelihood b (t n) ζ (Z n) ω))
      let μ n := (νU n).prod (Q n)
      let Y n (ω : Ω n) := ginibreCyclicCoordinateMatrix (Z n ω)
      let X n (u : U[k,l n]) := ginibreFrameCloseCoordinates (ginibreFrameQuadraticReadout u)
      let A n : Set (Ω n) := {u | ∀ i,ginibreAngularStepEnergy (u i)<b}
      let H n (u : Ω n) := crossoverCompactChartLogAmplitude (t n) (W n) 0 (Z n u) (ζ ∘ u) u
      let φ n (u : Ω n) := (ginibreCyclicOrdinaryAngularAction (finRotate (l n+1)).symm (W n) 0 (Y n u)).im
      let P n (u : Ω n) := crossoverCompactBridgeInterpolatedPath (l n) (crossoverCompactDecodedChartIncrements (Z n u))
      let w n := (A n).indicator (Real.exp ∘ H n)
      (∀ e>0, Tendsto (fun n ↦ μ n {z | e<‖crossoverCenterPhysicalEdgeRatioPhaseRemoved
        (X n z.2) (Y n z.1)-c‖}) atTop (𝓝 0)) ∧
      (∀ e>0, Tendsto (fun n ↦ μ n {z |
        ∃ hZ : ginibreOrderedFinProduct (crossoverCompactDecodedChartIncrements (Z n z.1))=1,
          e<‖crossoverCenterPhysicalEdgeRatio (X n z.2) (Y n z.1)-
            (-1:ℂ)^(((k+1:ℕ):ℤ)*crossoverSourceCircleLoopWinding
              (crossoverSourceCompactDecodedTraceLoop (Z n z.1) hZ))*c‖}) atTop (𝓝 0)) ∧
      (∀ (a : ℕ→ℂ), (∀ᶠ n in atTop,‖a n‖<1) → ∀ f : BoundedContinuousFunction Path[k] ℂ,
        Tendsto (fun n ↦ ∫ u in A n,(Real.exp (H n u):ℂ)*compactPhaseCharacter 1 (φ n u)*
          f (P n u)*crossoverSourceCompactFlatPhase (a n) (Z n u) ∂ν n)
          atTop (𝓝 ((cU:ℂ)*(∫ p,f p*crossoverSourceCompactWindingSignTest (k+1) (k+1) p ∂(B:Measure Path[k]))))) ∧
      (∃ B : ℝ≥0∞,B≠⊤ ∧ ∀ᶠ n in atTop,μ n univ≤B) ∧
      (∀ n,Measurable (w n)) ∧
      (∃ C≥0,
        (∀ᶠ n in atTop,Integrable (w n) (ν n) ∧ (∫ u,w n u ∂ν n)≤C) ∧
        ∀ ε>0,∃ K : Set Path[k],IsCompact K ∧
          ∀ᶠ n in atTop,(∫ u in (P n) ⁻¹' Kᶜ,w n u ∂ν n)≤ε) ∧
      (∃ S : ℕ→ℝ, (∀ n,0≤S n) ∧ Tendsto S atTop (𝓝 0) ∧
        Tendsto (fun n ↦ μ n (crossoverCenterPhysicalChartComplement
          (fun z : Ω n×U[k,l n] ↦ Z n z.1) (fun z ↦ ginibreFrameQuadraticReadout z.2) (S n))) atTop (𝓝 0)) ∧
      (∀ a : ∀ n,Ω n→G[k],(∀ n,Measurable (a n)) →
        ∀ e>0,Tendsto (fun n ↦ μ n {z | e<‖crossoverCenterPhysicalEdgeRatioPhaseRemoved
          (X n z.2) (crossoverCenterPhysicalAngularLog (a n z.1) (Z n z.1))-c‖}) atTop (𝓝 0)) := by
  intro l t Ω ν Q T hT c cU
  classical
  have hl : Tendsto l atTop atTop := tendsto_atTop_mono (fun n ↦ Nat.le_add_left _ _) hL
  have hRat : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ) := by
    simpa only [l,Nat.cast_add,Nat.cast_one] using hRatio
  have hw (n : ℕ) : 0<(W n:ℝ) := by exact_mod_cast hW n
  have ht (n : ℕ) : 0<t n := div_pos (by norm_num) (mul_pos (by norm_num) (hw n))
  have ht₀ : Tendsto t atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp hWidth).const_mul (3/2)
    simp only [Function.comp_apply,mul_zero] at h
    refine h.congr fun n ↦ ?_
    change 3/2*(W n:ℝ)⁻¹=3/(2*(W n:ℝ))
    field_simp [(hw n).ne']
  have hs (n : ℕ) : (W n:ℝ)*(2*(1-(0:ℝ))/3)*t n=1 := by
    change (W n:ℝ)*(2*(1-(0:ℝ))/3)*(3/(2*(W n:ℝ)))=1
    field_simp [(hw n).ne']
    ring
  have hk : 0<k+1 := by omega
  have hq : (0:ℝ)∈Icc (0:ℝ) 0 := ⟨le_rfl,le_rfl⟩
  obtain ⟨R,hR,hReg⟩ := exists_ginibreCyclicCoordinateTransfer_regular (k:=k+1) hk (qMax:=0)
    le_rfl zero_lt_one (show (0:ℝ)<1 from zero_lt_one)
  obtain ⟨δ,ζ,Z,hδ,hζ,hZ,hNear,hTr,⟨m,A,hm₀,hm,hA,hMem⟩,hDet⟩ :=
    exists_tendsto_crossoverCenterPhysicalTruePositiveDeterminant k l W hl hW hWidth hτ hRat
  obtain ⟨δ₁,η,Z₁,σ,B,hδ₁,_,hZ₁,hNear₁,hTr₁,hR₁,hPressure,hB,hLoop,hLimit⟩ :=
    exists_tendsto_crossoverCompactBridge_windingPressureTests_on_regularChart_withRadius
      (k+1) hk (qMax:=0) (q₀:=0) le_rfl zero_lt_one hq hτ hR
      (fun _ ↦ 0) tendsto_const_nhds (fun _ ↦ hq) L hL t (fun n ↦ (W n:ℝ)) ht ht₀ hw hs hRatio
  obtain ⟨ε,hε,hεδ,hSmall⟩ := exists_crossoverCenterCompactChart_radius_on_small_steps
    (k+1) l ζ Z hδ hR hm₀ hm hA hNear hMem
  have hC : Real.exp (crossoverCompactLogAmplitudeLimit (k+1) (τ/(2*(1-(0:ℝ))/3))
      (2*(1-(0:ℝ))/3)⁻¹ 0-τ*(σ:ℝ)/2)=cU := by
    unfold cU
    rw [hPressure rfl]
    simp only [Nat.cast_add,Nat.cast_one]
  refine ⟨min ε δ₁,ζ,Z,B,lt_min hε hδ₁,hζ,hZ,?_,?_,hLoop,?_⟩
  · exact ⟨fun u hu ↦ hNear u (hu.trans_le ((min_le_left _ _).trans hεδ)),hTr,
      ⟨m,A,hm₀,hm,hA,hMem⟩⟩
  · simpa only [T,sub_zero,mul_one] using hB
  intro b hb hbmax νU μ Y X U H φ P w
  have hbε : b≤ε := hbmax.trans (min_le_left _ _)
  have hbδ₁ : b≤δ₁ := hbmax.trans (min_le_right _ _)
  obtain ⟨hPhase,hSigned,hMass,hChart,hLeft⟩ := hDet b hb (hbε.trans hεδ)
  have hSet (n : ℕ) : MeasurableSet (U n) := by
    rw [show U n=⋂ i : J[l n],{ω : Ω n | ginibreAngularStepEnergy (ω i)<b} by ext ω; simp [U]]
    exact MeasurableSet.iInter fun i ↦ measurableSet_lt
      (measurable_ginibreAngularStepEnergy.comp (measurable_pi_apply i)) measurable_const
  have hEqual (n : ℕ) (ω : Ω n) (hω : ω∈U n) : ζ ∘ ω=η ∘ ω ∧ Z n ω=Z₁ n ω := by
    have hStep (i : J[l n]) : ginibreAngularStepEnergy (ω i)<b := hω i
    have hLog : ζ ∘ ω=η ∘ ω := funext fun i ↦
      (hNear _ ((hStep i).trans_le (hbε.trans hεδ))).trans (hNear₁ _ ((hStep i).trans_le hbδ₁)).symm
    exact ⟨hLog,(hReg (l n) 0 hq).1
      (hSmall n ω (fun i ↦ (hStep i).trans_le hbε)) (hR₁ n ω)
      ((hTr n ω).trans ((congrArg ginibreCyclicCoordinateEncode hLog).trans (hTr₁ n ω).symm))⟩
  let V n (ω : Ω n) := crossoverCompactBridgeInterpolatedPath (l n)
    (crossoverCompactDecodedChartIncrements (Z₁ n ω))
  let v n := (U n).indicator (fun ω : Ω n ↦ Real.exp
    (crossoverCompactChartLogAmplitude (t n) (W n) 0 (Z₁ n ω) (η ∘ ω) ω))
  have hvw (n : ℕ) : v n=w n := by
    funext ω
    by_cases hω : ω∈U n
    · obtain ⟨hLog,hZ⟩ := hEqual n ω hω
      simp only [v,w,H,Set.indicator_of_mem hω,Function.comp_apply,hLog,hZ]
    · simp only [v,w,Set.indicator_of_notMem hω]
  obtain ⟨hTest,hv,hTight⟩ := hLimit b hb hbδ₁
  refine ⟨hPhase,hSigned,?_,hMass,?_,?_,hChart,hLeft⟩
  · intro a ha f
    have h := hTest a ha f
    rw [hC] at h
    refine h.congr (fun n ↦ setIntegral_congr_fun (hSet n) fun ω hω ↦ ?_)
    obtain ⟨hLog,hEq⟩ := hEqual n ω hω
    simp only [Y,H,φ,P,hLog,hEq,l]
  · exact fun n ↦ hvw n ▸ hv n
  · obtain ⟨C,hC,hBdd,hTail⟩ := hTight
    refine ⟨C,hC,hBdd.mono fun n h ↦ hvw n ▸ h,?_⟩
    intro e he
    obtain ⟨K,hK,hTailK⟩ := hTail e he
    refine ⟨K,hK,hTailK.mono fun n hn ↦ ?_⟩
    have hP : Measurable (P n) :=
      (measurable_crossoverCompactBridgeInterpolatedPath _).comp
        (measurable_crossoverCompactDecodedChartIncrements.comp (hZ n))
    have hV : Measurable (V n) :=
      (measurable_crossoverCompactBridgeInterpolatedPath _).comp
        (measurable_crossoverCompactDecodedChartIncrements.comp (hZ₁ n))
    change (∫ ω in (V n) ⁻¹' Kᶜ,v n ω ∂ν n)≤e at hn
    rw [hvw n,← integral_indicator (hV hK.isClosed.measurableSet.compl)] at hn
    rw [← integral_indicator (hP hK.isClosed.measurableSet.compl)]
    refine (le_of_eq ?_).trans hn
    apply integral_congr_ae
    exact .of_forall fun ω ↦ by
      by_cases hω : ω∈U n
      · have hEq : V n ω=P n ω := by
          simp only [V,P,(hEqual n ω hω).2]
        have hm : ω∈(P n) ⁻¹' Kᶜ ↔ ω∈(V n) ⁻¹' Kᶜ := by
          change P n ω∈Kᶜ ↔ V n ω∈Kᶜ
          rw [hEq]
        by_cases hp : ω∈(P n) ⁻¹' Kᶜ
        · rw [Set.indicator_of_mem hp,Set.indicator_of_mem (hm.mp hp)]
        · rw [Set.indicator_of_notMem hp,Set.indicator_of_notMem (fun hv ↦ hp (hm.mpr hv))]
      · have hz : w n ω=0 := Set.indicator_of_notMem hω _
        simp only [Set.indicator,hz,ite_self]

end NHBandPoisson
