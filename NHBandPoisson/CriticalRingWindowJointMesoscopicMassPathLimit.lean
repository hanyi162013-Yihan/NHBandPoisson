module

public import NHBandPoisson.CriticalRingWindowJointMesoscopicLogPathLimit

/-! The rescaled physical mass path converges jointly with the full
profile to the profile's initial value times independent Brownian motion. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

local notation "Path" => C(unitInterval, ℝ)

def ringMesoscopicMassPath {L : ℕ} (W : ℝ) (b : Fin L) (f : Path) : Path :=
  (Real.sqrt W/Real.sqrt (b.val:ℝ)) •
    (f.comp (unitIntervalScaledTime (quadraticRingSiteTime b))-ContinuousMap.const unitInterval (f 0))

theorem continuous_ringMesoscopicMassPath {L : ℕ} (W : ℝ) (b : Fin L) :
    Continuous (ringMesoscopicMassPath W b) := by
  let T : Path →L[ℝ] Path :=
    (Real.sqrt W/Real.sqrt (b.val:ℝ)) •
      (ContinuousMap.compCLM ℝ ℝ (unitIntervalScaledTime (quadraticRingSiteTime b))-
        (ContinuousLinearMap.const ℝ unitInterval).comp (ContinuousMap.evalCLM ℝ (0:unitInterval)))
  exact T.continuous

def ringWindowMassMesoscopicPathProbability {W : ℕ} (k : ℕ) (left : Bool) (U : Set ℂ)
    (b : Fin (k+1)) : ProbabilityMeasure (Path × Path) :=
  (ringWindowScaledMassProbability (W := W) k left U).map
    (fun f ↦ (f,ringMesoscopicMassPath (W:ℝ) b f))

def ringMesoscopicMassPathFromLog (η : ℝ) (p : Path × Path) : Path × Path :=
  (p.1,(p.1 0) • (p.2*(expSubOneQuotient.comp (η • p.2))))

theorem continuous_ringMesoscopicMassPathFromLog (η : ℝ) :
    Continuous (ringMesoscopicMassPathFromLog η) := by
  unfold ringMesoscopicMassPathFromLog
  have hF : Continuous (fun p : Path × Path ↦ p.1 0) := (continuous_eval_const _).comp continuous_fst
  have hPath : Continuous (Prod.snd : Path × Path → Path) := continuous_snd
  have hS : Continuous (fun p : Path × Path ↦ η • p.2) := hPath.const_smul η
  have hE : Continuous (fun p : Path × Path ↦ expSubOneQuotient.comp (η • p.2)) :=
    (expSubOneQuotient.continuous_postcomp (X := unitInterval)).comp hS
  exact continuous_fst.prodMk (hF.smul (hPath.mul hE))

theorem ringMesoscopicMassPathFromLog_zero (p : Path × Path) :
    ringMesoscopicMassPathFromLog 0 p = criticalRingMassBrownianZoomReadout 1 p := by
  have hOne : expSubOneQuotient.comp (0:Path) = 1 := by
    ext t
    exact expSubOneQuotient_zero
  simp [ringMesoscopicMassPathFromLog,criticalRingMassBrownianZoomReadout,hOne]

theorem tendsto_ringMesoscopicMassPathFromLog_of_tendsto
    {η : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0))
    {p : ℕ → Path × Path} {q : Path × Path} (hp : Tendsto p atTop (𝓝 q)) :
    Tendsto (fun n ↦ ringMesoscopicMassPathFromLog (η n) (p n)) atTop
      (𝓝 (criticalRingMassBrownianZoomReadout 1 q)) := by
  have hf := continuous_fst.continuousAt.tendsto.comp hp
  have hz := continuous_snd.continuousAt.tendsto.comp hp
  have hScale := hη.smul hz
  have hExp := (expSubOneQuotient.continuous_postcomp (X := unitInterval)).continuousAt.tendsto.comp hScale
  have h := hf.prodMk_nhds (((continuous_eval_const (0:unitInterval)).continuousAt.tendsto.comp hf).smul
    (hz.mul hExp))
  exact ringMesoscopicMassPathFromLog_zero q ▸ h

set_option maxHeartbeats 9500000 in
theorem ringMesoscopicMassPath_eq_fromLog {L : ℕ} (W : ℝ) (hW : 0 < W)
    (b : Fin L) (hb : 0 < b.val) (f : Path) :
    let a := Real.sqrt ((L:ℝ)/W)
    let A := ringScaledBlockMassPath L a f
    let Z := criticalRingMassZoomPath (quadraticRingSiteTime b) f
    ringMesoscopicMassPath W b A =
      (ringMesoscopicMassPathFromLog (Real.sqrt ((b.val:ℝ)/W)) (A,Z)).2 := by
  intro a A Z
  let h := quadraticRingSiteTime b
  let c := Real.sqrt W/Real.sqrt (b.val:ℝ)
  let η := Real.sqrt ((b.val:ℝ)/W)
  have hb' : 0 < (b.val:ℝ) := Nat.cast_pos.mpr hb
  have hc : 0 < c := div_pos (Real.sqrt_pos.mpr hW) (Real.sqrt_pos.mpr hb')
  have hη : η = c⁻¹ := by
    unfold η c
    rw [Real.sqrt_div hb'.le,inv_div]
  have hScale : c*a = (Real.sqrt (h:ℝ))⁻¹ :=
    mesoscopicScale_mul_widthFactor (Nat.cast_pos.mpr b.pos) hW hb'
  ext t
  let u := unitIntervalScaledTime h t
  have hZ : Z t = c*(a*(f u-f 0)) := by
    change criticalRingMassZoomPath h f t = _
    rw [criticalRingMassZoomPath_apply,← hScale,mul_assoc]
  have hArg : η*Z t = a*(f u-f 0) := by
    rw [hη,hZ,← mul_assoc,inv_mul_cancel₀ hc.ne',one_mul]
  have hExp : A u-A 0 = A 0*(Real.exp (a*(f u-f 0))-1) := by
    let d := ringPathSiteMean L (exponentialPath a f)
    change d⁻¹*Real.exp (a*f u)-d⁻¹*Real.exp (a*f 0) =
      (d⁻¹*Real.exp (a*f 0))*(Real.exp (a*(f u-f 0))-1)
    rw [mul_sub a,Real.exp_sub]
    field_simp [(Real.exp_pos (a*f 0)).ne']
  change c*(A u-A 0) = A 0*(Z t*expSubOneQuotient (η*Z t))
  have hFactor (v : ℝ) : Real.exp v-1 = v*expSubOneQuotient v := exp_sub_one_factor v
  rw [hExp,← hArg,hFactor,hη]
  field_simp [hc.ne']

theorem ringWindowMassMesoscopicPathProbability_eq_map {W : ℕ} (hW : 0 < W)
    (k : ℕ) (left : Bool) (U : Set ℂ) (b : Fin (k+1)) (hb : 0 < b.val) :
    ringWindowMassMesoscopicPathProbability (W := W) k left U b =
      (ringWindowMassMesoscopicLogPathProbability (W := W) k left U b).map
        (ringMesoscopicMassPathFromLog (Real.sqrt ((b.val:ℝ)/(W:ℝ)))) := by
  let P := (ringWindowLogMassProbability (W := W) k left U : Measure Path)
  let A := ringScaledBlockMassPath (k+1) (Real.sqrt (((k+1:ℕ):ℝ)/(W:ℝ)))
  let T := criticalRingMassZoomPath (quadraticRingSiteTime b)
  let G (f : Path) := (A f,T f)
  let F (f : Path) := (f,ringMesoscopicMassPath (W:ℝ) b f)
  let D := ringMesoscopicMassPathFromLog (Real.sqrt ((b.val:ℝ)/(W:ℝ)))
  have hA : Measurable A := (continuous_ringScaledBlockMassPath (Nat.succ_pos _) _).measurable
  have hG : Measurable G := hA.prodMk (continuous_criticalRingMassZoomPath _).measurable
  have hF : Measurable F := measurable_id.prodMk (continuous_ringMesoscopicMassPath _ _).measurable
  have hD : Measurable D := (continuous_ringMesoscopicMassPathFromLog _).measurable
  have hEq : F ∘ A = D ∘ G := by
    funext f
    exact congrArg (fun y ↦ (A f,y)) (ringMesoscopicMassPath_eq_fromLog (W:ℝ) (Nat.cast_pos.mpr hW) b hb f)
  rw [ringWindowMassMesoscopicPathProbability,ringWindowScaledMassProbability_eq_map]
  apply ProbabilityMeasure.toMeasure_injective
  change (P.map A).map F = (P.map G).map D
  rw [Measure.map_map hF hA,Measure.map_map hD hG,hEq]

set_option maxHeartbeats 9500000 in
theorem tendsto_ringWindowMassMesoscopicPathProbability_of_profileLimit
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A₀ A : ℝ} (hA₀ : 0 < A₀) (hA : 0 < A)
    (hLower : ∀ᶠ n in atTop, A₀ ≤ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ))
    (hUpper : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hRadius : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(r n)^2) atTop (𝓝 0))
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hSub : ∀ n, ∀ z ∈ U n, ‖z‖ ≤ r n)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    (left : ℕ → Bool) (b : ∀ n, Fin (k n+1)) (hb : ∀ n, 0 < (b n).val)
    (hBlock : Tendsto (fun n ↦ (b n).val) atTop atTop)
    (hRate : Tendsto (fun n ↦ ((b n).val:ℝ)/((m n+2:ℕ):ℝ)) atTop (𝓝 0)) 
    {Q : ProbabilityMeasure Path}
    (hQ : Tendsto (fun n ↦ ringWindowScaledMassProbability (W := m n+2) (k n) (left n) (U n))
      atTop (𝓝 Q)) :
    Tendsto (fun n ↦ ringWindowMassMesoscopicPathProbability (W := m n+2) (k n) (left n) (U n) (b n))
      atTop (𝓝 ((Q.prod criticalRingLocalBrownianLaw).map (criticalRingMassBrownianZoomReadout 1))) := by
  have hLog := tendsto_ringWindowMassMesoscopicLogPathProbability_of_profileLimit
    m k hk hWidth hA₀ hA hLower hUpper r hr hr' hRadius U hU hSub hCount left b hb hBlock hRate hQ
  let η (n : ℕ) := Real.sqrt (((b n).val:ℝ)/((m n+2:ℕ):ℝ))
  have hW (n : ℕ) : 0 < ((m n+2:ℕ):ℝ) := by positivity
  have hη : Tendsto η atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp
      hRate
    simpa only [Real.sqrt_zero,Function.comp_def,η] using h
  have hMass := tendsto_probabilityMeasure_map_of_varying_readout hLog
    (fun n ↦ ringMesoscopicMassPathFromLog (η n)) (fun n ↦ (continuous_ringMesoscopicMassPathFromLog _).measurable)
    (criticalRingMassBrownianZoomReadout 1) (continuous_criticalRingMassBrownianZoomReadout 1)
    (fun _ hψ _ _ hp ↦ tendsto_ringMesoscopicMassPathFromLog_of_tendsto (hη.comp hψ) hp)
  exact hMass.congr fun n ↦ (ringWindowMassMesoscopicPathProbability_eq_map
    (show 0 < m n+2 by omega) (k n) (left n) (U n) (b n) (hb n)).symm

end NHBandPoisson
