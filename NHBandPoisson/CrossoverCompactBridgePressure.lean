module

public import NHBandPoisson.CrossoverCompactBridgeCubicJointPath
public import NHBandPoisson.CrossoverCompactChartDecodedPath
public import NHBandPoisson.CrossoverCompactClippedLikelihoodMoment
public import NHBandPoisson.CrossoverCompactSmoothWeightedTest
public import NHBandPoisson.GinibreAngularHeatCutoff
public import NHBandPoisson.CrossoverCompactCriticalLogAmplitude

/-! The clipped nonlinear compact likelihood has a positive scalar
normalizer and gives the compact Brownian bridge on bounded path tests. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology Matrix.Norms.Operator

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "V[" k "," l "]" => (Fin (l+1)×(Fin k×Fin k)→ℝ)
local notation "E[" k "]" => EuclideanSpace ℂ (Fin k×Fin k)
local notation "Path[" k "]" => C(unitInterval,E[k])

set_option maxHeartbeats 14000000 in
theorem exists_tendsto_crossoverCompactBridge_weightedPathTests_on_radius_with_pressure
    (k : ℕ) (hk : 0<k) {qMax q₀ τ : ℝ} (hqMax₀ : 0≤qMax) (hqMax₁ : qMax<1)
    (hq₀ : q₀∈Set.Icc (0:ℝ) qMax) (hτ : 0<τ)
    {RMax : ℝ} (hRMax : 0<RMax)
    (q : ℕ→ℝ) (hq : Tendsto q atTop (𝓝 q₀)) (hRange : ∀ n,q n∈Set.Icc (0:ℝ) qMax)
    (L : ℕ→ℕ) (hL : Tendsto L atTop atTop)
    (t W : ℕ→ℝ) (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0)) (hW : ∀ n,0<W n)
    (hScale : ∀ n,W n*(2*(1-q n)/3)*t n=1)
    (hRatio : Tendsto (fun n ↦ ((1+L n+1:ℕ):ℝ)/W n) atTop (𝓝 τ)) :
    let l n := 1+L n
    let ν n := ginibreSpectralHeatBridge k (t n) (l n)
    let T := τ/(2*(1-q₀)/3)
    let S := (2*(1-q₀)/3)⁻¹
    let hT : 0<T := div_pos hτ (by linarith only [hq₀.2,hqMax₁])
    ∃ (ε₀ : ℝ) (ζ : G[k]→M[k]) (X : ∀ n,(Fin (l n+1)→G[k])→V[k,l n])
      (σ : ℝ≥0) (B : ProbabilityMeasure Path[k]),
      0<ε₀ ∧ Measurable ζ ∧ (∀ u,(ζ u).IsHermitian) ∧ (∀ n,Measurable (X n)) ∧
      (∀ u,ginibreAngularStepEnergy u<ε₀ → ζ u=ginibreHermitianLogNear u.val ∧
        ginibreMatrixExponential (Complex.I • ζ u)=u.val) ∧
      (∀ n (u : Fin (l n+1)→G[k]),
        let p := (finRotate (l n+1)).symm
        let a := ginibreAngularIncrementWeight (q n)
        ginibreCyclicCoordinateTransfer p a (1-a) (X n u)=ginibreCyclicCoordinateEncode (ζ ∘ u)) ∧
      (∀ n (u : Fin (l n+1)→G[k]) i,‖ginibreCyclicCoordinateMatrix (X n u) i‖≤RMax) ∧
      (∀ n (u : Fin (l n+1)→G[k]),
        let p := (finRotate (l n+1)).symm
        let a := ginibreAngularIncrementWeight (q n)
        ginibreCyclicIncrementTransfer p a (1-a) (ginibreCyclicCoordinateMatrix (X n u))=ζ ∘ u) ∧
      (∀ᶠ n in atTop,∀ u : Fin (l n+1)→G[k],(∀ i,ginibreAngularStepEnergy (u i)<ε₀) →
        0<crossoverCompactCyclicHaarJacobian (q n) (X n u) ∧
        ∀ i,0<ginibreUnitaryHeatReal k (t n) (u i)) ∧
      (q₀=0 → crossoverCompactLogAmplitudeLimit k T S q₀-τ*(σ:ℝ)/2=
        τ*((-14*(k:ℝ)^3+7*(k:ℝ))/48+(k:ℝ)^3/2)) ∧
      crossoverCompactBridgeHasSchedules k hT B ∧
      ∀ ε : ℝ,0<ε → ε≤ε₀ → ∀ f : BoundedContinuousFunction Path[k] ℂ,
      let A n : Set (Fin (l n+1)→G[k]) := {u | ∀ i,ginibreAngularStepEnergy (u i)<ε}
      let Z n (u : Fin (l n+1)→G[k]) := crossoverCompactChartLogAmplitude
        (t n) (W n) (q n) (X n u) (ζ ∘ u) u
      let φ n (u : Fin (l n+1)→G[k]) :=
        (ginibreCyclicOrdinaryAngularAction (finRotate (l n+1)).symm (W n) (q n)
          (ginibreCyclicCoordinateMatrix (X n u))).im
      let I n (P : (Fin (l n+1)→G[k])→Path[k]) := ∫ u in A n,
        (Real.exp (Z n u):ℂ)*compactPhaseCharacter 1 (φ n u)*f (P u) ∂ν n
      let V := (Real.exp (crossoverCompactLogAmplitudeLimit k T S q₀-τ*(σ:ℝ)/2):ℂ)*
        (∫ p,f p ∂(B:Measure Path[k]))
      Tendsto (fun n ↦ I n (crossoverCompactBridgeInterpolatedPath (l n))) atTop (𝓝 V) ∧
      Tendsto (fun n ↦ I n (fun u ↦ crossoverCompactBridgeInterpolatedPath (l n)
        (crossoverCompactDecodedChartIncrements (X n u)))) atTop (𝓝 V) ∧
      Tendsto (fun n ↦ ∫ u,(ginibreAngularHeatCutoff ε u:ℂ)*
        ((Real.exp (Z n u):ℂ)*compactPhaseCharacter 1 (φ n u))*
        f (crossoverCompactBridgeInterpolatedPath (l n) (crossoverCompactDecodedChartIncrements (X n u))) ∂ν n)
        atTop (𝓝 V) := by
  intro l ν T S hT
  let δ := 1-qMax
  have hδ : 0<δ := sub_pos.mpr hqMax₁
  have hδ' : δ≤1 := sub_le_self _ hqMax₀
  have hBulk : ∀ᶠ n in atTop,0≤q n ∧ q n≤1-δ :=
    Eventually.of_forall fun n ↦ ⟨(hRange n).1,by dsimp only [δ]; linarith [(hRange n).2]⟩
  have hq₀' : q₀≤1-δ := by dsimp only [δ]; linarith [hq₀.2]
  have hl : Tendsto l atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by dsimp only [l]; omega) hL
  have hTime₀ := tendsto_crossoverCompactCriticalHeatTime hδ hq₀' q hq
    (hBulk.mono fun _ h ↦ h.2) t (fun n ↦ 1+L n+1) W hW
    (Eventually.of_forall hScale) hRatio
  have hTime : Tendsto (fun n ↦ (L n+2:ℝ)*t n) atTop (𝓝 T) := by
    refine hTime₀.congr fun n ↦ ?_
    push_cast
    ring
  have hTime' : Tendsto (fun n ↦ (l n+1:ℝ)*t n) atTop (𝓝 T) := by
    refine hTime.congr fun n ↦ ?_
    dsimp only [l]
    push_cast
    ring
  let c n := 2*(1-q n)/3
  have hc (n : ℕ) : 0<c n := by dsimp only [c]; linarith [(hRange n).2,hqMax₁]
  have hc₀ : 0<2*(1-q₀)/3 := by linarith [hq₀.2,hqMax₁]
  have hcLim : Tendsto c atTop (𝓝 (2*(1-q₀)/3)) :=
    ((hq.const_sub 1).const_mul 2).div_const 3
  have hWidth : Tendsto (fun n ↦ W n*t n) atTop (𝓝 S) := by
    refine (hcLim.inv₀ hc₀.ne').congr fun n ↦ ?_
    symm
    apply mul_left_cancel₀ (hc n).ne'
    rw [mul_inv_cancel₀ (hc n).ne']
    calc
      c n*(W n*t n)=W n*c n*t n := by ring
      _=1 := hScale n
  have hHeatScale (n : ℕ) : W n*(1-q n)/3=(2*t n)⁻¹ := by
    have hPos : 0<2*t n := mul_pos (by norm_num) (ht n)
    apply mul_right_cancel₀ hPos.ne'
    rw [inv_mul_cancel₀ hPos.ne']
    calc
      _ = W n*(2*(1-q n)/3)*t n := by ring
      _ = 1 := hScale n
  obtain ⟨εh,ζ,hεh,hζ,hHerm,hLog,hZero,X,hX,hTr,hNorm,hPhys,m,A,hm₀,hm,hA,hMem,hReal,hPhase⟩ :=
    exists_tendsto_crossoverCompactBridge_logLikelihood_on_radius k hk hT hqMax₀ hqMax₁
      hRMax L t W q ht ht₀ (fun n ↦ (hW n).le) hTime hL hWidth hHeatScale hq hRange hq₀
  obtain ⟨εM,C,hεM,hεMh,hC,hMom⟩ := exists_eventually_integral_sq_crossoverCompactChartLikelihood_le
    k hk hT hqMax₀ hqMax₁ hm₀.le hm hA hεh l t W q ht ht₀ hW hTime' hl hWidth hHeatScale hRange
    ζ hζ hHerm hLog X hX hTr hMem
  obtain ⟨t₀,εE,K,ht₀',hεE,_,_,hEnvelope⟩ :=
    exists_crossoverCompactChartLogAmplitude_envelope hk hqMax₀ hqMax₁ hm₀.le hm hA hεh ζ hHerm hLog
  let ε₀ := min εM εE
  have hPt : ∀ᶠ n in atTop,∀ u : Fin (l n+1)→G[k],(∀ i,ginibreAngularStepEnergy (u i)<ε₀) →
      0<crossoverCompactCyclicHaarJacobian (q n) (X n u) ∧
      ∀ i,0<ginibreUnitaryHeatReal k (t n) (u i) := by
    filter_upwards [ht₀.eventually_le_const ht₀'] with n hn u hu
    have h := hEnvelope (l n) (ht n) hn (hW n).le (hRange n) (hHeatScale n) (X n u) u
      (fun i ↦ (hu i).trans_le (min_le_right _ _)) (hTr n u) (hMem n u)
    exact ⟨h.1,h.2.1⟩
  obtain ⟨η,εc,σ,B,hεc,_,hη,_,_,hLogc,_,_,hVariance,hBridge,hJoint⟩ :=
    exists_tendsto_crossoverCompactBridgeCubicJointPath_with_variance k hk hδ hδ' hq₀.1 hq₀' hτ q hq hBulk
      L hL t ht ht₀ W hW (Eventually.of_forall hScale) hRatio 1 1 zero_lt_one zero_lt_one
  have hPressure (hZero : q₀=0) :
      crossoverCompactLogAmplitudeLimit k T S q₀-τ*(σ:ℝ)/2=
        τ*((-14*(k:ℝ)^3+7*(k:ℝ))/48+(k:ℝ)^3/2) := by
    have hT₀ : T=3*τ/2 := by dsimp only [T]; rw [hZero]; ring
    have hS₀ : S=3/2 := by dsimp only [S]; rw [hZero]; norm_num
    rw [hVariance hZero,hT₀,hS₀,hZero]
    exact crossoverCompactLogAmplitudeLimit_sub_cubicVariance_critical k τ
  refine ⟨ε₀,ζ,X,σ,B,lt_min hεM hεE,hζ,hHerm,hX,
    fun u hu ↦ hLog u (hu.trans_le ((min_le_left _ _).trans hεMh)),hTr,hNorm,hPhys,hPt,hPressure,hBridge,?_⟩
  intro ε hε hε₀' f D Z φ I V
  let μ n : ProbabilityMeasure (Fin (l n+1)→G[k]) :=
    ⟨ν n,isProbabilityMeasure_ginibreSpectralHeatBridge k (ht n) (l n)⟩
  let : ∀ n,IsProbabilityMeasure (ν n) := fun n ↦ isProbabilityMeasure_ginibreSpectralHeatBridge k (ht n) _
  let P n := crossoverCompactBridgeInterpolatedPath (k:=k) (l n)
  let θ n (u : Fin (l n+1)→G[k]) := crossoverCompactLinearCubicPhase (q n) (W n) (η ∘ u)
  let θ₀ n (u : Fin (l n+1)→G[k]) := crossoverCompactLinearCubicPhase (q n) (W n) (ζ ∘ u)
  have hPhase₀ : CrossoverTendstoInProbability ν (fun n u ↦ φ n u-θ₀ n u) 0 := by
    apply hPhase.congr
    intro n u
    rw [show θ₀ n u=_ from crossoverCompactLinearCubicPhase_eq_actionPhase (q n) (W n) (ζ ∘ u)]
  let Bad n : Set (Fin (l n+1)→G[k]) := {u | ∃ i,min εh εc≤ginibreAngularStepEnergy (u i)}
  have hBad := tendsto_measureReal_crossoverCompactBridge_exit_zero k hT (lt_min hεh hεc)
    l t ht ht₀ hTime' hl
  have hPhase' : CrossoverTendstoInProbability ν (fun n u ↦ φ n u-θ n u) 0 := by
    refine hPhase₀.congr_off Bad hBad (Eventually.of_forall fun n u hu ↦ ?_)
    have hSame : ζ ∘ u=η ∘ u := by
      funext i
      have hi : ginibreAngularStepEnergy (u i)<min εh εc := lt_of_not_ge fun hi ↦ hu ⟨i,hi⟩
      exact (hLog _ (hi.trans_le (min_le_left _ _))).1.trans (hLogc _ (hi.trans_le (min_le_right _ _))).1.symm
    dsimp only [θ,θ₀]
    rw [hSame]
  have hDExit : Tendsto (fun n ↦ (ν n).real (D n)ᶜ) atTop (𝓝 0) := by
    simpa only [D,Set.compl_ofPred,not_forall,not_lt] using
      tendsto_measureReal_crossoverCompactBridge_exit_zero k hT hε l t ht ht₀ hTime' hl
  have hMζ (n : ℕ) : Measurable (fun u : Fin (l n+1)→G[k] ↦ ζ ∘ u) :=
    measurable_pi_iff.mpr fun i ↦ hζ.comp (measurable_pi_apply i)
  have hθ (n : ℕ) : Measurable (θ n) := (measurable_crossoverCompactLinearCubicPhase _ _).comp
    (measurable_pi_iff.mpr fun i ↦ hη.comp (measurable_pi_apply i))
  have hφ (n : ℕ) : Measurable (φ n) := Complex.continuous_im.measurable.comp
    (measurable_crossoverCompactChartAction_comp (W n) (q n) (X n) (hX n))
  have hZ (n : ℕ) : Measurable (Z n) := measurable_crossoverCompactChartLogAmplitude_comp (t n)
    (W n) (q n) (X n) (fun u ↦ ζ ∘ u) id (hX n) (hMζ n) measurable_id (hTr n)
  obtain ⟨hD,hSq⟩ := hMom ε hε (hε₀'.trans (min_le_left _ _))
  have hPhaseDiff : ∀ e>0,Tendsto (fun n ↦ (μ n:Measure (Fin (l n+1)→G[k])).real
      {x | e < |φ n x-θ n x| }) atTop (𝓝 0) := by
    intro e he
    change Tendsto (fun n ↦ (ν n).real {x | e < |φ n x-θ n x| }) atTop (𝓝 0)
    simpa only [sub_zero] using hPhase' e he
  let G := (zeroMeanGaussianLaw σ).map (fun z : ℝ ↦ Real.sqrt τ*z)
  have hTest (Y : ∀ n,(Fin (l n+1)→G[k])→Path[k]) (hY : ∀ n,Measurable (Y n))
      (hJointY : Tendsto (fun n ↦ (μ n).map (fun u ↦ (θ n u,Y n u))) atTop (𝓝 (G.prod B))) :
      Tendsto (fun n ↦ I n (Y n)) atTop (𝓝 V) :=
    tendsto_crossoverCompactClippedGaussianWeightedTest μ Y θ φ Z hY hθ hφ hZ
      D hD hDExit hReal hPhaseDiff
      hC.le hSq σ hτ.le B hJointY f
  have hP (n : ℕ) : Measurable (P n) := measurable_crossoverCompactBridgeInterpolatedPath _
  refine ⟨hTest P hP hJoint,?_⟩
  let Y n (u : Fin (l n+1)→G[k]) := P n (crossoverCompactDecodedChartIncrements (X n u))
  have hY (n : ℕ) : Measurable (Y n) :=
    (hP n).comp (measurable_crossoverCompactDecodedChartIncrements.comp (hX n))
  have hJointY : Tendsto (fun n ↦ (μ n).map (fun u ↦ (θ n u,Y n u))) atTop (𝓝 (G.prod B)) := by
    refine tendsto_probabilityMeasure_map_of_coupled_dist_zero μ
      (fun n u ↦ (θ n u,Y n u)) (fun n u ↦ (θ n u,P n u))
      (fun n ↦ (hθ n).prodMk (hY n)) (fun n ↦ (hθ n).prodMk (hP n)) ?_ hJoint
    intro e he
    have h := tendsto_crossoverCompactDecodedChart_pathError_zero k hk hT hqMax₀ hqMax₁
      hm₀.le hm hA hεh l t q ht ht₀ hTime' hl hRange ζ (fun u hu ↦ (hLog u hu).1) X hTr hMem e he
    simpa only [Prod.dist_eq,dist_self,max_eq_right dist_nonneg,μ,ProbabilityMeasure.coe_mk,ν,Y,P] using h
  refine ⟨hTest Y hY hJointY,?_⟩
  let cut n : (Fin (l n+1)→G[k])→ℝ := ginibreAngularHeatCutoff ε
  have hCut (n : ℕ) : Measurable (cut n) := (continuous_ginibreAngularHeatCutoff ε).measurable
  have hCutRange (n : ℕ) (u : Fin (l n+1)→G[k]) : cut n u∈Set.Icc (0:ℝ) 1 :=
    ginibreAngularHeatCutoff_mem_Icc ε u
  have hSupport (n : ℕ) (u : Fin (l n+1)→G[k]) (hu : 0<cut n u) : u∈D n := by
    intro i
    exact lt_of_not_ge fun h ↦ hu.ne' (ginibreAngularHeatCutoff_eq_zero hε u i h)
  have hCutExit : Tendsto (fun n ↦ (ν n).real {u | cut n u≠1}) atTop (𝓝 0) := by
    have h := tendsto_measureReal_crossoverCompactBridge_exit_zero k hT (half_pos hε) l t ht ht₀ hTime' hl
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ h
    refine Eventually.of_forall fun n ↦ measureReal_mono (μ:=ν n) ?_ (measure_ne_top _ _)
    intro u hu
    by_contra hNo
    exact hu (ginibreAngularHeatCutoff_eq_one hε u (fun i ↦ (lt_of_not_ge fun hi ↦ hNo ⟨i,hi⟩).le))
  exact tendsto_crossoverCompactCutoffGaussianWeightedTest μ Y θ φ Z hY hθ hφ hZ
    cut hCut hCutRange D hSupport hCutExit hReal hPhaseDiff hC.le hSq σ hτ.le B hJointY f

theorem exists_tendsto_crossoverCompactBridge_weightedPathTests_on_radius
    (k : ℕ) (hk : 0<k) {qMax q₀ τ : ℝ} (hqMax₀ : 0≤qMax) (hqMax₁ : qMax<1)
    (hq₀ : q₀∈Set.Icc (0:ℝ) qMax) (hτ : 0<τ)
    {RMax : ℝ} (hRMax : 0<RMax)
    (q : ℕ→ℝ) (hq : Tendsto q atTop (𝓝 q₀)) (hRange : ∀ n,q n∈Set.Icc (0:ℝ) qMax)
    (L : ℕ→ℕ) (hL : Tendsto L atTop atTop)
    (t W : ℕ→ℝ) (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0)) (hW : ∀ n,0<W n)
    (hScale : ∀ n,W n*(2*(1-q n)/3)*t n=1)
    (hRatio : Tendsto (fun n ↦ ((1+L n+1:ℕ):ℝ)/W n) atTop (𝓝 τ)) :
    let l n := 1+L n
    let ν n := ginibreSpectralHeatBridge k (t n) (l n)
    let T := τ/(2*(1-q₀)/3)
    let S := (2*(1-q₀)/3)⁻¹
    let hT : 0<T := div_pos hτ (by linarith only [hq₀.2,hqMax₁])
    ∃ (ε₀ : ℝ) (ζ : G[k]→M[k]) (X : ∀ n,(Fin (l n+1)→G[k])→V[k,l n])
      (σ : ℝ≥0) (B : ProbabilityMeasure Path[k]),
      0<ε₀ ∧ Measurable ζ ∧ (∀ u,(ζ u).IsHermitian) ∧ (∀ n,Measurable (X n)) ∧
      (∀ u,ginibreAngularStepEnergy u<ε₀ → ζ u=ginibreHermitianLogNear u.val ∧
        ginibreMatrixExponential (Complex.I • ζ u)=u.val) ∧
      (∀ n (u : Fin (l n+1)→G[k]),
        let p := (finRotate (l n+1)).symm
        let a := ginibreAngularIncrementWeight (q n)
        ginibreCyclicCoordinateTransfer p a (1-a) (X n u)=ginibreCyclicCoordinateEncode (ζ ∘ u)) ∧
      (∀ n (u : Fin (l n+1)→G[k]) i,‖ginibreCyclicCoordinateMatrix (X n u) i‖≤RMax) ∧
      (∀ n (u : Fin (l n+1)→G[k]),
        let p := (finRotate (l n+1)).symm
        let a := ginibreAngularIncrementWeight (q n)
        ginibreCyclicIncrementTransfer p a (1-a) (ginibreCyclicCoordinateMatrix (X n u))=ζ ∘ u) ∧
      (∀ᶠ n in atTop,∀ u : Fin (l n+1)→G[k],(∀ i,ginibreAngularStepEnergy (u i)<ε₀) →
        0<crossoverCompactCyclicHaarJacobian (q n) (X n u) ∧
        ∀ i,0<ginibreUnitaryHeatReal k (t n) (u i)) ∧
      crossoverCompactBridgeHasSchedules k hT B ∧
      ∀ ε : ℝ,0<ε → ε≤ε₀ → ∀ f : BoundedContinuousFunction Path[k] ℂ,
      let A n : Set (Fin (l n+1)→G[k]) := {u | ∀ i,ginibreAngularStepEnergy (u i)<ε}
      let Z n (u : Fin (l n+1)→G[k]) := crossoverCompactChartLogAmplitude
        (t n) (W n) (q n) (X n u) (ζ ∘ u) u
      let φ n (u : Fin (l n+1)→G[k]) :=
        (ginibreCyclicOrdinaryAngularAction (finRotate (l n+1)).symm (W n) (q n)
          (ginibreCyclicCoordinateMatrix (X n u))).im
      let I n (P : (Fin (l n+1)→G[k])→Path[k]) := ∫ u in A n,
        (Real.exp (Z n u):ℂ)*compactPhaseCharacter 1 (φ n u)*f (P u) ∂ν n
      let V := (Real.exp (crossoverCompactLogAmplitudeLimit k T S q₀-τ*(σ:ℝ)/2):ℂ)*
        (∫ p,f p ∂(B:Measure Path[k]))
      Tendsto (fun n ↦ I n (crossoverCompactBridgeInterpolatedPath (l n))) atTop (𝓝 V) ∧
      Tendsto (fun n ↦ I n (fun u ↦ crossoverCompactBridgeInterpolatedPath (l n)
        (crossoverCompactDecodedChartIncrements (X n u)))) atTop (𝓝 V) ∧
      Tendsto (fun n ↦ ∫ u,(ginibreAngularHeatCutoff ε u:ℂ)*
        ((Real.exp (Z n u):ℂ)*compactPhaseCharacter 1 (φ n u))*
        f (crossoverCompactBridgeInterpolatedPath (l n) (crossoverCompactDecodedChartIncrements (X n u))) ∂ν n)
        atTop (𝓝 V) := by
  intro l ν T S hT
  obtain ⟨ε,ζ,X,σ,B,hε,hζ,hHerm,hX,hLog,hTr,hNorm,hPhys,hPos,_,hBridge,h⟩ :=
    exists_tendsto_crossoverCompactBridge_weightedPathTests_on_radius_with_pressure
      k hk hqMax₀ hqMax₁ hq₀ hτ hRMax q hq hRange L hL t W ht ht₀ hW hScale hRatio
  exact ⟨ε,ζ,X,σ,B,hε,hζ,hHerm,hX,hLog,hTr,hNorm,hPhys,hPos,hBridge,h⟩

theorem exists_tendsto_crossoverCompactBridge_weightedHeatAndDecodedPathTests
    (k : ℕ) (hk : 0<k) {qMax q₀ τ : ℝ} (hqMax₀ : 0≤qMax) (hqMax₁ : qMax<1)
    (hq₀ : q₀∈Set.Icc (0:ℝ) qMax) (hτ : 0<τ)
    (q : ℕ→ℝ) (hq : Tendsto q atTop (𝓝 q₀)) (hRange : ∀ n,q n∈Set.Icc (0:ℝ) qMax)
    (L : ℕ→ℕ) (hL : Tendsto L atTop atTop)
    (t W : ℕ→ℝ) (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0)) (hW : ∀ n,0<W n)
    (hScale : ∀ n,W n*(2*(1-q n)/3)*t n=1)
    (hRatio : Tendsto (fun n ↦ ((1+L n+1:ℕ):ℝ)/W n) atTop (𝓝 τ)) :
    let l n := 1+L n
    let ν n := ginibreSpectralHeatBridge k (t n) (l n)
    let T := τ/(2*(1-q₀)/3)
    let S := (2*(1-q₀)/3)⁻¹
    let hT : 0<T := div_pos hτ (by linarith only [hq₀.2,hqMax₁])
    ∃ (ε₀ : ℝ) (ζ : G[k]→M[k]) (X : ∀ n,(Fin (l n+1)→G[k])→V[k,l n])
      (σ : ℝ≥0) (B : ProbabilityMeasure Path[k]),
      0<ε₀ ∧ Measurable ζ ∧ (∀ u,(ζ u).IsHermitian) ∧ (∀ n,Measurable (X n)) ∧
      (∀ u,ginibreAngularStepEnergy u<ε₀ → ζ u=ginibreHermitianLogNear u.val ∧
        ginibreMatrixExponential (Complex.I • ζ u)=u.val) ∧
      (∀ n (u : Fin (l n+1)→G[k]),
        let p := (finRotate (l n+1)).symm
        let a := ginibreAngularIncrementWeight (q n)
        ginibreCyclicCoordinateTransfer p a (1-a) (X n u)=ginibreCyclicCoordinateEncode (ζ ∘ u)) ∧
      crossoverCompactBridgeHasSchedules k hT B ∧
      ∀ ε : ℝ,0<ε → ε≤ε₀ → ∀ f : BoundedContinuousFunction Path[k] ℂ,
      let A n : Set (Fin (l n+1)→G[k]) := {u | ∀ i,ginibreAngularStepEnergy (u i)<ε}
      let Z n (u : Fin (l n+1)→G[k]) := crossoverCompactChartLogAmplitude
        (t n) (W n) (q n) (X n u) (ζ ∘ u) u
      let φ n (u : Fin (l n+1)→G[k]) :=
        (ginibreCyclicOrdinaryAngularAction (finRotate (l n+1)).symm (W n) (q n)
          (ginibreCyclicCoordinateMatrix (X n u))).im
      let I n (P : (Fin (l n+1)→G[k])→Path[k]) := ∫ u in A n,
        (Real.exp (Z n u):ℂ)*compactPhaseCharacter 1 (φ n u)*f (P u) ∂ν n
      let V := (Real.exp (crossoverCompactLogAmplitudeLimit k T S q₀-τ*(σ:ℝ)/2):ℂ)*
        (∫ p,f p ∂(B:Measure Path[k]))
      Tendsto (fun n ↦ I n (crossoverCompactBridgeInterpolatedPath (l n))) atTop (𝓝 V) ∧
      Tendsto (fun n ↦ I n (fun u ↦ crossoverCompactBridgeInterpolatedPath (l n)
        (crossoverCompactDecodedChartIncrements (X n u)))) atTop (𝓝 V) := by
  intro l ν T S hT
  obtain ⟨ε₀,ζ,X,σ,B,hε₀,hζ,hHerm,hX,hLog,hTr,_,_,_,hBridge,hTests⟩ :=
    exists_tendsto_crossoverCompactBridge_weightedPathTests_on_radius k hk hqMax₀ hqMax₁
      hq₀ hτ zero_lt_one q hq hRange L hL t W ht ht₀ hW hScale hRatio
  refine ⟨ε₀,ζ,X,σ,B,hε₀,hζ,hHerm,hX,hLog,hTr,hBridge,?_⟩
  intro ε he hle f A Z φ I V
  exact ⟨(hTests ε he hle f).1,(hTests ε he hle f).2.1⟩

theorem exists_tendsto_crossoverCompactBridge_weightedPathTests
    (k : ℕ) (hk : 0<k) {qMax q₀ τ : ℝ} (hqMax₀ : 0≤qMax) (hqMax₁ : qMax<1)
    (hq₀ : q₀∈Set.Icc (0:ℝ) qMax) (hτ : 0<τ)
    (q : ℕ→ℝ) (hq : Tendsto q atTop (𝓝 q₀)) (hRange : ∀ n,q n∈Set.Icc (0:ℝ) qMax)
    (L : ℕ→ℕ) (hL : Tendsto L atTop atTop)
    (t W : ℕ→ℝ) (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0)) (hW : ∀ n,0<W n)
    (hScale : ∀ n,W n*(2*(1-q n)/3)*t n=1)
    (hRatio : Tendsto (fun n ↦ ((1+L n+1:ℕ):ℝ)/W n) atTop (𝓝 τ)) :
    let l n := 1+L n
    let ν n := ginibreSpectralHeatBridge k (t n) (l n)
    let T := τ/(2*(1-q₀)/3)
    let S := (2*(1-q₀)/3)⁻¹
    let hT : 0<T := div_pos hτ (by linarith only [hq₀.2,hqMax₁])
    ∃ (ε₀ : ℝ) (ζ : G[k]→M[k]) (X : ∀ n,(Fin (l n+1)→G[k])→V[k,l n])
      (σ : ℝ≥0) (B : ProbabilityMeasure Path[k]),
      0<ε₀ ∧ Measurable ζ ∧ (∀ u,(ζ u).IsHermitian) ∧ (∀ n,Measurable (X n)) ∧
      (∀ u,ginibreAngularStepEnergy u<ε₀ → ζ u=ginibreHermitianLogNear u.val ∧
        ginibreMatrixExponential (Complex.I • ζ u)=u.val) ∧
      (∀ n (u : Fin (l n+1)→G[k]),
        let p := (finRotate (l n+1)).symm
        let a := ginibreAngularIncrementWeight (q n)
        ginibreCyclicCoordinateTransfer p a (1-a) (X n u)=ginibreCyclicCoordinateEncode (ζ ∘ u)) ∧
      crossoverCompactBridgeHasSchedules k hT B ∧
      ∀ ε : ℝ,0<ε → ε≤ε₀ → ∀ f : BoundedContinuousFunction Path[k] ℂ,
      let A n : Set (Fin (l n+1)→G[k]) := {u | ∀ i,ginibreAngularStepEnergy (u i)<ε}
      let Z n (u : Fin (l n+1)→G[k]) := crossoverCompactChartLogAmplitude
        (t n) (W n) (q n) (X n u) (ζ ∘ u) u
      let φ n (u : Fin (l n+1)→G[k]) :=
        (ginibreCyclicOrdinaryAngularAction (finRotate (l n+1)).symm (W n) (q n)
          (ginibreCyclicCoordinateMatrix (X n u))).im
      Tendsto (fun n ↦ ∫ u in A n,
        (Real.exp (Z n u):ℂ)*compactPhaseCharacter 1 (φ n u)*f (crossoverCompactBridgeInterpolatedPath (l n) u)
        ∂ν n)
        atTop (𝓝 ((Real.exp (crossoverCompactLogAmplitudeLimit k T S q₀-τ*(σ:ℝ)/2):ℂ)*
          (∫ p,f p ∂(B:Measure Path[k])))) := by
  intro l ν T S hT
  obtain ⟨ε₀,ζ,X,σ,B,hε₀,hζ,hHerm,hX,hLog,hTr,hBridge,hTests⟩ :=
    exists_tendsto_crossoverCompactBridge_weightedHeatAndDecodedPathTests k hk hqMax₀ hqMax₁
      hq₀ hτ q hq hRange L hL t W ht ht₀ hW hScale hRatio
  exact ⟨ε₀,ζ,X,σ,B,hε₀,hζ,hHerm,hX,hLog,hTr,hBridge,
    fun ε he hle f ↦ (hTests ε he hle f).1⟩

end NHBandPoisson
