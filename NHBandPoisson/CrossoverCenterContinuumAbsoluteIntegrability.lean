module

public import NHBandPoisson.CrossoverCenterBoundedStrictIntegral
public import NHBandPoisson.CrossoverCenterFiniteNormBound
public import NHBandPoisson.CrossoverCenterContinuumNormTests
public import NHBandPoisson.CrossoverCenterRetainedCoefficientLimit

/-! Absolute integrability of the full strict-entry continuum pin
follows from the uniform absolute bound on the finite physical pin. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ENNReal Topology BoundedContinuousFunction Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k+1)
local notation "I[" k "]" => FlagLowerEntry (k+1)→ℂ
local notation "G[" k "]" => ComplexUnitary F[k]
local notation "P[" k "]" => C(unitInterval,EuclideanSpace ℂ (F[k]×F[k]))
local notation "X[" k "]" => (C(unitInterval,F[k]→ℝ)×C(unitInterval,F[k]→F[k]→ℂ))
local notation "Ω[" k "]" => (G[k]×I[k])×(P[k]×X[k])

set_option maxHeartbeats 14000000 in
theorem exists_crossoverCenterChart_with_absoluteIntegrability
    (k : ℕ) (L W : ℕ→ℕ) (hL : Tendsto L atTop atTop)
    (hW : ∀ n,0<W n) (hWidth : Tendsto W atTop atTop)
    {τ : ℝ} (hτ : 0<τ)
    (hRatio : Tendsto (fun n ↦ ((1+L n+1:ℕ):ℝ)/(W n:ℝ)) atTop (𝓝 τ)) :
    let T := τ/(2/3)
    let hT : 0<T := div_pos hτ (by norm_num)
    let η := (ENNReal.ofReal (Real.pi⁻¹))^Fintype.card (FlagLowerEntry (k+1)) • (volume : Measure I[k])
    ∃ (δ : ℝ) (ζ : G[k]→Matrix F[k] F[k] ℂ)
      (Z : ∀ n,(Fin (1+L n+1)→G[k])→(Fin (1+L n+1)×(F[k]×F[k])→ℝ))
      (B : ProbabilityMeasure P[k]) (F : ProbabilityMeasure X[k]),
      0<δ ∧ Measurable ζ ∧ (∀ n,Measurable (Z n)) ∧
      CrossoverCenterAngularChart (k+1) (fun n ↦ 1+L n) δ ζ Z ∧
      crossoverCompactBridgeHasSchedules (k+1) hT B ∧
      (∀ᵐ p ∂(B:Measure P[k]),p∈crossoverSourceCompactBasedLoopSet (k+1)) ∧
      F=crossoverCholeskyEndpointBridge hT (fun _ ↦ 0) k (crossoverCholeskyEndpointZero k) ∧
      (∃ C : ℝ≥0∞, C≠⊤ ∧ ∀ᶠ n in atTop,
        let t := 3/(2*(W n:ℝ))
        ((ginibreSpectralHeatBridge (k+1) t (1+L n)).withDensity
          (fun ω ↦ ENNReal.ofReal (crossoverCenterAngularCompactLikelihood δ t ζ (Z n) ω))) univ≤C) ∧
      CrossoverCenterBoundedStrictTests k L W τ δ ζ Z B F ∧
      ∀ d : F[k]→ℂ, Integrable
        (fun z ↦ crossoverCenterContinuumWindingSource d z*crossoverCenterContinuumBorderAt τ d z)
        (((complexUnitaryHaar F[k]).prod η).prod ((B:Measure P[k]).prod (F:Measure X[k]))) := by
  classical
  intro T hT η
  let l n := 1+L n
  let t n := 3/(2*(W n:ℝ))
  have hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hWidth
  have hl : Tendsto l atTop atTop := tendsto_atTop_mono (fun n ↦ Nat.le_add_left _ _) hL
  have hL' : ∀ᶠ n in atTop,3≤l n+1 := (hL.eventually_ge_atTop 1).mono fun n hn ↦ by unfold l; omega
  have hRatio' : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ) := by
    simpa only [l,Nat.cast_add,Nat.cast_one] using hRatio
  obtain ⟨δ,ζ,Z,B,F,hδ,hζ,hZ,hChart,hBridge,hLoop,hFrame,⟨C,hC,hMass⟩,hBounded⟩ :=
    exists_crossoverCenterJoint_winding_boundedStrictIntegral k L W hL hW hWide hτ hRatio
  refine ⟨δ,ζ,Z,B,F,hδ,hζ,hZ,hChart,hBridge,hLoop,hFrame,⟨C,hC,hMass⟩,hBounded,?_⟩
  intro d
  let A := complexUnitaryHaar F[k]
  let μ := (A.prod η).prod ((B:Measure P[k]).prod (F:Measure X[k]))
  let R (j : ℕ) := (j:ℝ)+1
  have hR (j : ℕ) : 0<R j := by unfold R; positivity
  have hRinf : Tendsto R atTop atTop := tendsto_atTop.2 fun v ↦
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop v).mono fun j hj ↦ by
      unfold R
      linarith
  obtain ⟨a,ha,hCoeff⟩ := exists_tendsto_crossoverCenterRetainedOrdinaryCoefficient_pos
    k l W hl hW hWidth hτ hRatio'
  have ha' : 0<a/2 := half_pos ha
  have hCoeff' := hCoeff.eventually_const_le (half_lt_self ha)
  obtain ⟨M,hM,HM⟩ := exists_eventually_lintegral_norm_crossoverSpatialPinCoordinateWeight_le k
    (K:=0) (B:=‖diagonal d‖) hτ le_rfl (norm_nonneg _) l W hl hWidth hW hRatio'
  have hPin := HM (fun _ ↦ d) (fun _ ↦ 0) (.of_forall fun _ ↦ ⟨le_rfl,fun _ ↦ by simp⟩)
  let c := Real.exp (-τ*(k+1:ℝ)^3/2)
  let w := Real.exp (τ*((-14*(k+1:ℝ)^3+7*(k+1:ℝ))/48+(k+1:ℝ)^3/2))
  have hc : 0<c := Real.exp_pos _
  have hw : 0<w := Real.exp_pos _
  let D := M.toReal/(a/2)+1
  refine integrable_crossoverCenterContinuumPin_of_clippedBounds τ d μ R hR hRinf
    (C:=ENNReal.ofReal (D/(c*w))) ENNReal.ofReal_ne_top ?_
  intro j
  let ηⱼ := η.restrict (Metric.closedBall (0 : I[k]) (R j))
  let α := A.prod ηⱼ
  let ν := α.prod ((B:Measure P[k]).prod (F:Measure X[k]))
  let m := (fun z : Ω[k] ↦ z.1.2) ⁻¹' Metric.closedBall 0 (R j)
  let : IsFiniteMeasure ηⱼ := by
    unfold ηⱼ η
    rw [Measure.restrict_smul]
    constructor
    rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ]
    have hs : IsCompact (Metric.closedBall (0 : I[k]) (R j)) := isCompact_closedBall _ _
    exact ENNReal.mul_lt_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top).lt_top hs.measure_lt_top
  let : IsFiniteMeasure α := by unfold α; infer_instance
  let : IsFiniteMeasure ν := by unfold ν; infer_instance
  have hν : μ.restrict m=ν := by
    unfold μ ν
    rw [show m=((univ : Set G[k])×ˢMetric.closedBall (0 : I[k]) (R j)) ×ˢ
      (univ : Set (P[k]×X[k])) by
        ext z
        change z.1.2∈Metric.closedBall 0 (R j) ↔
          ((z.1.1∈(univ : Set G[k]) ∧ z.1.2∈Metric.closedBall 0 (R j)) ∧ z.2∈univ)
        simp only [mem_univ,true_and,and_true]]
    rw [← Measure.restrict_prod_eq_prod_univ]
    unfold α ηⱼ
    rw [← Measure.prod_restrict (μ:=A) (ν:=η),Measure.restrict_univ]
  let g := fun a : G[k] ↦ crossoverCenterSourcePhaseCompensator a d
  have hg : Measurable (fun z : G[k]×P[k] ↦ g z.1 z.2) :=
    (continuous_crossoverCenterSourcePhaseCompensator d).measurable
  have hg₁ (a : G[k]) : ‖g a‖≤1 := norm_crossoverCenterSourcePhaseCompensator_le a d
  let f := crossoverCenterNormClip (R j) (hR j)
  have hf (z : ℂ) : ‖f z‖≤‖z‖ := by
    rw [show f z=(min (R j) ‖z‖:ℝ) from crossoverCenterNormClip_apply (hR j) z,
      Complex.norm_real,Real.norm_of_nonneg (le_min (hR j).le (norm_nonneg _))]
    exact min_le_right _ _
  let rEdge := c+1
  have hrEdge : 0<rEdge := by unfold rEdge; positivity
  let fEdge := crossoverComplexClip rEdge hrEdge
  obtain ⟨b,hb,hbδ,hFinite⟩ := hChart.exists_eventually_norm_integral_finiteMarkedTest_le hδ hζ hZ hW
    hWidth hl hL' hτ hRatio' hC hM ha' hCoeff' (fun _ ↦ d) hPin hMass
    (hR j) (crossoverCenterSourceWeightRadius_pos d) hrEdge g hg hg₁ f hf
  have hLim := hBounded b hb hbδ g hg hg₁ (fun _ ↦ d) d tendsto_const_nhds ηⱼ f fEdge
    (uniformContinuous_crossoverCenterNormClip (hR j))
  let u := ∫ z, ‖crossoverCenterContinuumWindingSource d z‖ *
    min (R j) ‖crossoverCenterContinuumBorderAt τ d z‖ ∂ν
  have hu : 0≤u := integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (le_min (hR j).le (norm_nonneg _))
  have hFEdge : fEdge ((c:ℝ):ℂ)=(c:ℂ) := crossoverComplexClip_eq_self_of_norm_le hrEdge
    (by rw [Complex.norm_real,Real.norm_of_nonneg hc.le]; exact le_add_of_nonneg_right zero_le_one)
  let J₀ (a : G[k]×I[k]) (v : P[k]×X[k]) :=
    crossoverSourceCompactWindingSignTest (k+1) (k+1) v.1 *
      ((g a.1 v.1*crossoverCenterContinuumSourceAt d (a,v)) *
        f (crossoverCenterContinuumBorderAt τ d (a,v)))
  have hEq : (∫ a, fEdge (Complex.exp ((-τ*(k+1:ℝ)^3/2:ℝ):ℂ))*
      (∫ v,(w:ℂ)*J₀ a v ∂(B:Measure P[k]).prod (F:Measure X[k])) ∂α) =
      ((c*w*u:ℝ):ℂ) := by
    rw [← Complex.ofReal_exp,show Real.exp (-τ*(k+1:ℝ)^3/2)=c from rfl,hFEdge]
    simp_rw [integral_const_mul]
    rw [integral_prod_crossoverCenterContinuumCompensatedNormClip τ d α
      (B:Measure P[k]) (F:Measure X[k]) hLoop (hR j)]
    push_cast
    ring
  let t n := 3/(2*(W n:ℝ))
  let νU n := (ginibreSpectralHeatBridge (k+1) (t n) (l n)).withDensity
    (fun u ↦ ENNReal.ofReal (crossoverCenterAngularCompactLikelihood b (t n) ζ (Z n) u))
  let ρ n := Measure.pi (fun _ : Fin (l n+1) ↦ ginibreScaledWishartLaw (W n:ℝ) (W n) (k+1))
  let Q n := ginibreFrameNormalizedTrueTangentMeasure k (l n) (W n) 0
  let fN n := crossoverCenterFiniteMarkedTest (W n) d (Z n) g
    (crossoverComplexClip (crossoverCenterSourceWeightRadius d) (crossoverCenterSourceWeightRadius_pos d))
    f fEdge
  let FN (n : ℕ) := ∫ z,(crossoverCenterWishartFieldDetPower (k+1) z.2.1.2).toReal • fN n z
    ∂α.prod (((νU n).prod (ρ n)).prod (Q n))
  have hLim' : Tendsto FN atTop (𝓝 ((c*w*u:ℝ):ℂ)) := by
    rw [← hEq]
    simpa only [FN,fN,νU,ρ,Q,α,A,l,t,J₀,crossoverCenterFiniteMarkedTest,
      crossoverCenterOrdinaryChartPhase,Function.comp_def,Function.comp_apply,crossoverCenterContinuumSourceAt,
      crossoverCenterContinuumBorderAt,w,mul_assoc] using hLim
  have hULim : ‖((c*w*u:ℝ):ℂ)‖≤D := by
    apply le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hLim') hFinite
  have hCwu : 0≤c*w*u := mul_nonneg (mul_nonneg hc.le hw.le) hu
  have hReal : c*w*u≤D := by
    simpa only [Complex.norm_real,Real.norm_of_nonneg hCwu] using hULim
  rw [hν,← ofReal_integral_crossoverCenterContinuumNormClip_eq_lintegral τ d ν ?_ (hR j)]
  · apply ENNReal.ofReal_le_ofReal
    apply (le_div_iff₀ (mul_pos hc hw)).mpr
    rwa [mul_comm]
  · exact ((Measure.quasiMeasurePreserving_fst (μ:=(B:Measure P[k])) (ν:=(F:Measure X[k]))).comp
      (Measure.quasiMeasurePreserving_snd (μ:=α) (ν:=(B:Measure P[k]).prod (F:Measure X[k])))).ae hLoop

theorem exists_integrable_crossoverCenterContinuumPin_critical
    (k : ℕ) (L W : ℕ→ℕ) (hL : Tendsto L atTop atTop)
    (hW : ∀ n,0<W n) (hWidth : Tendsto W atTop atTop)
    {τ : ℝ} (hτ : 0<τ)
    (hRatio : Tendsto (fun n ↦ ((1+L n+1:ℕ):ℝ)/(W n:ℝ)) atTop (𝓝 τ)) :
    let T := τ/(2/3)
    let hT : 0<T := div_pos hτ (by norm_num)
    let η := (ENNReal.ofReal (Real.pi⁻¹))^Fintype.card (FlagLowerEntry (k+1)) • (volume : Measure I[k])
    ∃ (B : ProbabilityMeasure P[k]) (F : ProbabilityMeasure X[k]),
      crossoverCompactBridgeHasSchedules (k+1) hT B ∧
      (∀ᵐ p ∂(B:Measure P[k]),p∈crossoverSourceCompactBasedLoopSet (k+1)) ∧
      ∀ d : F[k]→ℂ, Integrable
        (fun z ↦ crossoverCenterContinuumWindingSource d z*crossoverCenterContinuumBorderAt τ d z)
        (((complexUnitaryHaar F[k]).prod η).prod ((B:Measure P[k]).prod (F:Measure X[k]))) := by
  intro T hT η
  obtain ⟨_,_,_,B,F,_,_,_,_,hBridge,hLoop,_,_,_,hInt⟩ :=
    exists_crossoverCenterChart_with_absoluteIntegrability k L W hL hW hWidth hτ hRatio
  exact ⟨B,F,hBridge,hLoop,hInt⟩

end NHBandPoisson
