module

public import NHBandPoisson.CrossoverCenterContinuumAbsoluteIntegrability
public import NHBandPoisson.CrossoverCenterContinuumSignedTests
public import NHBandPoisson.CrossoverCenterFiniteUnclipping
public import NHBandPoisson.CrossoverCenterRetainedPrefactor

/-! The full signed pin limit at moving microscopic offsets. -/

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

/-- The normalized signed pin before changing back to divided Haar coordinates. -/
def crossoverCenterNormalizedPin (k l W : ℕ) (d : F[k]→ℂ) : ℂ :=
  ((crossoverSpatialCenteredDividedPrefactor k l (W-(k+1)) /
    ginibreMicroscopicDividedScale (k+1) (W*(l+1)):ℝ):ℂ) *
    ∫ z,crossoverSpatialPinCoordinateWeight k l W d 0 z ∂crossoverSpatialPinProductMeasure k l W

/-- The continuum expression including the heat return and pressure prefactor. -/
def crossoverCenterCriticalPin (k : ℕ) (τ : ℝ)
    (B : ProbabilityMeasure P[k]) (F : ProbabilityMeasure X[k]) (d : F[k]→ℂ) : ℂ :=
  crossoverCompactPrefactor (k+1) τ (ginibreFlatCompactVolumeConstant (k+1)) *
    ∫ z,crossoverCenterContinuumWindingSource d z*crossoverCenterContinuumBorderAt τ d z
    ∂((complexUnitaryHaar F[k]).prod
      ((ENNReal.ofReal (Real.pi⁻¹))^Fintype.card (FlagLowerEntry (k+1)) • (volume : Measure I[k]))).prod
      ((B:Measure P[k]).prod (F:Measure X[k]))

set_option maxHeartbeats 18000000 in
theorem exists_tendsto_crossoverCenterNormalizedPin_critical
    (k : ℕ) (L W : ℕ→ℕ) (hL : Tendsto L atTop atTop)
    (hW : ∀ n,0<W n) (hWidth : Tendsto W atTop atTop) {τ : ℝ} (hτ : 0<τ)
    (hRatio : Tendsto (fun n ↦ ((1+L n+1:ℕ):ℝ)/(W n:ℝ)) atTop (𝓝 τ)) :
    let T := τ/(2/3)
    let hT : 0<T := div_pos hτ (by norm_num)
    let η := (ENNReal.ofReal (Real.pi⁻¹))^Fintype.card (FlagLowerEntry (k+1)) • (volume : Measure I[k])
    ∃ (B : ProbabilityMeasure P[k]) (F : ProbabilityMeasure X[k]),
      crossoverCompactBridgeHasSchedules (k+1) hT B ∧
      F=crossoverCholeskyEndpointBridge hT (fun _ ↦ 0) k (crossoverCholeskyEndpointZero k) ∧
      (∀ d : F[k]→ℂ, Integrable
        (fun z ↦ crossoverCenterContinuumWindingSource d z*crossoverCenterContinuumBorderAt τ d z)
        (((complexUnitaryHaar F[k]).prod η).prod ((B:Measure P[k]).prod (F:Measure X[k])))) ∧
      ∀ (dN : ℕ→F[k]→ℂ) (d : F[k]→ℂ), Tendsto dN atTop (𝓝 d) →
        Tendsto (fun n ↦ crossoverCenterNormalizedPin k (1+L n) (W n) (dN n))
          atTop (𝓝 (crossoverCenterCriticalPin k τ B F d)) := by
  classical
  intro T hT η
  let l n := 1+L n
  let t n := 3/(2*(W n:ℝ))
  let A := complexUnitaryHaar F[k]
  have hl : Tendsto l atTop atTop := tendsto_atTop_mono (fun n ↦ Nat.le_add_left _ _) hL
  have hl' : ∀ᶠ n in atTop,3≤l n+1 := (hL.eventually_ge_atTop 1).mono fun n hn ↦ by unfold l; omega
  have hRatio' : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ) := by
    simpa only [l,Nat.cast_add,Nat.cast_one] using hRatio
  obtain ⟨δ,ζ,Z,B,F,hδ,hζ,hZ,hChart,hBridge,hLoop,hFrame,⟨C,hC,hMass⟩,hBounded,hAbs⟩ :=
    exists_crossoverCenterChart_with_absoluteIntegrability k L W hL hW hWidth hτ hRatio
  refine ⟨B,F,hBridge,hFrame,hAbs,?_⟩
  intro dN d hdN
  let μ := (A.prod η).prod ((B:Measure P[k]).prod (F:Measure X[k]))
  let R (j : ℕ) := (j:ℝ)+1
  have hR (j : ℕ) : 0<R j := by unfold R; positivity
  have hRinf : Tendsto R atTop atTop := tendsto_atTop.2 fun v ↦
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop v).mono fun j hj ↦ by
      unfold R
      linarith
  have hR₁ (j : ℕ) : 1≤R j := le_add_of_nonneg_left (Nat.cast_nonneg _)
  let θ n := (crossoverCenterRetainedOrdinaryCoefficient k (l n) (W n)).toReal
  let p n := W n-(k+1)
  let Λ n := crossoverSpatialCenteredDividedPrefactor k (l n) (p n) /
    ginibreMicroscopicDividedScale (k+1) (W n*(l n+1))
  let c := Real.exp (-τ*(k+1:ℝ)^3/2)
  let w := Real.exp (τ*((-14*(k+1:ℝ)^3+7*(k+1:ℝ))/48+(k+1:ℝ)^3/2))
  let Ξ := crossoverCompactPrefactor (k+1) τ (ginibreFlatCompactVolumeConstant (k+1))
  obtain ⟨a,ha,hθ⟩ := exists_tendsto_crossoverCenterRetainedOrdinaryCoefficient_pos
    k l W hl hW hWidth hτ hRatio'
  have hθBounds : ∀ᶠ n in atTop,a/2≤θ n ∧ θ n≤a+1 :=
    (hθ.eventually_const_le (half_lt_self ha)).and (hθ.eventually_le_const (by linarith))
  have hApprox := hChart.exists_eventually_integral_finiteMarkedTest_approximates_pin hδ hζ hZ hW
    hWidth hl hl' hτ hRatio' hC (half_pos ha) hθBounds dN d hdN hMass
  have hp : Tendsto p atTop atTop := tendsto_atTop.2 fun b ↦
    (hWidth.eventually_ge_atTop (b+(k+1))).mono fun n hn ↦ by unfold p; omega
  have hWeq : ∀ᶠ n in atTop,(k+1)+p n=W n :=
    (hWidth.eventually_ge_atTop (k+1)).mono fun n hn ↦ Nat.add_sub_of_le hn
  have hRatio'' : Tendsto (fun n ↦ (l n+1:ℝ)/(((k+1)+p n:ℕ):ℝ)) atTop (𝓝 τ) :=
    hRatio'.congr' (hWeq.mono fun n hn ↦ by
      change (l n+1:ℝ)/(W n:ℝ)=(l n+1:ℝ)/(((k+1)+p n:ℕ):ℝ)
      rw [hn])
  obtain ⟨q,hq,hΛ₀⟩ := exists_tendsto_crossoverSpatialCenteredDividedPrefactor_div_scale k l p hτ hl hp hRatio''
  let u := Real.exp (τ*(k+1:ℝ)^3/2)*q
  have hu : 0<u := mul_pos (Real.exp_pos _) hq
  have hΛ : Tendsto Λ atTop (𝓝 u) := by
    have hΛ₁ := hΛ₀
    rw [Nat.cast_add,Nat.cast_one] at hΛ₁
    refine hΛ₁.congr' ?_
    filter_upwards [hWeq] with n hn
    unfold Λ
    rw [hn]
  have hΛBound : ∀ᶠ n in atTop,‖(Λ n:ℂ)‖≤u+1 := by
    simpa only [Complex.norm_real,Real.norm_of_nonneg hu.le,Function.comp_def] using
      (continuous_norm.continuousAt.tendsto.comp hΛ).eventually_le_const (show ‖u‖<u+1 from by
        rw [Real.norm_of_nonneg hu.le]
        linarith)
  have hScale₀ := (Complex.continuous_ofReal.continuousAt.tendsto.comp (hΛ.mul hθ)).mul_const (c:ℂ)
  have hScale := hScale₀.mul_const (w:ℂ)
  have hScaleFormula : Tendsto (fun n ↦ ((Λ n*θ n:ℝ):ℂ)*(c:ℂ)*(w:ℂ)) atTop (𝓝 Ξ) := by
    simpa only [Λ,θ,p,c,w,Ξ,Nat.cast_add,Nat.cast_one] using
      tendsto_crossoverSpatialCenteredDividedPrefactor_mul_retainedCoefficient k l W hl hW hWidth hτ hRatio'
  have hScaleEq : ((u*a:ℝ):ℂ)*(c:ℂ)*(w:ℂ)=Ξ := tendsto_nhds_unique hScale hScaleFormula
  let I (j : ℕ) := ∫ z in (fun z : Ω[k] ↦ z.1.2) ⁻¹' Metric.closedBall 0 (R j),
    crossoverCenterContinuumWindingSource d z*crossoverComplexClip (R j) (hR j)
      (crossoverCenterContinuumBorderAt τ d z) ∂μ
  let IFull := ∫ z,crossoverCenterContinuumWindingSource d z*crossoverCenterContinuumBorderAt τ d z ∂μ
  have hI : Tendsto I atTop (𝓝 IFull) :=
    tendsto_integral_crossoverCenterContinuumPin_clip_exhaustion τ d μ R hR hRinf (hAbs d)
  have hIΞ : Tendsto (fun j ↦ Ξ*I j) atTop (𝓝 (Ξ*IFull)) := hI.const_mul Ξ
  change Tendsto _ atTop (𝓝 (Ξ*IFull))
  rw [Metric.tendsto_nhds]
  intro ε hε
  let e := ε/(3*(u+1))
  have he : 0<e := by unfold e; positivity
  have hε₃ : 0<ε/3 := by positivity
  obtain ⟨J₀,hJ₀,hApprox'⟩ := hApprox e he
  obtain ⟨j,hJ,hClose⟩ := ((hRinf.eventually_ge_atTop J₀).and
    (Metric.tendsto_nhds.mp hIΞ (ε/3) hε₃)).exists
  obtain ⟨b,hb,hbδ,hFinite⟩ := hApprox' (R j) hJ (hR j)
  let ηⱼ := η.restrict (Metric.closedBall (0:I[k]) (R j))
  let α := A.prod ηⱼ
  let m := (fun z : Ω[k] ↦ z.1.2) ⁻¹' Metric.closedBall 0 (R j)
  let : IsFiniteMeasure ηⱼ := by
    unfold ηⱼ η
    rw [Measure.restrict_smul]
    constructor
    rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ]
    have hs : IsCompact (Metric.closedBall (0:I[k]) (R j)) := isCompact_closedBall _ _
    exact ENNReal.mul_lt_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top).lt_top hs.measure_lt_top
  let : IsFiniteMeasure α := by unfold α; infer_instance
  have hμ : μ.restrict m=α.prod ((B:Measure P[k]).prod (F:Measure X[k])) := by
    unfold μ
    rw [show m=((univ : Set G[k])×ˢMetric.closedBall (0:I[k]) (R j)) ×ˢ
      (univ : Set (P[k]×X[k])) by ext z; simp [m]]
    rw [← Measure.restrict_prod_eq_prod_univ]
    unfold α ηⱼ
    rw [← Measure.prod_restrict (μ:=A) (ν:=η),Measure.restrict_univ]
  let g := fun _ : G[k] ↦ (1:P[k]→ᵇℂ)
  have hg : Measurable (fun z : G[k]×P[k] ↦ g z.1 z.2) := measurable_const
  have hg₁ (a : G[k]) : ‖g a‖≤1 := (BoundedContinuousFunction.norm_le zero_le_one).mpr fun _ ↦ by simp [g]
  let f := crossoverComplexClip (R j) (hR j)
  have hfEdge : f (c:ℂ)=(c:ℂ) := crossoverComplexClip_eq_self_of_norm_le (hR j) (by
    rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_nonneg _)]
    apply (Real.exp_le_one_iff.mpr ?_).trans (hR₁ j)
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hτ.le) (by positivity)) (by norm_num))
  have hLim := hBounded b hb hbδ g hg hg₁ dN d hdN ηⱼ f f (uniformContinuous_crossoverComplexClip (hR j))
  let J₀ (a : G[k]×I[k]) (v : P[k]×X[k]) :=
    crossoverSourceCompactWindingSignTest (k+1) (k+1) v.1 *
      (crossoverCenterContinuumSourceAt d (a,v)*f (crossoverCenterContinuumBorderAt τ d (a,v)))
  have hEq : (∫ a,f (Complex.exp ((-τ*(k+1:ℝ)^3/2:ℝ):ℂ))*
      (∫ v,(w:ℂ)*J₀ a v ∂(B:Measure P[k]).prod (F:Measure X[k])) ∂α) =
      (c:ℂ)*(w:ℂ)*I j := by
    rw [← Complex.ofReal_exp,show Real.exp (-τ*(k+1:ℝ)^3/2)=c from rfl,hfEdge]
    simp_rw [integral_const_mul]
    rw [integral_prod_crossoverCenterContinuumSignedClip τ d α
      (B:Measure P[k]) (F:Measure X[k]) hLoop (hR j)]
    change (c:ℂ)*((w:ℂ)*_) = _
    unfold I
    change _=(c:ℂ)*(w:ℂ)*(∫ z in m,crossoverCenterContinuumWindingSource d z *
      f (crossoverCenterContinuumBorderAt τ d z) ∂μ)
    rw [hμ,mul_assoc]
  let νU n := (ginibreSpectralHeatBridge (k+1) (t n) (l n)).withDensity
    (fun u ↦ ENNReal.ofReal (crossoverCenterAngularCompactLikelihood b (t n) ζ (Z n) u))
  let ρ n := Measure.pi (fun _ : Fin (l n+1) ↦ ginibreScaledWishartLaw (W n:ℝ) (W n) (k+1))
  let Q n := ginibreFrameNormalizedTrueTangentMeasure k (l n) (W n) 0
  let fN n := crossoverCenterFiniteMarkedTest (W n) (dN n) (Z n) g
    (crossoverComplexClip (crossoverCenterSourceWeightRadius d) (crossoverCenterSourceWeightRadius_pos d)) f f
  let FN (n : ℕ) := ∫ z,(crossoverCenterWishartFieldDetPower (k+1) z.2.1.2).toReal • fN n z
    ∂α.prod (((νU n).prod (ρ n)).prod (Q n))
  have hFN : Tendsto FN atTop (𝓝 ((c:ℂ)*(w:ℂ)*I j)) := by
    rw [← hEq]
    simpa only [FN,fN,νU,ρ,Q,α,A,l,t,J₀,crossoverCenterFiniteMarkedTest,g,
      BoundedContinuousFunction.coe_one,Pi.one_apply,one_mul,crossoverCenterOrdinaryChartPhase,
      Function.comp_def,Function.comp_apply,crossoverCenterContinuumSourceAt,
      crossoverCenterContinuumBorderAt,w,mul_assoc] using hLim
  let AP n := ((Λ n*θ n:ℝ):ℂ)*FN n
  have hAP : Tendsto AP atTop (𝓝 (Ξ*I j)) := by
    rw [← hScaleEq]
    simpa only [AP,Function.comp_def,mul_assoc] using
      (Complex.continuous_ofReal.continuousAt.tendsto.comp (hΛ.mul hθ)).mul hFN
  filter_upwards [hFinite,hΛBound,Metric.tendsto_nhds.mp hAP (ε/3) hε₃] with n hn hΛn hn'
  have hDist : dist (crossoverCenterNormalizedPin k (l n) (W n) (dN n)) (AP n)≤ε/3 := by
    rw [dist_eq_norm]
    change ‖(Λ n:ℂ)*(∫ z,crossoverSpatialPinCoordinateWeight k (l n) (W n) (dN n) 0 z
      ∂crossoverSpatialPinProductMeasure k (l n) (W n)) - ((Λ n*θ n:ℝ):ℂ)*FN n‖≤ε/3
    rw [Complex.ofReal_mul,mul_assoc,← mul_sub,norm_mul]
    have hx : ‖(∫ z,crossoverSpatialPinCoordinateWeight k (l n) (W n) (dN n) 0 z
      ∂crossoverSpatialPinProductMeasure k (l n) (W n)) - (θ n:ℂ)*FN n‖≤e := by
      simpa only [Complex.real_smul,θ,FN,fN,α,A,ηⱼ,η,νU,ρ,Q,g,f,t,l] using hn
    refine (mul_le_mul hΛn hx (norm_nonneg _) (by positivity)).trans_eq ?_
    unfold e
    have hPos : (0:ℝ)<u+1 := by positivity
    field_simp [hPos.ne']
  exact ((dist_triangle _ (AP n) _).trans
    (add_le_add hDist (dist_triangle _ (Ξ*I j) _))).trans_lt (by linarith)

end NHBandPoisson
