module

public import NHBandPoisson.CrossoverCenterAngularIntegral
public import NHBandPoisson.CrossoverCenterDeterminantWindingPressure
public import NHBandPoisson.CrossoverPositiveFramePathLaw
public import NHBandPoisson.CrossoverConeShiftedPositiveBridgeLimit
public import NHBandPoisson.CrossoverSourceJointMovingTests
public import Mathlib.MeasureTheory.Integral.Prod

/-! Products of positive path tests and compact winding-weighted
path tests, and arbitrary bounded continuous joint tests, converge on the same critical chart. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal NNReal BoundedContinuousFunction Matrix.Norms.Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "G[" k "]" => ComplexUnitary (Fin (k+1))
local notation "M[" k "]" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ
local notation "U[" k "," l "]" => GinibreHermitianComponent (k+1)→RingIncrements (l+1)
local notation "V[" k "," l "]" => (J[l]×(Fin (k+1)×Fin (k+1))→ℝ)
local notation "Path[" k "]" => C(unitInterval,EuclideanSpace ℂ (Fin (k+1)×Fin (k+1)))
local notation "FramePath[" k "]" => (C(unitInterval,Fin (k+1)→ℝ)×C(unitInterval,Fin (k+1)→Fin (k+1)→ℂ))

set_option maxHeartbeats 9500000 in
theorem exists_crossoverCenterJoint_winding_and_positivePathTests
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
    ∃ (δ : ℝ) (ζ : G[k]→M[k]) (Z : ∀ n,Ω n→V[k,l n])
      (B : ProbabilityMeasure Path[k]) (F : ProbabilityMeasure FramePath[k]),
      0<δ ∧ Measurable ζ ∧ (∀ n,Measurable (Z n)) ∧
      CrossoverCenterAngularChart (k+1) l δ ζ Z ∧
      crossoverCompactBridgeHasSchedules (k+1) hT B ∧
      (∀ᵐ p ∂(B:Measure Path[k]),p∈crossoverSourceCompactBasedLoopSet (k+1)) ∧
      F=crossoverCholeskyEndpointBridge hT (fun _ ↦ 0) k (crossoverCholeskyEndpointZero k) ∧
      ∀ b,0<b → b≤δ →
      let νU n := (ν n).withDensity (fun ω ↦ ENNReal.ofReal (crossoverCenterAngularCompactLikelihood b (t n) ζ (Z n) ω))
      let μ n := (νU n).prod (Q n)
      let Y n (ω : Ω n) := ginibreCyclicCoordinateMatrix (Z n ω)
      let X n (u : U[k,l n]) := ginibreFrameCloseCoordinates (ginibreFrameQuadraticReadout u)
      let A n : Set (Ω n) := {u | ∀ i,ginibreAngularStepEnergy (u i)<b}
      let H n (u : Ω n) := crossoverCompactChartLogAmplitude (t n) (W n) 0 (Z n u) (ζ ∘ u) u
      let φ n (u : Ω n) := (ginibreCyclicOrdinaryAngularAction (finRotate (l n+1)).symm (W n) 0 (Y n u)).im
      let P n (u : Ω n) := crossoverCompactBridgeInterpolatedPath (l n) (crossoverCompactDecodedChartIncrements (Z n u))
      let R n := crossoverClosedTangentStatePath (k+1) (l n)
      (∀ e>0, Tendsto (fun n ↦ μ n {z | e<‖crossoverCenterPhysicalEdgeRatioPhaseRemoved
        (X n z.2) (Y n z.1)-c‖}) atTop (𝓝 0)) ∧
      (∃ B₀ : ℝ≥0∞,B₀≠⊤ ∧ ∀ᶠ n in atTop,μ n univ≤B₀) ∧
      (∃ S : ℕ→ℝ, (∀ n,0≤S n) ∧ Tendsto S atTop (𝓝 0) ∧
        Tendsto (fun n ↦ μ n (crossoverCenterPhysicalChartComplement
          (fun z : Ω n×U[k,l n] ↦ Z n z.1) (fun z ↦ ginibreFrameQuadraticReadout z.2) (S n))) atTop (𝓝 0)) ∧
      (∀ a : ∀ n,Ω n→G[k],(∀ n,Measurable (a n)) →
        ∀ e>0,Tendsto (fun n ↦ μ n {z | e<‖crossoverCenterPhysicalEdgeRatioPhaseRemoved
          (X n z.2) (crossoverCenterPhysicalAngularLog (a n z.1) (Z n z.1))-c‖}) atTop (𝓝 0)) ∧
      (∀ e > (0:ℝ≥0∞), ∃ K : Set Path[k], IsCompact K ∧
        ∀ᶠ n in atTop, νU n {ω | P n ω ∉ K} ≤ e) ∧
      (∀ (a : ℕ→ℂ), (∀ᶠ n in atTop,‖a n‖<1) →
        ∀ (f : BoundedContinuousFunction Path[k] ℂ) (g : BoundedContinuousFunction FramePath[k] ℂ),
        Tendsto (fun n ↦ ∫ z,
          ((A n).indicator (fun u ↦ (Real.exp (H n u):ℂ)*compactPhaseCharacter 1 (φ n u)*
            f (P n u)*crossoverSourceCompactFlatPhase (a n) (Z n u)) z.1)*
          g (R n z.2) ∂(ν n).prod (Q n))
          atTop (𝓝 (((cU:ℂ)*(∫ p,f p*crossoverSourceCompactWindingSignTest (k+1) (k+1) p ∂(B:Measure Path[k])))*
            (∫ v,g v ∂(F:Measure FramePath[k]))))) ∧
      (∀ (a : ℕ→ℂ), (∀ᶠ n in atTop,‖a n‖<1) →
        ∀ (f : BoundedContinuousFunction (FramePath[k]×Path[k]) ℂ)
          (Fₙ : ℕ→FramePath[k]×Path[k]→ℂ), (∀ n,Measurable (Fₙ n)) →
        ∀ J≥(0:ℝ), (∀ n x,‖Fₙ n x‖≤J) →
        (∀ K : Set (FramePath[k]×Path[k]),IsCompact K → ∀ ε>0,
          ∀ᶠ n in atTop,∀ z∈K,‖Fₙ n z-f z‖≤ε) →
        Tendsto (fun n ↦ ∫ z,compactPhaseCharacter 1 (φ n z.1)*
          crossoverSourceCompactFlatPhase (a n) (Z n z.1)*Fₙ n (R n z.2,P n z.1) ∂μ n) atTop
          (𝓝 (∫ z,(cU:ℂ)*crossoverSourceCompactWindingSignTest (k+1) (k+1) z.1*f (z.2,z.1)
            ∂(B:Measure Path[k]).prod (F:Measure FramePath[k])))) := by
  intro l t Ω ν Q T hT c cU
  have hl : Tendsto l atTop atTop := tendsto_atTop_mono (fun n ↦ Nat.le_add_left _ _) hL
  have hRat : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ) := by
    simpa only [l,Nat.cast_add,Nat.cast_one] using hRatio
  obtain ⟨δ,ζ,Z,B,hδ,hζ,hZ,hChartData,hB,hLoop,hWinding⟩ :=
    exists_crossoverCenterDeterminant_and_WindingPressure k L W hL hW hWidth hτ hRatio
  obtain ⟨F,hF,hTest⟩ := exists_tendsto_integral_ginibreFrameNormalizedTruePath k (fun _ ↦ 0)
    (q₀:=0) (δ:=1) le_rfl zero_lt_one le_rfl (fun _ ↦ le_rfl) (fun _ ↦ by norm_num)
    tendsto_const_nhds l W hl hW hWidth hτ hRat
  have hFin (n : ℕ) : ginibreFrameQuadraticTangentMeasure k (l n) 0 (W n) univ<⊤ :=
    ginibreFrameQuadraticTangentMeasure_mass_lt_top k (l n) zero_lt_one le_rfl le_rfl
      (by norm_num) (by exact_mod_cast hW n)
  have hTime : 3*τ/(2*(1-(0:ℝ)))=T := by unfold T; ring
  have hLaw := tendsto_crossoverQuadraticFramePathMeasure_normalize_endpointBridge_zero
    (fun _ ↦ 0) (q₀:=0) (δ:=1) zero_lt_one (fun _ ↦ le_rfl) (fun _ ↦ by norm_num)
    tendsto_const_nhds l hl (fun n ↦ (W n:ℝ)) (fun n ↦ by exact_mod_cast hW n) hτ hRat
    hT hTime (fun _ ↦ 0) k hFin
  have hFrame : F=crossoverCholeskyEndpointBridge hT (fun _ ↦ 0) k (crossoverCholeskyEndpointZero k) :=
    tendsto_nhds_unique hF (hLaw.congr fun n ↦
      (crossoverQuadraticFrameArray_normalize_map_eq_path_normalize k (l n) 0 (W n) (hFin n)).symm)
  refine ⟨δ,ζ,Z,B,F,hδ,hζ,hZ,hChartData,hB,hLoop,hFrame,?_⟩
  intro b hb hbδ νU μ Y X A H φ P R
  obtain ⟨hDet,_,hC,hMass,hw,hTight,hChart,hLeft⟩ := hWinding b hb hbδ
  let : ∀ n,SFinite (Q n) := fun n ↦ by
    let T₀ := ginibreFrameTrueTangentMeasure k (l n) (W n) 0
    have hFin : ginibreFrameQuadraticTangentMeasure k (l n) 0 (W n) univ<⊤ :=
      ginibreFrameQuadraticTangentMeasure_univ_lt_top_of_bulk k (l n) le_rfl zero_lt_one (by exact_mod_cast hW n)
    let : IsFiniteMeasure (ginibreFrameQuadraticTangentMeasure k (l n) 0 (W n)) := ⟨hFin⟩
    let : SFinite T₀ := by
      rw [show T₀=_ from ginibreFrameTrueTangentMeasure_eq_quadratic_withDensity _ _ _ _]
      infer_instance
    exact inferInstanceAs (SFinite ((T₀ univ)⁻¹ • T₀))
  let : ∀ n,SFinite (ν n) := fun n ↦ by
    have h : IsProbabilityMeasure (ν n) := isProbabilityMeasure_ginibreSpectralHeatBridge (k+1)
      (show 0<t n from div_pos (by norm_num) (mul_pos (by norm_num) (by exact_mod_cast hW n))) (l n)
    infer_instance
  have hSet (n : ℕ) : MeasurableSet (A n) := by
    rw [show A n=⋂ i : J[l n],{ω : Ω n | ginibreAngularStepEnergy (ω i)<b} by ext ω; simp [A]]
    exact MeasurableSet.iInter fun i ↦ measurableSet_lt
      (measurable_ginibreAngularStepEnergy.comp (measurable_pi_apply i)) measurable_const
  refine ⟨hDet,hMass,hChart,hLeft,?_,?_,?_⟩
  · intro e he
    obtain ⟨η,_,hη,hηe⟩ := ENNReal.lt_iff_exists_real_btwn.mp he
    let w n := (A n).indicator (Real.exp ∘ H n)
    have hη₀ : 0 < η := ENNReal.ofReal_pos.mp hη
    obtain ⟨C,_,hIw,hTail⟩ := hTight
    obtain ⟨K,hK,hOut⟩ := hTail η hη₀
    refine ⟨K,hK,?_⟩
    filter_upwards [hIw,hOut] with n hn hKn
    have hP : Measurable (P n) := (measurable_crossoverCompactBridgeInterpolatedPath _).comp
      (measurable_crossoverCompactDecodedChartIncrements.comp (hZ n))
    have hE : MeasurableSet ((P n) ⁻¹' Kᶜ) := hP hK.isClosed.measurableSet.compl
    have hEq : crossoverCenterAngularCompactLikelihood b (t n) ζ (Z n) = w n := by
      have hW' : 3/(2*t n) = W n := by
        change (3:ℝ)/(2*(3/(2*(W n:ℝ))))=W n
        field_simp [show (W n:ℝ) ≠ 0 by exact_mod_cast (hW n).ne']
      unfold crossoverCenterAngularCompactLikelihood
      rw [hW']
      rfl
    have hw₀ : ∀ x, 0 ≤ w n x := by
      intro x
      by_cases hx : x∈A n <;> simp [w,hx,Real.exp_nonneg]
    change νU n ((P n) ⁻¹' Kᶜ) ≤ e
    change ((ν n).withDensity _ ) ((P n) ⁻¹' Kᶜ) ≤ e
    rw [hEq,withDensity_apply _ hE,← ofReal_integral_eq_lintegral_ofReal hn.1.integrableOn
      (ae_of_all _ hw₀)]
    exact (ENNReal.ofReal_le_ofReal hKn).trans hηe.le
  · intro a ha f g
    let u n (ω : Ω n) := (Real.exp (H n ω):ℂ)*compactPhaseCharacter 1 (φ n ω)*
      f (P n ω)*crossoverSourceCompactFlatPhase (a n) (Z n ω)
    refine ((hC a ha f).mul (hTest g)).congr fun n ↦ ?_
    change (∫ ω in A n,u n ω ∂ν n)*(∫ v,g (R n v) ∂Q n)=
      (∫ z,(A n).indicator (u n) z.1*g (R n z.2) ∂(ν n).prod (Q n))
    have hp := integral_prod_mul (μ:=ν n) (ν:=Q n) ((A n).indicator (u n))
      (fun v : U[k,l n] ↦ g (R n v))
    rw [integral_indicator (hSet n)] at hp
    exact hp.symm
  · intro a ha f Fₙ hF J hJ hJbound hOn
    classical
    let w n := (A n).indicator (Real.exp ∘ H n)
    let u n (x : Ω n) := (w n x:ℂ)*compactPhaseCharacter 1 (φ n x)*
      crossoverSourceCompactFlatPhase (a n) (Z n x)
    let u₀ (x : Path[k]) : ℂ := (cU:ℂ)*crossoverSourceCompactWindingSignTest (k+1) (k+1) x
    have hP (n : ℕ) : Measurable (P n) :=
      (measurable_crossoverCompactBridgeInterpolatedPath _).comp
        (measurable_crossoverCompactDecodedChartIncrements.comp (hZ n))
    have hR (n : ℕ) : Measurable (R n) := measurable_crossoverClosedTangentStatePath (k+1) (l n)
    have hu (n : ℕ) : Measurable (u n) := by
      have hφ : Measurable (φ n) := Complex.continuous_im.measurable.comp
        (measurable_crossoverCompactChartAction_comp (W n) 0 (Z n) (hZ n))
      exact ((Complex.continuous_ofReal.measurable.comp (hw n)).mul
        ((measurable_compactPhaseCharacter 1).comp hφ)).mul
        ((measurable_crossoverSourceCompactFlatPhase _).comp (hZ n))
    have hu₀ : Measurable u₀ := measurable_const.mul
      (crossoverSourceCompactWindingSignTest (k+1) (k+1)).continuous.measurable
    have hI₀ : Integrable u₀ (B:Measure Path[k]) :=
      ((crossoverSourceCompactWindingSignTest (k+1) (k+1)).integrable _).const_mul _
    have hNorm : ∀ᶠ n in atTop,∀ x,‖u n x‖=w n x := by
      filter_upwards [ha] with n hn x
      have hGap : 0<1-‖a n‖^2 := by
        nlinarith only [mul_pos (sub_pos.mpr hn) (show 0<1+‖a n‖ by positivity)]
      have hUnit := (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le
        (l n) (a n) hGap le_rfl).1
      have hw₀ : 0≤w n x := by
        by_cases hx : x∈A n <;> simp [w,hx,Real.exp_nonneg]
      simp only [u,norm_mul,norm_compactPhaseCharacter,
        norm_crossoverSourceCompactFlatPhase _ _ hUnit,mul_one,Complex.norm_real,
        Real.norm_of_nonneg hw₀]
    obtain ⟨C,hC₀,hIW,hTail⟩ := hTight
    have hI : ∀ᶠ n in atTop,Integrable (u n) (ν n) ∧ (∫ x,‖u n x‖ ∂ν n)≤C := by
      filter_upwards [hIW,hNorm] with n hn hNormn
      refine ⟨hn.1.mono' (hu n).aestronglyMeasurable (.of_forall fun x ↦ (hNormn x).le),?_⟩
      simpa only [hNormn] using hn.2
    have hT : ∀ ε>0,∃ K : Set Path[k],IsCompact K ∧
        ∀ᶠ n in atTop,(∫ x in (P n) ⁻¹' Kᶜ,‖u n x‖ ∂ν n)≤ε := by
      intro ε hε
      obtain ⟨K,hK,hTailK⟩ := hTail ε hε
      refine ⟨K,hK,?_⟩
      filter_upwards [hTailK,hNorm] with n hn hNormn
      simpa only [hNormn] using hn
    have hWang (g : Path[k]→ᵇℂ) : Tendsto (fun n ↦ ∫ x,u n x*g (P n x) ∂ν n) atTop
        (𝓝 (∫ p,u₀ p*g p ∂(B:Measure Path[k]))) := by
      have h := hC a ha g
      rw [← integral_const_mul] at h
      have hEq : (∫ p,(cU:ℂ)*(g p*crossoverSourceCompactWindingSignTest (k+1) (k+1) p)
        ∂(B:Measure Path[k]))=∫ p,u₀ p*g p ∂(B:Measure Path[k]) := by
        apply integral_congr_ae
        exact .of_forall fun p ↦ by simp only [u₀]; ring
      rw [hEq] at h
      refine h.congr fun n ↦ ?_
      rw [← integral_indicator (hSet n)]
      apply integral_congr_ae
      exact .of_forall fun x ↦ by
        by_cases hx : x∈A n
        · simp [u,w,hx]
          ring
        · simp [u,w,hx]
    obtain ⟨m,hm,hMassP⟩ := exists_tendsto_ginibreFrameTrueTangentMeasure_univ k (fun _ ↦ 0)
      (q₀:=0) (δ:=1) le_rfl zero_lt_one le_rfl (fun _ ↦ le_rfl) (fun _ ↦ by norm_num)
      tendsto_const_nhds l W hl hW hWidth hτ hRat
    have hProb : ∀ᶠ n in atTop,IsProbabilityMeasure (Q n) := by
      filter_upwards [hMassP.eventually_const_lt (ENNReal.ofReal_pos.mpr hm),
        hMassP.eventually_lt_const ENNReal.ofReal_lt_top] with n h₀ h₁
      exact isProbabilityMeasure_ginibreFrameNormalizedTrueTangentMeasure h₀.ne' h₁.ne
    let positiveLaw n : ProbabilityMeasure FramePath[k] :=
      if hn : IsProbabilityMeasure (Q n) then
        ProbabilityMeasure.map (⟨Q n,hn⟩ : ProbabilityMeasure (U[k,l n])) (R n) else F
    have hMap (g : FramePath[k]→ℂ) (hg : Measurable g) :
        ∀ᶠ n in atTop,(∫ x,g x ∂(positiveLaw n:Measure FramePath[k]))=∫ x,g (R n x) ∂Q n := by
      filter_upwards [hProb] with n hn
      simp only [positiveLaw,dite_eq_left hn]
      exact integral_map (hR n).aemeasurable hg.aestronglyMeasurable
    have hPositiveLaw : Tendsto positiveLaw atTop (𝓝 F) :=
      (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mpr fun g ↦
        (hTest g).congr' ((hMap g g.continuous.measurable).mono fun _ h ↦ h.symm)
    have h := tendsto_integral_crossoverSource_jointWeightedTests hPositiveLaw ν (B:Measure Path[k])
      P hP u hu u₀ hu₀ hI₀ hC₀ hI hT hWang f
    have hInt₀ : Integrable (fun z : Path[k]×FramePath[k] ↦ u₀ z.1*f (z.2,z.1))
        ((B:Measure Path[k]).prod (F:Measure FramePath[k])) := by
      refine ((hI₀.comp_fst (F:Measure FramePath[k])).norm.mul_const ‖f‖).mono'
        ((hu₀.comp measurable_fst).mul
          (f.continuous.measurable.comp measurable_swap)).aestronglyMeasurable ?_
      exact .of_forall fun z ↦
        (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (norm_nonneg _))
    rw [← integral_prod_symm _ hInt₀] at h
    let D (n : ℕ) (z : FramePath[k]×Path[k]) := Fₙ n z-f z
    have hD (n : ℕ) : Measurable (D n) := (hF n).sub f.continuous.measurable
    have hDb (n : ℕ) (z : FramePath[k]×Path[k]) : ‖D n z‖≤J+‖f‖ :=
      (norm_sub_le _ _).trans (add_le_add (hJbound _ _) (f.norm_coe_le_norm _))
    have hErr := tendsto_integral_crossoverSource_jointWeightedMovingError hPositiveLaw ν P hP u
      hC₀ hI hT D (add_nonneg hJ (norm_nonneg _)) hDb hOn
    have hSum := hErr.add h
    rw [zero_add] at hSum
    refine hSum.congr' ?_
    filter_upwards [hI,hProb] with n hn hp
    let J₁ (x : FramePath[k]) := ∫ y,u n y*D n (x,P n y) ∂ν n
    let J₂ (x : FramePath[k]) := ∫ y,u n y*f (x,P n y) ∂ν n
    have hJ₁ : Measurable J₁ := measurable_crossoverSource_movingSlice
      (ν n) (P n) (hP n) (u n) (hu n) (D n) (hD n)
    have hJ₂ : Measurable J₂ :=
      (continuous_crossoverSource_weightedSlice (ν n) (P n) (hP n) (u n) (hu n) hn.1 f).measurable
    have hMapn (g : FramePath[k]→ℂ) (hg : Measurable g) :
        (∫ x,g x ∂(positiveLaw n:Measure FramePath[k]))=∫ x,g (R n x) ∂Q n := by
      simp only [positiveLaw,dite_eq_left hp]
      exact integral_map (hR n).aemeasurable hg.aestronglyMeasurable
    change (∫ x,J₁ x ∂(positiveLaw n:Measure FramePath[k]))+
      (∫ x,J₂ x ∂(positiveLaw n:Measure FramePath[k]))=_
    rw [hMapn J₁ hJ₁,hMapn J₂ hJ₂]
    let : IsProbabilityMeasure (Q n) := hp
    let K := (ν n).prod (Q n)
    let lift (z : Ω n×U[k,l n]) := (R n z.2,P n z.1)
    have hLift : Measurable lift :=
      ((hR n).comp measurable_snd).prodMk ((hP n).comp measurable_fst)
    have hInt (g : FramePath[k]×Path[k]→ℂ) (hg : Measurable g)
        {b : ℝ} (hbg : ∀ x,‖g x‖≤b) : Integrable (fun z ↦ u n z.1*g (lift z)) K := by
      refine (((hn.1.comp_fst (Q n))).norm.mul_const b).mono'
        ((hu n |>.comp measurable_fst).mul (hg.comp hLift)).aestronglyMeasurable ?_
      exact .of_forall fun z ↦
        (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hbg _) (norm_nonneg _))
    have hInt₁ := hInt (D n) (hD n) (hDb n)
    have hInt₂ := hInt f f.continuous.measurable f.norm_coe_le_norm
    change (∫ x,∫ y,u n y*D n (R n x,P n y) ∂ν n ∂Q n)+
      (∫ x,∫ y,u n y*f (R n x,P n y) ∂ν n ∂Q n)=_
    rw [← integral_prod_symm _ hInt₁,← integral_prod_symm _ hInt₂,← integral_add hInt₁ hInt₂]
    calc
      _ = ∫ z,(A n).indicator (fun u ↦ (Real.exp (H n u):ℂ)*compactPhaseCharacter 1 (φ n u)*
            crossoverSourceCompactFlatPhase (a n) (Z n u)) z.1*Fₙ n (R n z.2,P n z.1)
          ∂(ν n).prod (Q n) := by
        apply integral_congr_ae
        exact .of_forall fun z ↦ by
          have hAdd : u n z.1*D n (lift z)+u n z.1*f (lift z)=u n z.1*Fₙ n (lift z) := by
            rw [← mul_add,sub_add_cancel]
          change u n z.1*D n (lift z)+u n z.1*f (lift z)=_
          rw [hAdd]
          by_cases hz : z.1∈A n <;> simp [u,w,hz,lift]
      _ = _ := by
        have hDensity := integral_crossoverCenterAngularCompactLikelihood_prod (ν n) (Q n)
          b (W n:ℝ) (by exact_mod_cast hW n) ζ (Z n)
          (fun u ↦ compactPhaseCharacter 1 (φ n u)*crossoverSourceCompactFlatPhase (a n) (Z n u))
          (fun z ↦ Fₙ n (R n z.2,P n z.1)) (hw n)
        simpa only [mul_assoc] using hDensity.symm

end NHBandPoisson
