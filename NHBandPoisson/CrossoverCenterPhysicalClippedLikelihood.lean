module

public import NHBandPoisson.CrossoverCenterPhysicalQuadraticReference
public import NHBandPoisson.CrossoverCenterAngularCompactLikelihood
public import NHBandPoisson.CrossoverCriticalQuadraticCutoff
public import NHBandPoisson.CrossoverPositiveLikelihoodReadout

/-! The exact clipped positive and compact likelihoods preserve
the center determinant tail estimate on the physical chart. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal Matrix.Norms.Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "G[" k "]" => ComplexUnitary (Fin (k+1))
local notation "M[" k "]" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ
local notation "X[" k "," l "]" => Fin l→HermitianMatrixCoordinates (k+1)
local notation "U[" k "," l "]" => GinibreHermitianComponent (k+1)→RingIncrements (l+1)
local notation "V[" k "," l "]" => (J[l]×(Fin (k+1)×Fin (k+1))→ℝ)

theorem tendsto_prod_withDensity_apply_zero_of_sq
    {Ω Ω' : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)] [∀ n,MeasurableSpace (Ω' n)]
    (μ : ∀ n,Measure (Ω n)) (ν : ∀ n,Measure (Ω' n))
    [∀ n,SFinite (μ n)] [∀ n,SFinite (ν n)]
    (f : ∀ n,Ω n→ℝ≥0∞) (g : ∀ n,Ω' n→ℝ≥0∞)
    (hf : ∀ n,Measurable (f n)) (hg : ∀ n,Measurable (g n))
    {B C : ℝ≥0∞} (hB : B≠⊤) (hC : C≠⊤)
    (hF : ∀ᶠ n in atTop, (∫⁻ ω,(f n ω)^2 ∂μ n)≤B)
    (hG : ∀ᶠ n in atTop, (∫⁻ ω,(g n ω)^2 ∂ν n)≤C)
    (E : ∀ n,Set (Ω n×Ω' n)) (hE : ∀ n,MeasurableSet (E n))
    (hTail : Tendsto (fun n ↦ ((μ n).prod (ν n)) (E n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (((μ n).withDensity (f n)).prod ((ν n).withDensity (g n))) (E n)) atTop (𝓝 0) := by
  let d n (z : Ω n×Ω' n) := f n z.1*g n z.2
  have hd (n : ℕ) : Measurable (d n) := ((hf n).comp measurable_fst).mul ((hg n).comp measurable_snd)
  have hSq : ∀ᶠ n in atTop,(∫⁻ z,(d n z)^2 ∂(μ n).prod (ν n))≤B*C := by
    filter_upwards [hF,hG] with n hFn hGn
    rw [lintegral_prod _ ((hd n).pow_const (2:ℕ)).aemeasurable]
    simp only [d,mul_pow]
    simp_rw [lintegral_const_mul _ ((hg n).pow_const (2:ℕ))]
    rw [lintegral_mul_const _ ((hf n).pow_const (2:ℕ))]
    exact mul_le_mul' hFn hGn
  have h := tendsto_scaled_withDensity_apply_zero (fun n ↦ (μ n).prod (ν n))
    d hd E hE (fun _ ↦ 1) (ENNReal.mul_ne_top hB hC) ENNReal.one_ne_top hSq
      (.of_forall fun _ ↦ le_rfl) hTail
  refine h.congr fun n ↦ ?_
  rw [one_mul,prod_withDensity (hf n) (hg n)]

def crossoverCenterPositiveClippedLikelihood {k l : ℕ} (δ W : ℝ) (u : U[k,l]) : ℝ≥0∞ :=
  (ginibreFrameClippingBox δ).indicator
    (fun v ↦ ENNReal.ofReal (Real.exp (-W*ginibreFrameExactClosedRemainder 0 v))) u

theorem measurable_crossoverCenterPositiveClippedLikelihood (k l : ℕ) (δ W : ℝ) :
    Measurable (crossoverCenterPositiveClippedLikelihood (k:=k) (l:=l) δ W) :=
  (((measurable_ginibreFrameExactClosedRemainder _).const_mul _).exp.ennreal_ofReal).indicator
    (measurableSet_ginibreFrameClippingBox δ)

set_option maxHeartbeats 6200000 in
theorem exists_eventually_lintegral_sq_crossoverCenterPositiveClippedLikelihood_le
    (k : ℕ) (l : ℕ→ℕ) (hl : Tendsto l atTop atTop) (W : ℕ→ℝ) (hW : ∀ n,0<W n)
    {τ : ℝ} (hτ : 0<τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    (hFin : ∀ n,ginibreFrameQuadraticTangentMeasure k (l n) 0 (W n) univ<⊤) :
    ∃ δ₀ B : ℝ,0<δ₀ ∧ 0<B ∧ ∀ δ,0<δ → δ≤δ₀ →
      ∀ᶠ n in atTop, (∫⁻ u : U[k,l n],(crossoverCenterPositiveClippedLikelihood δ (W n) u)^2
        ∂((crossoverQuadraticFrameArrayMeasure k (l n) 0 (W n) (hFin n)).normalize : Measure U[k,l n]))
        ≤ENNReal.ofReal B := by
  obtain ⟨δ₀,B,hδ₀,hB,H⟩ := exists_lintegral_crossoverNormalizedQuadraticCutoffLikelihood_le
    (fun _ ↦ 0) (q₀:=0) (δ:=1) (τ:=τ) le_rfl zero_lt_one zero_lt_one le_rfl (fun _ ↦ le_rfl)
    (fun _ ↦ by norm_num) tendsto_const_nhds l hl W hW hτ hRatio k 2 hFin
  refine ⟨δ₀,B,hδ₀,hB,fun δ hδ hδ' ↦ ?_⟩
  filter_upwards [H hδ hδ'] with n hn
  let A : Set (U[k,l n]) := ginibreFrameClippingBox δ
  let w (u : U[k,l n]) := ENNReal.ofReal (Real.exp (-2*W n*ginibreFrameExactClosedRemainder 0 u))
  have hEq : (fun u : U[k,l n] ↦ (crossoverCenterPositiveClippedLikelihood δ (W n) u)^2)=A.indicator w := by
    funext u
    by_cases hu : u∈A
    · unfold crossoverCenterPositiveClippedLikelihood
      rw [indicator_of_mem hu,indicator_of_mem hu,← ENNReal.ofReal_pow (Real.exp_nonneg _),← Real.exp_nat_mul]
      congr 2
      push_cast
      ring
    · unfold crossoverCenterPositiveClippedLikelihood
      rw [indicator_of_notMem hu,indicator_of_notMem hu,zero_pow (by decide : (2:ℕ)≠0)]
  rw [hEq,lintegral_indicator (measurableSet_ginibreFrameClippingBox δ)]
  exact hn

set_option maxHeartbeats 12800000 in
theorem exists_tendsto_withDensity_crossoverCenterPhysicalClippedDeterminant_withMassBound
    (k : ℕ) (l : ℕ→ℕ) (hl : Tendsto l atTop atTop) (W : ℕ→ℝ)
    (hW : ∀ n,0<W n) (hWidth : Tendsto W atTop atTop)
    {τ : ℝ} (hτ : 0<τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    (hFin : ∀ n,ginibreFrameQuadraticTangentMeasure k (l n) 0 (W n) univ<⊤) :
    let Ω n := J[l n]→G[k]
    let t n := 3/(2*W n)
    let ν n := ginibreSpectralHeatBridge (k+1) (t n) (l n)
    let P n : Measure U[k,l n] := (crossoverQuadraticFrameArrayMeasure k (l n) 0 (W n) (hFin n)).normalize
    let c := Complex.exp ((-τ*(k+1:ℝ)^3/2:ℝ):ℂ)
    ∃ (δU δP : ℝ) (ζ : G[k]→M[k]) (Z : ∀ n,Ω n→V[k,l n]),
      0<δU ∧ 0<δP ∧ Measurable ζ ∧ (∀ n,Measurable (Z n)) ∧
      (∀ u, ginibreAngularStepEnergy u<δU → ζ u=ginibreHermitianLogNear u.val) ∧
      (∀ n (ω : Ω n), let p := (finRotate (l n+1)).symm
        let a := ginibreAngularIncrementWeight 0
        ginibreCyclicCoordinateTransfer p a (1-a) (Z n ω)=ginibreCyclicCoordinateEncode (ζ ∘ ω)) ∧
      (∃ m A : ℝ,0≤m ∧ m<1 ∧ 0<A ∧ ∀ n (ω : Ω n) i,
        ‖ginibreCyclicCoordinateMatrix (Z n ω) i‖≤
          A*ginibreGeometricMemory (finRotate (l n+1)).symm m (fun j ↦ ‖ζ (ω j)‖) i) ∧
      ∀ bU bP, 0<bU → bU≤δU → 0<bP → bP≤δP →
      let νU n := (ν n).withDensity (fun ω ↦ ENNReal.ofReal (crossoverCenterAngularCompactLikelihood bU (t n) ζ (Z n) ω))
      let νP n := (P n).withDensity (crossoverCenterPositiveClippedLikelihood bP (W n))
      let μ n := (νU n).prod (νP n)
      let Y n (ω : Ω n) := ginibreCyclicCoordinateMatrix (Z n ω)
      let X n (u : U[k,l n]) := ginibreFrameCloseCoordinates (ginibreFrameQuadraticReadout u)
      (∀ e>0, Tendsto (fun n ↦ μ n {z | e<‖crossoverCenterPhysicalEdgeRatioPhaseRemoved
        (X n z.2) (Y n z.1)-c‖}) atTop (𝓝 0)) ∧
      (∀ e>0, Tendsto (fun n ↦ μ n {z |
        ∃ hZ : ginibreOrderedFinProduct (crossoverCompactDecodedChartIncrements (Z n z.1))=1,
          e<‖crossoverCenterPhysicalEdgeRatio (X n z.2) (Y n z.1)-
            (-1:ℂ)^(((k+1:ℕ):ℤ)*crossoverSourceCircleLoopWinding
              (crossoverSourceCompactDecodedTraceLoop (Z n z.1) hZ))*c‖}) atTop (𝓝 0)) ∧
      (∃ B : ℝ≥0∞, B≠⊤ ∧ ∀ᶠ n in atTop,νU n univ≤B) ∧
      (∃ S : ℕ→ℝ, (∀ n,0≤S n) ∧ Tendsto S atTop (𝓝 0) ∧
        Tendsto (fun n ↦ μ n (crossoverCenterPhysicalChartComplement
          (fun z : Ω n×U[k,l n] ↦ Z n z.1) (fun z ↦ ginibreFrameQuadraticReadout z.2) (S n))) atTop (𝓝 0)) ∧
      (∀ a : ∀ n,Ω n→G[k], (∀ n,Measurable (a n)) →
        ∀ e>0,Tendsto (fun n ↦ μ n {z | e<‖crossoverCenterPhysicalEdgeRatioPhaseRemoved
          (X n z.2) (crossoverCenterPhysicalAngularLog (a n z.1) (Z n z.1))-c‖}) atTop (𝓝 0)) := by
  intro Ω t ν P c
  obtain ⟨δ,ζ,Z,hδ,hζ,hZ,hHerm,hLog,hTr,⟨m,A,hm₀,hm,hA,hMem⟩,hClosed,⟨S,hS₀,hS,hChart⟩,hSigned,hLeft⟩ :=
    exists_tendsto_measureReal_crossoverCenterPhysicalHeatFrameDeterminant_signed k l hl W hW hWidth hτ hRatio
  have ht (n : ℕ) : 0<t n := div_pos (by norm_num) (mul_pos (by norm_num) (hW n))
  have ht₀ : Tendsto t atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp hWidth).const_mul (3/2)
    simp only [Function.comp_apply,mul_zero] at h
    refine h.congr fun n ↦ ?_
    change 3/2*(W n)⁻¹=3/(2*W n)
    field_simp [(hW n).ne']
  let T := 3*τ/2
  have hT : 0<T := by unfold T; positivity
  have hTime : Tendsto (fun n ↦ (l n+1:ℝ)*t n) atTop (𝓝 T) := by
    have h := hRatio.const_mul (3/2)
    rw [show (3/2)*τ=T by unfold T; ring] at h
    refine h.congr fun n ↦ ?_
    change (3/2)*((l n+1:ℝ)/W n)=(l n+1:ℝ)*(3/(2*W n))
    field_simp [(hW n).ne']
  have hScale (n : ℕ) : W n*(1-(0:ℝ))/3=(2*t n)⁻¹ := by
    change W n*(1-(0:ℝ))/3=(2*(3/(2*W n)))⁻¹
    field_simp [(hW n).ne']
    ring
  have hScale' (n : ℕ) : 3/(2*t n)=W n := by
    change 3/(2*(3/(2*W n)))=W n
    field_simp [(hW n).ne']
  have hWidth' : Tendsto (fun n ↦ W n*t n) atTop (𝓝 (3/2)) := by
    apply tendsto_const_nhds.congr
    intro n
    change (3/2:ℝ)=W n*(3/(2*W n))
    field_simp [(hW n).ne']
  let : ∀ n,IsProbabilityMeasure (ν n) := fun n ↦ isProbabilityMeasure_ginibreSpectralHeatBridge (k+1) (ht n) (l n)
  let : ∀ n,IsProbabilityMeasure (P n) := fun n ↦ inferInstanceAs
    (IsProbabilityMeasure ((crossoverQuadraticFrameArrayMeasure k (l n) 0 (W n) (hFin n)).normalize : Measure U[k,l n]))
  let : ∀ n,SFinite (ν n) := fun n ↦ inferInstance
  let : ∀ n,SFinite (P n) := fun n ↦ inferInstance
  obtain ⟨δU,B,hδU,hδUδ,hB,hU⟩ := exists_eventually_integral_sq_crossoverCompactChartLikelihood_le
    (k+1) (by omega) hT (qMax:=0) le_rfl zero_lt_one hm₀ hm hA hδ
    l t W (fun _ ↦ 0) ht ht₀ hW hTime hl hWidth' hScale (fun _ ↦ ⟨le_rfl,le_rfl⟩)
    ζ hζ hHerm hLog Z hZ hTr hMem
  obtain ⟨δP,C,hδP,_,hP⟩ := exists_eventually_lintegral_sq_crossoverCenterPositiveClippedLikelihood_le
    k l hl W hW hτ hRatio hFin
  refine ⟨δU,δP,ζ,Z,hδU,hδP,hζ,hZ,(fun u hu ↦ (hLog u (hu.trans_le hδUδ)).1),
    hTr,⟨m,A,hm₀,hm,hA,hMem⟩,?_⟩
  intro bU bP hbU hδU' hbP hδP' νU νP μ Y X
  obtain ⟨hBox,hUSq⟩ := hU bU hbU hδU'
  let f n := crossoverCenterAngularCompactLikelihood bU (t n) ζ (Z n)
  let d n (ω : Ω n) := ENNReal.ofReal (f n ω)
  let g n := crossoverCenterPositiveClippedLikelihood (k:=k) (l:=l n) bP (W n)
  have hF (n : ℕ) : Measurable (f n) := by
    unfold f crossoverCenterAngularCompactLikelihood
    rw [hScale' n]
    refine Measurable.indicator (Measurable.exp ?_) (hBox n)
    exact measurable_crossoverCompactChartLogAmplitude_comp (t n) (W n) 0 (Z n) (fun x ↦ ζ ∘ x) id
      (hZ n) (measurable_pi_iff.mpr fun _ ↦ hζ.comp (measurable_pi_apply _)) measurable_id (hTr n)
  have hD (n : ℕ) : Measurable (d n) := (hF n).ennreal_ofReal
  have hG (n : ℕ) : Measurable (g n) := measurable_crossoverCenterPositiveClippedLikelihood k (l n) bP (W n)
  have hF₀ (n : ℕ) (ω : Ω n) : 0≤f n ω := by
    unfold f crossoverCenterAngularCompactLikelihood
    by_cases h : ω∈{u : Ω n | ∀ i,ginibreAngularStepEnergy (u i)<bU}
    · rw [indicator_of_mem h]
      exact Real.exp_nonneg _
    · rw [indicator_of_notMem h]
  have hD₂ : ∀ᶠ n in atTop,(∫⁻ ω,(d n ω)^2 ∂ν n)≤ENNReal.ofReal B := by
    filter_upwards [hUSq] with n hn
    have hI : Integrable (fun ω ↦ (f n ω)^2) (ν n) := by
      simpa only [f,ν,crossoverCenterAngularCompactLikelihood,hScale' n,Function.comp_def] using hn.1
    have hb : (∫ ω,(f n ω)^2 ∂ν n)≤B := by
      simpa only [f,ν,crossoverCenterAngularCompactLikelihood,hScale' n,Function.comp_def] using hn.2
    simp only [d,← ENNReal.ofReal_pow (hF₀ n _)]
    rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hb
  have hG₂ := hP bP hbP hδP'
  have hTail (e : ℝ) (he : 0<e) : Tendsto (fun n ↦ μ n
      {z | e<‖crossoverCenterPhysicalEdgeRatioPhaseRemoved (X n z.2) (Y n z.1)-c‖}) atTop (𝓝 0) := by
    let R n (z : Ω n×U[k,l n]) := (X n z.2,Y n z.1)
    let D n := (fun z ↦ crossoverCenterPhysicalEdgeRatioPhaseRemoved z.1 z.2) ∘ R n
    let E n : Set (Ω n×U[k,l n]) := {z | e<‖D n z-c‖}
    have hE (n : ℕ) : MeasurableSet (E n) := by
      have hX : Measurable (X n) := measurable_ginibreFrameCloseCoordinates.comp measurable_ginibreFrameQuadraticReadout
      have hY : Measurable (Y n) := measurable_crossoverCenterAngularChartMatrix (hZ n)
      have hR : Measurable (R n) := (hX.comp measurable_snd).prodMk (hY.comp measurable_fst)
      have hMeas : Measurable (D n) := (measurable_crossoverCenterPhysicalEdgeRatioPhaseRemoved k (l n)).comp hR
      exact measurableSet_lt measurable_const (hMeas.sub_const c).norm
    have hProb : Tendsto (fun n ↦ ((ν n).prod (P n)) (E n)) atTop (𝓝 0) :=
      tendsto_crossoverCenterPhysicalEdgeRatioPhaseRemoved_quadratic ν k l hl W hW hτ hRatio hFin
        Z hZ hClosed c e (hSigned e he)
    exact tendsto_prod_withDensity_apply_zero_of_sq ν P d g hD hG
      ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top hD₂ hG₂ E hE hProb
  refine ⟨hTail,?_,?_,⟨S,hS₀,hS,?_⟩,?_⟩
  · intro e he
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hTail e he)
      (.of_forall fun _ ↦ zero_le) (.of_forall fun n ↦ measure_mono ?_)
    rintro z ⟨hClosedZ,hBad⟩
    change e<‖crossoverCenterPhysicalEdgeRatioPhaseRemoved (X n z.2) (Y n z.1)-c‖
    rw [norm_crossoverCenterPhysicalEdgeRatioPhaseRemoved_sub_on_closed _ _ hClosedZ c]
    exact hBad
  · let C₀ := (ENNReal.ofReal B)^(1/2:ℝ)
    refine ⟨C₀,ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top,?_⟩
    filter_upwards [hD₂] with n hn
    change (ν n).withDensity (d n) univ≤C₀
    refine (withDensity_apply_le_lintegral_sq_mul_measure_sqrt (ν n) (hD n) MeasurableSet.univ).trans ?_
    rw [measure_univ,ENNReal.one_rpow,mul_one]
    exact ENNReal.rpow_le_rpow hn (by norm_num)

  · let A n : Set (Ω n×X[k,l n]) := crossoverCenterPhysicalChartComplement
      (fun z ↦ Z n z.1) Prod.snd (S n)
    have hA' (n : ℕ) : MeasurableSet (A n) :=
      measurableSet_crossoverCenterPhysicalChartComplement ((hZ n).comp measurable_fst) measurable_snd _
    let E n : Set (Ω n×U[k,l n]) := crossoverCenterPhysicalChartComplement
      (fun z ↦ Z n z.1) (fun z ↦ ginibreFrameQuadraticReadout z.2) (S n)
    have hE (n : ℕ) : MeasurableSet (E n) :=
      measurableSet_crossoverCenterPhysicalChartComplement ((hZ n).comp measurable_fst)
        (measurable_ginibreFrameQuadraticReadout.comp measurable_snd) _
    have hProb : Tendsto (fun n ↦ ((ν n).prod (P n)) (E n)) atTop (𝓝 0) := by
      exact tendsto_crossoverCenterQuadraticReference_readout_event_zero ν k l hl W hW hτ hRatio hFin A hA' hChart
    exact tendsto_prod_withDensity_apply_zero_of_sq ν P d g hD hG
      ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top hD₂ hG₂ E hE hProb

  · intro a ha e he
    let Y₁ n (ω : Ω n) := crossoverCenterPhysicalAngularLog (a n ω) (Z n ω)
    let E n : Set (Ω n×U[k,l n]) := {z |
      e<‖crossoverCenterPhysicalEdgeRatioPhaseRemoved (X n z.2) (Y₁ n z.1)-c‖}
    have hY₁ (n : ℕ) : Measurable (Y₁ n) := by
      let p (ω : Ω n) : G[k]×V[k,l n] := (a n ω,Z n ω)
      let F (z : G[k]×V[k,l n]) := @crossoverCenterPhysicalAngularLog k (l n) z.1 z.2
      have hp : Measurable p := (ha n).prodMk (hZ n)
      have hF : Measurable F := @measurable_crossoverCenterPhysicalAngularLog k (l n)
      have H : Measurable (F ∘ p) := hF.comp hp
      change Measurable (F ∘ p)
      exact H
    have hE (n : ℕ) : MeasurableSet (E n) := by
      have hX : Measurable (X n) := measurable_ginibreFrameCloseCoordinates.comp measurable_ginibreFrameQuadraticReadout
      have hM := (measurable_crossoverCenterPhysicalEdgeRatioPhaseRemoved k (l n)).comp
        ((hX.comp measurable_snd).prodMk ((hY₁ n).comp measurable_fst))
      exact measurableSet_lt measurable_const (hM.sub_const c).norm
    have hProb : Tendsto (fun n ↦ ((ν n).prod (P n)) (E n)) atTop (𝓝 0) :=
      tendsto_crossoverCenterPhysicalEdgeRatioPhaseRemoved_left_quadratic ν k l hl W hW hτ hRatio hFin
        Z hZ a ha c e (hLeft a e he)
    exact tendsto_prod_withDensity_apply_zero_of_sq ν P d g hD hG
      ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top hD₂ hG₂ E hE hProb

theorem exists_tendsto_withDensity_crossoverCenterPhysicalClippedDeterminant
    (k : ℕ) (l : ℕ→ℕ) (hl : Tendsto l atTop atTop) (W : ℕ→ℝ)
    (hW : ∀ n,0<W n) (hWidth : Tendsto W atTop atTop)
    {τ : ℝ} (hτ : 0<τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    (hFin : ∀ n,ginibreFrameQuadraticTangentMeasure k (l n) 0 (W n) univ<⊤) :
    let Ω n := J[l n]→G[k]
    let t n := 3/(2*W n)
    let ν n := ginibreSpectralHeatBridge (k+1) (t n) (l n)
    let P n : Measure U[k,l n] := (crossoverQuadraticFrameArrayMeasure k (l n) 0 (W n) (hFin n)).normalize
    let c := Complex.exp ((-τ*(k+1:ℝ)^3/2:ℝ):ℂ)
    ∃ (δU δP : ℝ) (ζ : G[k]→M[k]) (Z : ∀ n,Ω n→V[k,l n]),
      0<δU ∧ 0<δP ∧ Measurable ζ ∧ (∀ n,Measurable (Z n)) ∧
      ∀ bU bP, 0<bU → bU≤δU → 0<bP → bP≤δP →
      let νU n := (ν n).withDensity (fun ω ↦ ENNReal.ofReal (crossoverCenterAngularCompactLikelihood bU (t n) ζ (Z n) ω))
      let νP n := (P n).withDensity (crossoverCenterPositiveClippedLikelihood bP (W n))
      let μ n := (νU n).prod (νP n)
      let Y n (ω : Ω n) := ginibreCyclicCoordinateMatrix (Z n ω)
      let X n (u : U[k,l n]) := ginibreFrameCloseCoordinates (ginibreFrameQuadraticReadout u)
      (∀ e>0, Tendsto (fun n ↦ μ n {z | e<‖crossoverCenterPhysicalEdgeRatioPhaseRemoved
        (X n z.2) (Y n z.1)-c‖}) atTop (𝓝 0)) ∧
      (∀ e>0, Tendsto (fun n ↦ μ n {z |
        ∃ hZ : ginibreOrderedFinProduct (crossoverCompactDecodedChartIncrements (Z n z.1))=1,
          e<‖crossoverCenterPhysicalEdgeRatio (X n z.2) (Y n z.1)-
            (-1:ℂ)^(((k+1:ℕ):ℤ)*crossoverSourceCircleLoopWinding
              (crossoverSourceCompactDecodedTraceLoop (Z n z.1) hZ))*c‖}) atTop (𝓝 0)) := by
  intro Ω t ν P c
  obtain ⟨δU,δP,ζ,Z,hδU,hδP,hζ,hZ,_,_,_,H⟩ :=
    exists_tendsto_withDensity_crossoverCenterPhysicalClippedDeterminant_withMassBound k l hl W hW hWidth hτ hRatio hFin
  refine ⟨δU,δP,ζ,Z,hδU,hδP,hζ,hZ,?_⟩
  intro bU bP hbU hU hbP hP
  have h := H bU bP hbU hU hbP hP
  exact ⟨h.1,h.2.1⟩

end NHBandPoisson
