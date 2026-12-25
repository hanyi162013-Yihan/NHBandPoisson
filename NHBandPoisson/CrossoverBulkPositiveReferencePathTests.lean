module

public import NHBandPoisson.CrossoverBulkPositiveClippedDensity

/-! On the closed hierarchical coordinates, the positive likelihood
has the same bounded path tests as the physical positive bridge. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal NNReal ComplexOrder

namespace NHBandPoisson

local notation "Path[" k "]" => (C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ))
local notation "U[" k "," l "]" => (GinibreHermitianComponent (k+1)→RingIncrements (l+1))
local notation "X[" k "," l "]" => (Fin l→HermitianMatrixCoordinates (k+1))

set_option maxHeartbeats 6200000 in
theorem exists_tendsto_crossoverBulkPositiveClippedReferencePathTests_with_reference
    (k : ℕ) (q : ℕ→ℝ) {δ τ q₀ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hτ : 0<τ)
    (hq₀ : 0≤q₀) (hq : ∀ n,0≤q n) (hBulk : ∀ n,q n≤1-δ)
    (hQ : Tendsto q atTop (𝓝 q₀)) (l W : ℕ→ℕ) (hl : Tendsto l atTop atTop)
    (hW : ∀ n,0<W n) (hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    (hK : ∀ n,(ginibreCyclicComplexRowCovariance (l n) (q n) (W n:ℝ)).PosDef) :
    let κ n := ginibreFrameHierarchicalLaw (l n) (q n) (W n) (hK n) (k+1)
    let Y (n : ℕ) (x : X[k,l n]) := crossoverClosedTangentStatePath (k+1) (l n)
      ((ginibreFrameQuadraticReadoutEquiv (k+1) (l n)).symm x)
    ∃ (A : FiniteMeasure Path[k+1]) (σ : ℝ≥0),A≠0 ∧
      (∀ hFin : ∀ n,ginibreFrameQuadraticTangentMeasure k (l n) (q n) (W n:ℝ) univ<⊤,
        Tendsto (fun n ↦ crossoverQuadraticFramePathMeasure k (l n) (q n) (W n:ℝ) (hFin n))
          atTop (𝓝 A)) ∧
      ∀ ε>0,∀ f : BoundedContinuousFunction Path[k+1] ℂ,
        Tendsto (fun n ↦ ∫ x,f (Y n x) ∂(κ n).withDensity
          (crossoverBulkPositiveClippedReferenceDensity ε (q n) (W n))) atTop
          (𝓝 ((Real.exp (τ*(-crossoverStationaryQuarticMean k q₀+(σ:ℝ)/2)):ℂ)*
            (∫ x,f x ∂(A:Measure Path[k+1])))) := by
  intro κ Y
  let T n := ginibreFrameTrueTangentMeasure k (l n) (W n) (q n)
  let P n := ginibreFrameQuadraticTangentMeasure k (l n) (q n) (W n)
  let R n (x : U[k,l n]) := Real.exp (-(W n:ℝ)*ginibreFrameExactClosedRemainder (q n) x)
  let X₀ n := crossoverClosedTangentStatePath (k+1) (l n)
  obtain ⟨A,σ,hA,hReference,_,hMain⟩ := exists_tendsto_crossoverPositiveUnnormalizedLikelihoodTests_with_reference k q
    hq₀ (le_of_tendsto hQ (.of_forall hBulk)) hδ hδ₁ hq hBulk hQ l hl W hW hWide hτ hRatio
  obtain ⟨m,_,hMass⟩ := exists_tendsto_ginibreFrameTrueTangentMeasure_univ k q hq₀ hδ hδ₁
    hq hBulk hQ l W hl hW hWide hτ hRatio
  have hFin : ∀ᶠ n in atTop,T n univ<⊤ := hMass.eventually_lt_const ENNReal.ofReal_lt_top
  have hR n : Measurable (R n) :=
    ((measurable_ginibreFrameExactClosedRemainder (q n)).const_mul (-(W n:ℝ))).exp
  have hX₀ n : Measurable (X₀ n) := measurable_crossoverClosedTangentStatePath _ _
  refine ⟨A,σ,hA,hReference,fun ε hε f ↦ ?_⟩
  let C (n : ℕ) : Set U[k,l n] := ginibreFrameClippingBox ε
  let ψ (n : ℕ) (x : U[k,l n]) := f (X₀ n x)
  have hψ n : Measurable (ψ n) := f.continuous.measurable.comp (hX₀ n)
  have hC n : MeasurableSet (C n) := measurableSet_ginibreFrameClippingBox ε
  have hArea : ∀ᶠ n in atTop,((l n+1:ℕ):ℝ)/(W n:ℝ)≤τ+1 := by
    simpa only [Nat.cast_add,Nat.cast_one] using hRatio.eventually_le_const (show τ<τ+1 by linarith)
  have hOff := tendsto_lintegral_crossoverPositiveExactLikelihood_offBox k q hδ hδ₁
    (H:=τ+1) (by positivity) hε hq hBulk l W hl hWide hArea
  have hTail : Tendsto (fun n ↦ T n (C n)ᶜ) atTop (𝓝 0) := hOff.congr fun n ↦ by
    change (∫⁻ x in (C n)ᶜ,ENNReal.ofReal (R n x) ∂P n)=T n (C n)ᶜ
    rw [show T n=(P n).withDensity (fun x ↦ ENNReal.ofReal (R n x)) from
      ginibreFrameTrueTangentMeasure_eq_quadratic_withDensity k (l n) (W n) (q n),
      withDensity_apply _ (hC n).compl]
  have hTailR : Tendsto (fun n ↦ (T n).real (C n)ᶜ) atTop (𝓝 0) :=
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hTail
  have hTailI : Tendsto (fun n ↦ ∫ x in (C n)ᶜ,ψ n x ∂T n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa only [mul_zero] using hTailR.const_mul ‖f‖)
    filter_upwards [hFin] with n hn
    let : IsFiniteMeasure (T n) := ⟨hn⟩
    exact norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) (fun _ _ ↦ f.norm_coe_le_norm _)
  have hFullEq (n : ℕ) : (∫ x,(R n x:ℂ)*ψ n x ∂P n)=(∫ x,ψ n x ∂T n) := by
    rw [show T n=(P n).withDensity (fun x ↦ ENNReal.ofReal (R n x)) from
      ginibreFrameTrueTangentMeasure_eq_quadratic_withDensity k (l n) (W n) (q n),
      integral_withDensity_eq_integral_toReal_smul (hR n).ennreal_ofReal
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (Real.exp_nonneg _),Complex.real_smul,R]
  have hTrue := (hMain f).congr hFullEq
  have hClipped := hTrue.sub hTailI
  simp only [sub_zero] at hClipped
  refine hClipped.congr' ?_
  filter_upwards [hFin] with n hn
  let : IsFiniteMeasure (T n) := ⟨hn⟩
  have hInt : Integrable (ψ n) (T n) :=
    (integrable_const ‖f‖).mono' (hψ n).aestronglyMeasurable (.of_forall fun _ ↦ f.norm_coe_le_norm _)
  have hDecomp := integral_add_compl (hC n) hInt
  have he : (∫ x,ψ n x ∂T n)-(∫ x in (C n)ᶜ,ψ n x ∂T n)=∫ x in C n,ψ n x ∂T n := by
    rw [← hDecomp,add_sub_cancel_right]
  rw [he]
  let e := ginibreFrameQuadraticReadoutEquiv (k+1) (l n)
  have hMap : ((T n).restrict (C n)).map e=
      (κ n).withDensity (crossoverBulkPositiveClippedReferenceDensity ε (q n) (W n)) :=
    map_crossoverBulkPositiveClippedReferenceDensity hδ hδ₁ (hq n) (hBulk n) (W n) (hW n) ε (hK n)
  have hFY : Measurable (fun x ↦ f (Y n x)) := (hψ n).comp e.symm.measurable
  rw [← hMap,integral_map e.measurable.aemeasurable hFY.aestronglyMeasurable]
  exact integral_congr_ae (.of_forall fun x ↦ by
    change ψ n x=ψ n (e.symm (e x))
    rw [e.symm_apply_apply])

theorem exists_tendsto_crossoverBulkPositiveClippedReferencePathTests
    (k : ℕ) (q : ℕ→ℝ) {δ τ q₀ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hτ : 0<τ)
    (hq₀ : 0≤q₀) (hq : ∀ n,0≤q n) (hBulk : ∀ n,q n≤1-δ)
    (hQ : Tendsto q atTop (𝓝 q₀)) (l W : ℕ→ℕ) (hl : Tendsto l atTop atTop)
    (hW : ∀ n,0<W n) (hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    (hK : ∀ n,(ginibreCyclicComplexRowCovariance (l n) (q n) (W n:ℝ)).PosDef) :
    let κ n := ginibreFrameHierarchicalLaw (l n) (q n) (W n) (hK n) (k+1)
    let Y (n : ℕ) (x : X[k,l n]) := crossoverClosedTangentStatePath (k+1) (l n)
      ((ginibreFrameQuadraticReadoutEquiv (k+1) (l n)).symm x)
    ∃ (A : FiniteMeasure Path[k+1]) (σ : ℝ≥0),A≠0 ∧
      ∀ ε>0,∀ f : BoundedContinuousFunction Path[k+1] ℂ,
        Tendsto (fun n ↦ ∫ x,f (Y n x) ∂(κ n).withDensity
          (crossoverBulkPositiveClippedReferenceDensity ε (q n) (W n))) atTop
          (𝓝 ((Real.exp (τ*(-crossoverStationaryQuarticMean k q₀+(σ:ℝ)/2)):ℂ)*
            (∫ x,f x ∂(A:Measure Path[k+1])))) := by
  intro κ Y
  obtain ⟨A,σ,hA,_,hTests⟩ :=
    exists_tendsto_crossoverBulkPositiveClippedReferencePathTests_with_reference k q
      hδ hδ₁ hτ hq₀ hq hBulk hQ l W hl hW hWide hRatio hK
  exact ⟨A,σ,hA,hTests⟩

end NHBandPoisson
