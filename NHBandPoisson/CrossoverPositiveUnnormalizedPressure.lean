module

public import NHBandPoisson.CrossoverPositiveTruePathTests
public import NHBandPoisson.CrossoverQuadraticFrameAllRankLimit

/-! Keeping the quadratic reference mass gives the unnormalized true
positive pressure at every fixed rank and positive width ratio. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace NHBandPoisson

local notation "U[" k "," n "]" => GinibreHermitianComponent (k+1)→RingIncrements (n+1)
local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)

set_option maxHeartbeats 6200000 in
theorem exists_tendsto_crossoverPositiveUnnormalizedLikelihoodTests_with_reference
    (k : ℕ) (q : ℕ→ℝ) {q₀ δ τ : ℝ} (hq₀ : 0≤q₀) (hq₀' : q₀≤1-δ)
    (hδ : 0<δ) (hδ' : δ≤1) (hq : ∀ n,0≤q n) (hBulk : ∀ n,q n≤1-δ)
    (hQL : Tendsto q atTop (𝓝 q₀)) (l : ℕ→ℕ) (hL : Tendsto l atTop atTop)
    (W : ℕ→ℕ) (hW : ∀ n,0<W n) (hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    (hτ : 0<τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ)) :
    let P n := ginibreFrameQuadraticTangentMeasure k (l n) (q n) (W n)
    let L n (u : U[k,l n]) := Real.exp (-(W n:ℝ)*ginibreFrameExactClosedRemainder (q n) u)
    let Y n := crossoverClosedTangentStatePath (k+1) (l n)
    ∃ (A : FiniteMeasure X[k+1]) (σ : ℝ≥0),
      A≠0 ∧
      (∀ hFin : ∀ n, P n univ<⊤,
        Tendsto (fun n ↦ crossoverQuadraticFramePathMeasure k (l n) (q n) (W n) (hFin n)) atTop (𝓝 A)) ∧
      Tendsto (fun n ↦ ((P n).map (Y n)).real univ) atTop (𝓝 (A.mass:ℝ)) ∧
      ∀ f : BoundedContinuousFunction X[k+1] ℂ,
        Tendsto (fun n ↦ ∫ u,(L n u:ℂ)*f (Y n u) ∂P n) atTop
          (𝓝 ((Real.exp (τ*(-crossoverStationaryQuarticMean k q₀+(σ:ℝ)/2)):ℂ)*
            (∫ x,f x ∂(A:Measure X[k+1])))) := by
  intro P L Y
  let w n := (W n:ℝ)
  have hw (n : ℕ) : 0<w n := by
    change (0:ℝ)<(W n:ℝ)
    exact_mod_cast hW n
  have hq₁ : q₀<1 := by linarith only [hq₀',hδ]
  let hFin n := ginibreFrameQuadraticTangentMeasure_mass_lt_top k (l n) hδ hδ' (hq n) (hBulk n) (hw n)
  let M n := crossoverQuadraticFrameArrayMeasure k (l n) (q n) (w n) (hFin n)
  obtain ⟨A,hA,hPath⟩ := exists_limit_crossoverQuadraticFramePathMeasure q hq₀ hq₁ hδ hδ'
    hq hBulk hQL l hL w hw hτ hRatio k
  have hMass : Tendsto (fun n ↦ (M n).mass) atTop (𝓝 A.mass) := by
    simpa only [Function.comp_def,crossoverQuadraticFramePathMeasure_mass] using
      FiniteMeasure.continuous_mass.continuousAt.tendsto.comp (hPath hFin).1
  have hMassR : Tendsto (fun n ↦ ((M n).mass:ℝ)) atTop (𝓝 (A.mass:ℝ)) :=
    NNReal.continuous_coe.continuousAt.tendsto.comp hMass
  have hMassC : Tendsto (fun n ↦ (((M n).mass:ℝ):ℂ)) atTop (𝓝 ((A.mass:ℝ):ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hMassR
  obtain ⟨σ,Q,hReference,hTest⟩ := exists_tendsto_crossoverPositiveTrueLikelihoodTests_and_reference
    k q hq₀ hq₀' hδ hδ' hq hBulk hQL l hL W hW hWide hτ hRatio hFin
  let Aₙ n := crossoverQuadraticFramePathMeasure k (l n) (q n) (w n) (hFin n)
  have hNorm (n : ℕ) : (Aₙ n).normalize=(M n).normalize.map (Y n) := by
    have hY := measurable_crossoverClosedTangentStatePath (k+1) (l n)
    have hEq := crossoverQuadraticFramePathMeasure_mass k (l n) (q n) (w n) (hFin n)
    apply ProbabilityMeasure.toMeasure_injective
    change ((Aₙ n).normalize:Measure X[k+1])=Measure.map (Y n) ((M n).normalize:Measure U[k,l n])
    rw [(Aₙ n).toMeasure_normalize_eq_of_nonzero
      (crossoverQuadraticFramePathMeasure_ne_zero k (l n) (q n) (w n) (hFin n)),
      (M n).toMeasure_normalize_eq_of_nonzero
      (crossoverQuadraticFrameArrayMeasure_ne_zero k (l n) (q n) (w n) (hFin n)),
      Measure.map_smul (hf:=hY.aemeasurable)]
    change _=_
    rw [show (Aₙ n).mass=(M n).mass from hEq]
    rfl
  have hQ : Q=A.normalize :=
    tendsto_nhds_unique hReference ((hPath hFin).2.congr hNorm)
  refine ⟨A,σ,hA,(fun hFin ↦ (hPath hFin).1),?_,fun f ↦ ?_⟩
  · refine hMassR.congr fun n ↦ ?_
    rw [measureReal_def,Measure.map_apply (measurable_crossoverClosedTangentStatePath _ _)
      MeasurableSet.univ,Set.preimage_univ]
    rfl
  · have h := hMassC.mul (hTest f)
    let c := Real.exp (τ*(-crossoverStationaryQuarticMean k q₀+(σ:ℝ)/2))
    have hI : ((A.mass:ℝ):ℂ)*(∫ x,f x ∂(A.normalize:Measure X[k+1]))=
        (∫ x,f x ∂(A:Measure X[k+1])) := by
      conv_rhs =>
        rw [congrArg (fun D : FiniteMeasure X[k+1] ↦ (D:Measure X[k+1])) A.self_eq_mass_smul_normalize]
      change _=∫ x,f x ∂((A.mass:ℝ≥0∞) • (A.normalize:Measure X[k+1]))
      rw [integral_smul_measure,ENNReal.coe_toReal,Complex.real_smul]
    rw [hQ] at h
    change Tendsto _ atTop (𝓝 (((A.mass:ℝ):ℂ)*((c:ℂ)*(∫ x,f x ∂(A.normalize:Measure X[k+1]))))) at h
    rw [mul_left_comm ((A.mass:ℝ):ℂ) (c:ℂ),hI] at h
    refine h.congr fun n ↦ ?_
    have hN : (P n:Measure U[k,l n])=((M n).mass:ℝ≥0∞) • ((M n).normalize:Measure U[k,l n]) :=
      congrArg (fun B : FiniteMeasure U[k,l n] ↦ (B:Measure U[k,l n])) (M n).self_eq_mass_smul_normalize
    rw [hN,integral_smul_measure,ENNReal.coe_toReal,Complex.real_smul]

theorem exists_tendsto_crossoverPositiveUnnormalizedLikelihoodTests
    (k : ℕ) (q : ℕ→ℝ) {q₀ δ τ : ℝ} (hq₀ : 0≤q₀) (hq₀' : q₀≤1-δ)
    (hδ : 0<δ) (hδ' : δ≤1) (hq : ∀ n,0≤q n) (hBulk : ∀ n,q n≤1-δ)
    (hQL : Tendsto q atTop (𝓝 q₀)) (l : ℕ→ℕ) (hL : Tendsto l atTop atTop)
    (W : ℕ→ℕ) (hW : ∀ n,0<W n) (hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    (hτ : 0<τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ)) :
    let P n := ginibreFrameQuadraticTangentMeasure k (l n) (q n) (W n)
    let L n (u : U[k,l n]) := Real.exp (-(W n:ℝ)*ginibreFrameExactClosedRemainder (q n) u)
    let Y n := crossoverClosedTangentStatePath (k+1) (l n)
    ∃ (A : FiniteMeasure X[k+1]) (σ : ℝ≥0),
      A≠0 ∧
      Tendsto (fun n ↦ ((P n).map (Y n)).real univ) atTop (𝓝 (A.mass:ℝ)) ∧
      ∀ f : BoundedContinuousFunction X[k+1] ℂ,
        Tendsto (fun n ↦ ∫ u,(L n u:ℂ)*f (Y n u) ∂P n) atTop
          (𝓝 ((Real.exp (τ*(-crossoverStationaryQuarticMean k q₀+(σ:ℝ)/2)):ℂ)*
            (∫ x,f x ∂(A:Measure X[k+1])))) := by
  intro P L Y
  obtain ⟨A,σ,hA,_,hMass,hTests⟩ :=
    exists_tendsto_crossoverPositiveUnnormalizedLikelihoodTests_with_reference
      k q hq₀ hq₀' hδ hδ' hq hBulk hQL l hL W hW hWide hτ hRatio
  exact ⟨A,σ,hA,hMass,hTests⟩

end NHBandPoisson
