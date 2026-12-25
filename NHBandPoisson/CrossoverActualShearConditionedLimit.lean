module

public import NHBandPoisson.CrossoverContinuousShearConditionedLimit
public import NHBandPoisson.CrossoverPositiveShearPathWeight
public import NHBandPoisson.CrossoverShearReferenceCovariance

/-! The terminal conditioning limit applies to the actual frozen
triangular weights read from the preceding layers. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped Topology Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "I[" k "]" => Fin k×Fin 2
local notation "D[" k "," l "]" => EuclideanSpace ℝ (Fin (l+1)×I[k])
local notation "R[" k "]" => Matrix I[k] I[k] ℝ
local notation "S[" k "]" => C(unitInterval,R[k])
local notation "V[" k "]" => C(unitInterval,EuclideanSpace ℝ I[k])
local notation "H[" k "]" => (I[k]→C(unitInterval,ℝ))
local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)
local notation "F[" k "," l "]" => GinibreTangentFrozenComponent k→RingIncrements (l+1)

set_option maxHeartbeats 3600000 in
theorem crossoverPositiveShearFrozen_joint_eq {k l : ℕ}
    (μ : ProbabilityMeasure F[k,l]) (ν : ProbabilityMeasure D[k,l]) :
    let f := crossoverPositiveShearFrozenPaths k l
    let w := crossoverPositiveShearPathWeight k
    let T (p : X[k]×D[k,l]) := (p.1,crossoverGaussianBlockPrefixPath
      (fun i ↦ gaussianComplexMatrixRealification (w (p.1,crossoverGridEndpoint l i.castSucc))ᴴ) p.2)
    (((μ.map f).prod ν).map T)=
    (μ.prod ν).map (fun p ↦ (f p.1,crossoverGaussianBlockPrefixPath
      (fun i ↦ gaussianComplexMatrixRealification (ginibreTangentFrozenClosingWeight p.1 i)ᴴ) p.2)) := by
  intro f w T
  have hf : Measurable f := measurable_crossoverPositiveShearFrozenPaths k l
  have hT : Measurable T := by
    have hA : Continuous (fun p : X[k]×D[k,l] ↦
      ((fun i : Fin (l+1) ↦ gaussianComplexMatrixRealification (w (p.1,crossoverGridEndpoint l i.castSucc))ᴴ),p.2)) := by
      refine (continuous_pi fun i ↦ ?_).prodMk continuous_snd
      exact continuous_gaussianComplexMatrixRealification.comp (continuous_id.matrix_conjTranspose.comp
        ((continuous_crossoverPositiveShearPathWeight k).comp (continuous_fst.prodMk continuous_const)))
    exact (continuous_fst.prodMk (continuous_crossoverGaussianBlockPrefixPath_joint.comp hA)).measurable
  have hId : ν.map id=ν := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map,Measure.map_id]
  have h := ProbabilityMeasure.map_prod_map μ ν hf (measurable_id : Measurable (id:D[k,l]→D[k,l]))
  rw [hId] at h
  rw [h]
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
    Measure.map_map hT (hf.prodMap measurable_id)]
  congr 1
  funext p
  change T (f p.1,p.2)=_
  unfold T
  simp_rw [show ∀ i : Fin (l+1),w (f p.1,crossoverGridEndpoint l i.castSucc)=
    ginibreTangentFrozenClosingWeight p.1 i from crossoverPositiveShearFrozenPaths_at_grid p.1]

set_option maxHeartbeats 7400000 in
theorem exists_tendsto_crossoverActualFrozenShearConditionedLaw_with_covariance
    (k : ℕ) (hk : 0<k) (l : ℕ→ℕ) (hL : Tendsto l atTop atTop)
    (μ : (n : ℕ)→ProbabilityMeasure F[k,l n]) {μ₀ : ProbabilityMeasure X[k]}
    (hμ : Tendsto (fun n ↦ (μ n).map (crossoverPositiveShearFrozenPaths k (l n))) atTop (𝓝 μ₀))
    (q : ℕ→ℝ) {q₀ δ τ : ℝ} (hq₀ : 0≤q₀) (hq₀' : q₀<1) (hδ : 0<δ) (hδ' : δ≤1)
    (hq : ∀ n,0≤q n) (hBulk : ∀ n,q n≤1-δ) (hQL : Tendsto q atTop (𝓝 q₀))
    (W : ℕ→ℝ) (hW : ∀ n,0<W n)
    (hτ : 0<τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ)) :
    let t := 3*(τ/2)/(2*(1-q₀))
    let Q := ProbabilityMeasure.pi (fun _ : I[k] ↦ crossoverBrownianFreeDriverLaw t)
    let w := crossoverPositiveShearPathWeight k
    let ν (n : ℕ) : ProbabilityMeasure D[k,l n] :=
      ⟨multivariateGaussian 0 (crossoverCyclicProperComplexDriverCovariance k (l n) (q n) (W n)),inferInstance⟩
    let C (n : ℕ) (x : X[k]) := crossoverMatrixRowEndpointCrossMoment
      (crossoverCyclicComplexShearFiberLaw k (l n) (q n) (W n) (fun s ↦ w (x,s)))
    let A (n : ℕ) := crossoverCyclicShearReferenceCovariance k (l n) (q n) (W n)
    let R (A : R[k]) (C : S[k]) (f : V[k]) :=
      (crossoverMatrixTerminalRegressionPath (crossoverMatrixTerminalCoefficient C) f,
        crossoverGaussianReturnDensityRatio A (C 1))
    let T (n : ℕ) (p : F[k,l n]×D[k,l n]) :=
      (crossoverPositiveShearFrozenPaths k (l n) p.1,crossoverGaussianBlockPrefixPath
        (fun i ↦ gaussianComplexMatrixRealification (ginibreTangentFrozenClosingWeight p.1 i)ᴴ) p.2)
    ∃ (G : X[k]×H[k]→X[k]×V[k]) (P₀ : X[k]→ProbabilityMeasure V[k]),Measurable G ∧ Continuous P₀ ∧
      let C₀ (x : X[k]) := crossoverMatrixRowEndpointCrossMoment (P₀ x)
      (∀ n,Measurable (C n)) ∧ Continuous C₀ ∧
      (∀ x,((C₀ x) 1).PosDef) ∧
      Tendsto (fun n ↦ (((μ n).prod (ν n)).map (T n)).map (fun x ↦ (x.1,R (A n) (C n x.1) x.2))) atTop
        (𝓝 (((μ₀.prod Q).map G).map (fun x ↦ (x.1,R (t • 1) (C₀ x.1) x.2)))) := by
  intro t Q w ν C A R T
  have hA : Tendsto A atTop (𝓝 (t • (1:R[k]))) :=
    tendsto_crossoverCyclicShearReferenceCovariance k l q W hq₀' hQL hRatio
  let μ' (n : ℕ) := (μ n).map (crossoverPositiveShearFrozenPaths k (l n))
  have hTri (x : X[k]) (s : unitInterval) : (w (x,s)).IsLowerTriangular :=
    (crossoverPositiveShearPathWeight_lower_and_diag k (x,s)).1
  have hPos (x : X[k]) (s : unitInterval) (i : Fin k) : 0<(w (x,s) i i).re :=
    (crossoverPositiveShearPathWeight_lower_and_diag k (x,s)).2 i
  obtain ⟨G,P₀,hG,hP₀,_,hC,hC₀,hEnd,h⟩ :=
    exists_tendsto_crossoverCyclicComplexContinuousShearConditionedLaw_with_covariance
    k hk μ' hμ w (continuous_crossoverPositiveShearPathWeight k) hTri hPos
    q hq₀ hq₀' hδ hδ' hq hBulk hQL l hL W hW hτ hRatio A hA
  dsimp only at h
  refine ⟨G,P₀,hG,hP₀,hC,hC₀,hEnd,h.congr fun n ↦ ?_⟩
  rw [crossoverPositiveShearFrozen_joint_eq (μ n) (ν n)]

set_option maxHeartbeats 8000000 in
theorem exists_tendsto_crossoverActualFrozenShearConditionedLaw
    (k : ℕ) (hk : 0<k) (l : ℕ→ℕ) (hL : Tendsto l atTop atTop)
    (μ : (n : ℕ)→ProbabilityMeasure F[k,l n]) {μ₀ : ProbabilityMeasure X[k]}
    (hμ : Tendsto (fun n ↦ (μ n).map (crossoverPositiveShearFrozenPaths k (l n))) atTop (𝓝 μ₀))
    (q : ℕ→ℝ) {q₀ δ τ : ℝ} (hq₀ : 0≤q₀) (hq₀' : q₀<1) (hδ : 0<δ) (hδ' : δ≤1)
    (hq : ∀ n,0≤q n) (hBulk : ∀ n,q n≤1-δ) (hQL : Tendsto q atTop (𝓝 q₀))
    (W : ℕ→ℝ) (hW : ∀ n,0<W n)
    (hτ : 0<τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ)) :
    let t := 3*(τ/2)/(2*(1-q₀))
    let Q := ProbabilityMeasure.pi (fun _ : I[k] ↦ crossoverBrownianFreeDriverLaw t)
    let w := crossoverPositiveShearPathWeight k
    let ν (n : ℕ) : ProbabilityMeasure D[k,l n] :=
      ⟨multivariateGaussian 0 (crossoverCyclicProperComplexDriverCovariance k (l n) (q n) (W n)),inferInstance⟩
    let C (n : ℕ) (x : X[k]) := crossoverMatrixRowEndpointCrossMoment
      (crossoverCyclicComplexShearFiberLaw k (l n) (q n) (W n) (fun s ↦ w (x,s)))
    let A (n : ℕ) := crossoverCyclicShearReferenceCovariance k (l n) (q n) (W n)
    let R (A : R[k]) (C : S[k]) (f : V[k]) :=
      (crossoverMatrixTerminalRegressionPath (crossoverMatrixTerminalCoefficient C) f,
        crossoverGaussianReturnDensityRatio A (C 1))
    let T (n : ℕ) (p : F[k,l n]×D[k,l n]) :=
      (crossoverPositiveShearFrozenPaths k (l n) p.1,crossoverGaussianBlockPrefixPath
        (fun i ↦ gaussianComplexMatrixRealification (ginibreTangentFrozenClosingWeight p.1 i)ᴴ) p.2)
    ∃ (G : X[k]×H[k]→X[k]×V[k]) (P₀ : X[k]→ProbabilityMeasure V[k]),Measurable G ∧ Continuous P₀ ∧
      let C₀ (x : X[k]) := crossoverMatrixRowEndpointCrossMoment (P₀ x)
      (∀ x,((C₀ x) 1).PosDef) ∧
      Tendsto (fun n ↦ (((μ n).prod (ν n)).map (T n)).map (fun x ↦ (x.1,R (A n) (C n x.1) x.2))) atTop
        (𝓝 (((μ₀.prod Q).map G).map (fun x ↦ (x.1,R (t • 1) (C₀ x.1) x.2)))) := by
  intro t Q w ν C A R T
  obtain ⟨G,P₀,hG,hP₀,_,_,hEnd,h⟩ :=
    exists_tendsto_crossoverActualFrozenShearConditionedLaw_with_covariance
      k hk l hL μ hμ q hq₀ hq₀' hδ hδ' hq hBulk hQL W hW hτ hRatio
  exact ⟨G,P₀,hG,hP₀,hEnd,h⟩

end NHBandPoisson
