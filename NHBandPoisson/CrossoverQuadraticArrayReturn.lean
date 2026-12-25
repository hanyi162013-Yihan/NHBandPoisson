module

public import NHBandPoisson.CrossoverQuadraticArrayReturnMoments
public import NHBandPoisson.CrossoverFiniteReturnWeightedLimit

/-! The return-weighted proposal, times the preceding total mass, is
exactly the next finite frame path measure. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "U[" k "," l "]" => GinibreHermitianComponent (k+1)→RingIncrements (l+1)
local notation "B[" l "]" => RingIncrements (l+1)
local notation "D[" k "," l "]" => EuclideanSpace ℝ (Fin (l+1)×(Fin (k+1)×Fin 2))
local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)

private theorem eq_mass_smul_returnWeightedProjection
    {X U B D : Type*} [Nonempty U] [MeasurableSpace X] [MeasurableSpace U]
    [MeasurableSpace B] [MeasurableSpace D]
    (A : FiniteMeasure U) (A' : FiniteMeasure X) (P : ProbabilityMeasure (X×ℝ))
    (ρ : Measure B) (ν : Measure D) (T : U→B→D→X×ℝ) (w : U→B→ℝ)
    (c : ℝ≥0) (hc : c=A.mass)
    (hI : Integrable (Prod.snd : X×ℝ→ℝ) (P:Measure (X×ℝ)))
    (hT : ∀ u b z,(T u b z).2=w u b)
    (hA' : ∀ f : X→ℝ≥0∞,Measurable f →
      (∫⁻ x,f x ∂(A':Measure X))=
        ∫⁻ u,∫⁻ b,ENNReal.ofReal (w u b)*(∫⁻ z,f (T u b z).1 ∂ν) ∂ρ ∂(A:Measure U))
    (hP : ∀ g : X×ℝ→ℝ≥0∞,Measurable g →
      (∫⁻ x,g x ∂(P:Measure (X×ℝ)))=
        ∫⁻ u,∫⁻ b,∫⁻ z,g (T u b z) ∂ν ∂ρ ∂(A.normalize:Measure U)) :
    A'=c • crossoverFiniteReturnWeightedProjection P hI := by
  let F := crossoverFiniteReturnWeightedProjection P hI
  have hA : (A:Measure U)=(c:ℝ≥0∞) • (A.normalize:Measure U) := by
    rw [hc]
    exact congrArg (fun μ : FiniteMeasure U ↦ (μ:Measure U)) A.self_eq_mass_smul_normalize
  apply FiniteMeasure.toMeasure_injective
  apply Measure.ext_of_lintegral
  intro f hf
  let g (x : X×ℝ) := ENNReal.ofReal x.2*f x.1
  have hg : Measurable g := measurable_snd.ennreal_ofReal.mul (hf.comp measurable_fst)
  let s (u : U) := ∫⁻ b,∫⁻ z,g (T u b z) ∂ν ∂ρ
  have hStep (u : U) :
      (∫⁻ b,ENNReal.ofReal (w u b)*(∫⁻ z,f (T u b z).1 ∂ν) ∂ρ)=s u := by
    apply lintegral_congr
    intro b
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_congr fun z ↦ by simp only [g,hT]
  change (∫⁻ x,f x ∂(A':Measure X))=∫⁻ x,f x ∂(c:ℝ≥0∞) • (F:Measure X)
  calc
    _ = ∫⁻ u,∫⁻ b,ENNReal.ofReal (w u b)*(∫⁻ z,f (T u b z).1 ∂ν) ∂ρ ∂(A:Measure U) := hA' f hf
    _ = ∫⁻ u,s u ∂(A:Measure U) := lintegral_congr hStep
    _ = ∫⁻ u,s u ∂(c:ℝ≥0∞) • (A.normalize:Measure U) :=
      congrArg (fun μ : Measure U ↦ ∫⁻ u,s u ∂μ) hA
    _ = (c:ℝ≥0∞)*(∫⁻ u,s u ∂(A.normalize:Measure U)) := lintegral_smul_measure _ _
    _ = (c:ℝ≥0∞)*(∫⁻ x,g x ∂(P:Measure (X×ℝ))) := congrArg ((c:ℝ≥0∞)*·) (hP g hg).symm
    _ = (c:ℝ≥0∞)*(∫⁻ x,f x ∂(F:Measure X)) :=
      congrArg ((c:ℝ≥0∞)*·) (lintegral_crossoverFiniteReturnWeightedProjection P hI f hf).symm
    _ = _ := by
      change (c:ℝ≥0∞) • (∫⁻ x,f x ∂(F:Measure X))=∫⁻ x,f x ∂(c:ℝ≥0∞) • (F:Measure X)
      exact (lintegral_smul_measure (μ:=(F:Measure X)) (c:ℝ≥0∞) f).symm

private theorem crossoverQuadraticFrameRankMap_snd_independent
    (k l : ℕ) (q W : ℝ) (u : U[k,l]) (b : B[l]) (z : D[k,l]) :
    (crossoverQuadraticFrameRankMap (k+1) l q W u b z).2=
      (crossoverQuadraticFrameRankMap (k+1) l q W u b 0).2 := rfl

set_option maxHeartbeats 1500000 in
private theorem lintegral_crossoverQuadraticFramePathMeasure_rankStep
    (k l : ℕ) {q δ W : ℝ} (hq : 0≤q) (hδ : 0<δ) (hδ' : δ≤1) (hBulk : q≤1-δ) (hW : 0<W)
    (h : ginibreFrameQuadraticTangentMeasure k l q W univ<⊤)
    (h' : ginibreFrameQuadraticTangentMeasure (k+1) l q W univ<⊤)
    (f : X[k+2]→ℝ≥0∞) (hf : Measurable f) :
    let A := crossoverQuadraticFrameArrayMeasure k l q W h
    let A' := crossoverQuadraticFramePathMeasure (k+1) l q W h'
    let T := crossoverQuadraticFrameRankMap (k+1) l q W
    let ρ : Measure B[l] := quadraticRingGaussianIncrementLaw q W l
    let ν : Measure D[k,l] := crossoverQuadraticDriverLaw (k+1) l q W
    (∫⁻ x,f x ∂(A':Measure X[k+2]))=
      ∫⁻ u,∫⁻ b,ENNReal.ofReal ((T u b 0).2)*(∫⁻ z,f (T u b z).1 ∂ν) ∂ρ ∂(A:Measure U[k,l]) := by
  intro A A' T ρ ν
  let a := crossoverClosedTangentStatePath (k+2) l
  let μ := ginibreFrameQuadraticTangentMeasure (k+1) l q W
  change (∫⁻ x,f x ∂μ.map a)=_
  rw [lintegral_map hf (measurable_crossoverClosedTangentStatePath (k+2) l)]
  exact lintegral_crossoverQuadraticFramePath_rankStep k l hq hδ hδ' hBulk hW f hf

set_option maxHeartbeats 2700000 in
theorem crossoverQuadraticFramePathMeasure_eq_weightedProposal
    (k l : ℕ) {q δ W : ℝ} (hq : 0≤q) (hδ : 0<δ) (hδ' : δ≤1) (hBulk : q≤1-δ) (hW : 0<W)
    (h : ginibreFrameQuadraticTangentMeasure k l q W univ<⊤)
    (h' : ginibreFrameQuadraticTangentMeasure (k+1) l q W univ<⊤)
    (hI : Integrable (Prod.snd : X[k+2]×ℝ→ℝ) (crossoverQuadraticArrayProposal k l q W h:Measure (X[k+2]×ℝ))) :
    crossoverQuadraticFramePathMeasure (k+1) l q W h'=
      (crossoverQuadraticFramePathMeasure k l q W h).mass •
        crossoverFiniteReturnWeightedProjection (crossoverQuadraticArrayProposal k l q W h) hI := by
  let A : FiniteMeasure U[k,l] := crossoverQuadraticFrameArrayMeasure k l q W h
  let A' : FiniteMeasure X[k+2] := crossoverQuadraticFramePathMeasure (k+1) l q W h'
  let P : ProbabilityMeasure (X[k+2]×ℝ) := crossoverQuadraticArrayProposal k l q W h
  let T : U[k,l]→B[l]→D[k,l]→X[k+2]×ℝ := crossoverQuadraticFrameRankMap (k+1) l q W
  let w : U[k,l]→B[l]→ℝ := fun u b ↦ (T u b 0).2
  let ρ : Measure B[l] := quadraticRingGaussianIncrementLaw q W l
  let ν : Measure D[k,l] := crossoverQuadraticDriverLaw (k+1) l q W
  let c : ℝ≥0 := (crossoverQuadraticFramePathMeasure k l q W h).mass
  have hc : c=A.mass :=
    crossoverQuadraticFramePathMeasure_mass k l q W h
  change A'=c • crossoverFiniteReturnWeightedProjection P hI
  refine eq_mass_smul_returnWeightedProjection A A' P ρ ν T w c hc hI ?_ ?_ ?_
  · exact crossoverQuadraticFrameRankMap_snd_independent k l q W
  · exact lintegral_crossoverQuadraticFramePathMeasure_rankStep k l hq hδ hδ' hBulk hW h h'
  · exact lintegral_crossoverQuadraticArrayProposal k l hq hδ hδ' hBulk hW h

end NHBandPoisson
