module

public import NHBandPoisson.CrossoverQuadraticProposalLimit
public import NHBandPoisson.CrossoverQuadraticFrameReturnMoments
public import NHBandPoisson.CrossoverQuadraticFrameMeasure

/-! Normalizing the preceding finite array and sampling independent
drivers produces the proposal used in the exact rank step. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "U[" k "," l "]" => GinibreHermitianComponent (k+1)→RingIncrements (l+1)
local notation "B[" l "]" => RingIncrements (l+1)
local notation "D[" k "," l "]" => EuclideanSpace ℝ (Fin (l+1)×(Fin (k+1)×Fin 2))
local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)
local notation "P[" k "," l "]" => (U[k,l]×B[l])×D[k,l]
local notation "G[" k "]" => X[k]×C(unitInterval,ℝ)

def crossoverQuadraticFrameArrayMeasure (k l : ℕ) (q W : ℝ)
    (h : ginibreFrameQuadraticTangentMeasure k l q W univ<⊤) : FiniteMeasure U[k,l] :=
  ⟨ginibreFrameQuadraticTangentMeasure k l q W,⟨h⟩⟩

def crossoverQuadraticFramePathMeasure (k l : ℕ) (q W : ℝ)
    (h : ginibreFrameQuadraticTangentMeasure k l q W univ<⊤) : FiniteMeasure X[k+1] :=
  (crossoverQuadraticFrameArrayMeasure k l q W h).map (crossoverClosedTangentStatePath (k+1) l)

theorem crossoverQuadraticFrameArrayMeasure_ne_zero (k l : ℕ) (q W : ℝ)
    (h : ginibreFrameQuadraticTangentMeasure k l q W univ<⊤) :
    crossoverQuadraticFrameArrayMeasure k l q W h≠0 := by
  intro he
  have he' := congrArg (fun A : FiniteMeasure U[k,l] ↦ (A:Measure U[k,l]) univ) he
  exact (ginibreFrameQuadraticTangentMeasure_univ_pos q W).ne' (by simpa [crossoverQuadraticFrameArrayMeasure] using he')

theorem crossoverQuadraticFramePathMeasure_mass (k l : ℕ) (q W : ℝ)
    (h : ginibreFrameQuadraticTangentMeasure k l q W univ<⊤) :
    (crossoverQuadraticFramePathMeasure k l q W h).mass=(crossoverQuadraticFrameArrayMeasure k l q W h).mass := by
  apply ENNReal.coe_injective
  rw [FiniteMeasure.ennreal_mass,FiniteMeasure.ennreal_mass]
  change ((crossoverQuadraticFrameArrayMeasure k l q W h:Measure U[k,l]).map
    (crossoverClosedTangentStatePath (k+1) l)) univ=(crossoverQuadraticFrameArrayMeasure k l q W h:Measure U[k,l]) univ
  rw [Measure.map_apply (measurable_crossoverClosedTangentStatePath (k+1) l) MeasurableSet.univ,Set.preimage_univ]

theorem crossoverQuadraticFramePathMeasure_ne_zero (k l : ℕ) (q W : ℝ)
    (h : ginibreFrameQuadraticTangentMeasure k l q W univ<⊤) :
    crossoverQuadraticFramePathMeasure k l q W h≠0 := by
  apply (FiniteMeasure.mass_nonzero_iff _).mp
  rw [crossoverQuadraticFramePathMeasure_mass]
  exact (FiniteMeasure.mass_nonzero_iff _).mpr (crossoverQuadraticFrameArrayMeasure_ne_zero k l q W h)

def crossoverQuadraticDiagonalLaw (l : ℕ) (q W : ℝ) : ProbabilityMeasure B[l] :=
  ⟨quadraticRingGaussianIncrementLaw q W l,inferInstance⟩

def crossoverQuadraticArrayRankMap (k l : ℕ) (q W : ℝ) (p : P[k,l]) : X[k+2]×ℝ :=
  crossoverQuadraticFrameRankMap (k+1) l q W p.1.1 p.1.2 p.2

theorem measurable_crossoverQuadraticArrayRankMap (k l : ℕ) {q δ W : ℝ}
    (hq : 0≤q) (hδ : 0<δ) (hδ' : δ≤1) (hBulk : q≤1-δ) (hW : 0<W) :
    Measurable (crossoverQuadraticArrayRankMap k l q W) := by
  let T : P[k,l]→G[k+1]×D[k,l] := Prod.map
    (Prod.map (crossoverClosedTangentStatePath (k+1) l) (ringIncrementPathReadout (l+1) (1/2))) id
  have hT : Measurable T := ((measurable_crossoverClosedTangentStatePath (k+1) l).prodMap
    (continuous_ringIncrementPathReadout _ _).measurable).prodMap measurable_id
  have he : crossoverQuadraticArrayRankMap k l q W=(crossoverQuadraticStateRankMap (k+1) l q W)∘T := by
    funext x
    exact crossoverQuadraticFrameRankMap_eq_stateRankMap (k+1) l hq hδ hδ' hBulk hW x.1.1 x.1.2 x.2
  rw [he]
  exact (measurable_crossoverQuadraticStateRankMap (k+1) l q W).comp hT

def crossoverQuadraticArrayProposal (k l : ℕ) (q W : ℝ)
    (h : ginibreFrameQuadraticTangentMeasure k l q W univ<⊤) : ProbabilityMeasure (X[k+2]×ℝ) :=
  ((((crossoverQuadraticFrameArrayMeasure k l q W h).normalize.prod (crossoverQuadraticDiagonalLaw l q W)).prod
    (crossoverQuadraticDriverLaw (k+1) l q W))).map (crossoverQuadraticArrayRankMap k l q W)

set_option maxHeartbeats 6600000 in
theorem crossoverQuadraticArrayProposal_eq_stateProposal (k l : ℕ) {q δ W : ℝ}
    (hq : 0≤q) (hδ : 0<δ) (hδ' : δ≤1) (hBulk : q≤1-δ) (hW : 0<W)
    (h : ginibreFrameQuadraticTangentMeasure k l q W univ<⊤) :
    let μ := (crossoverQuadraticFramePathMeasure k l q W h).normalize
    let ρ := (crossoverQuadraticDiagonalLaw l q W).map (ringIncrementPathReadout (l+1) (1/2))
    let ν := crossoverQuadraticDriverLaw (k+1) l q W
    crossoverQuadraticArrayProposal k l q W h=
      (((μ.prod ρ).prod ν)).map (crossoverQuadraticStateRankMap (k+1) l q W) := by
  intro μ ρ ν
  let A := crossoverQuadraticFrameArrayMeasure k l q W h
  let a := crossoverClosedTangentStatePath (k+1) l
  let b := ringIncrementPathReadout (l+1) (1/2)
  have ha : Measurable a := measurable_crossoverClosedTangentStatePath (k+1) l
  have hb : Measurable b := (continuous_ringIncrementPathReadout _ _).measurable
  have hμ : μ=A.normalize.map a := by
    apply ProbabilityMeasure.toMeasure_injective
    change ((A.map a).normalize : Measure X[k+1])=Measure.map a (A.normalize:Measure U[k,l])
    have hMass : (A.map a).mass=A.mass := crossoverQuadraticFramePathMeasure_mass k l q W h
    rw [(A.map a).toMeasure_normalize_eq_of_nonzero (crossoverQuadraticFramePathMeasure_ne_zero k l q W h),
      A.toMeasure_normalize_eq_of_nonzero (crossoverQuadraticFrameArrayMeasure_ne_zero k l q W h),
      Measure.map_smul (hf:=ha.aemeasurable),hMass]
    rfl
  have hρ : ρ=(crossoverQuadraticDiagonalLaw l q W).map b := rfl
  let P := (A.normalize.prod (crossoverQuadraticDiagonalLaw l q W)).prod ν
  let T : P[k,l]→G[k+1]×D[k,l] := Prod.map (Prod.map a b) id
  have hT : Measurable T := (ha.prodMap hb).prodMap measurable_id
  have hProd : (μ.prod ρ).prod ν=P.map T := by
    rw [hμ,hρ,ProbabilityMeasure.map_prod_map _ _ ha hb]
    have hid : ν.map id=ν := by
      apply ProbabilityMeasure.toMeasure_injective
      exact Measure.map_id
    conv_lhs => rw [← hid]
    exact ProbabilityMeasure.map_prod_map _ _ (ha.prodMap hb) measurable_id
  rw [hProd]
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map (crossoverQuadraticArrayRankMap k l q W) ↑P=
    Measure.map (crossoverQuadraticStateRankMap (k+1) l q W) (Measure.map T ↑P)
  rw [Measure.map_map (measurable_crossoverQuadraticStateRankMap (k+1) l q W) hT]
  congr 1
  funext x
  exact crossoverQuadraticFrameRankMap_eq_stateRankMap (k+1) l hq hδ hδ' hBulk hW x.1.1 x.1.2 x.2

end NHBandPoisson
