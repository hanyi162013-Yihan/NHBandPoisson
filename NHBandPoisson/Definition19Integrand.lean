module

public import NHBandPoisson.Definition19Source
public import NHBandPoisson.Definition19Angular
public import NHBandPoisson.Definition19Determinant
public import NHBandPoisson.CrossoverPathEquation

/-! Definition 1.9 on the sample space of the Haar anchor, compact
bridge and Cholesky coordinates of the positive bridge. The same formula
works for every choice of solution of the paper's initial value problem. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {j : ℕ}
local notation "I" => Fin (j+1)
local notation "G" => ComplexUnitary I
local notation "P" => C(unitInterval,EuclideanSpace ℂ (I × I))
local notation "X" => (C(unitInterval,I → ℝ) × C(unitInterval,I → I → ℂ))
local notation "V" => (FlagLowerEntry (j+1) → ℂ)
local notation "B" => ((I × I) ⊕ (I × I))
local notation "Response" => (ℝ → Matrix B B ℂ)

abbrev Definition19Sample (j : ℕ) :=
  ComplexUnitary (Fin (j+1)) × C(unitInterval,EuclideanSpace ℂ (Fin (j+1) × Fin (j+1))) ×
    (C(unitInterval,Fin (j+1) → ℝ) × C(unitInterval,Fin (j+1) → Fin (j+1) → ℂ))

local notation "Ω" => Definition19Sample j

def definition19Y (ω : Ω) := definition19Frame ω.2.2
def definition19U (ω : Ω) := definition19Unitary ω.1 ω.2.1
def definition19m (ω : Ω) := definition19Winding ω.2.1

def Definition19Solves (τ : ℝ) (d : I → ℂ) (t : V) (ω : Ω) (Φ : Response) : Prop :=
  CrossoverPathSolves τ (diagonal d) (schurFlagUpperOfSpectral d t)
    (crossoverMeanNormalizedFrame (definition19Y ω)) (definition19U ω) Φ

theorem definition19_solution_exists (τ : ℝ) (d : I → ℂ) (t : V) (ω : Ω) :
    ∃ Φ : Response, Definition19Solves τ d t ω Φ := by
  obtain ⟨Φ,hΦ,_⟩ := exists_crossoverPathSolves_meanNormalized τ (diagonal d)
    (schurFlagUpperOfSpectral d t) (definition19Y ω) (definition19U ω)
    (definition19Frame_continuous ω.2.2).continuousOn
    (definition19Unitary_continuous ω.1 ω.2.1).continuousOn
    (fun s _ ↦ definition19Frame_posDef ω.2.2 s)
  exact ⟨Φ,hΦ⟩

def definition19Phi (τ : ℝ) (d : I → ℂ) (t : V) (ω : Ω) : Response :=
  (definition19_solution_exists τ d t ω).choose

theorem definition19Phi_solves (τ : ℝ) (d : I → ℂ) (t : V) (ω : Ω) :
    Definition19Solves τ d t ω (definition19Phi τ d t ω) :=
  (definition19_solution_exists τ d t ω).choose_spec

def definition19Weight (d : I → ℂ) (t : V) (ω : Ω) (Φ : Response) : ℂ :=
  crossoverPathSignedWeight (diagonal d) (schurFlagUpperOfSpectral d t)
    (crossoverMeanNormalizedFrame (definition19Y ω)) (definition19U ω) (definition19m ω) Φ

set_option maxHeartbeats 2000000 in
/-- Pointwise equality on the support, before integrating any of the fields. -/
theorem definition19_integrand {τ : ℝ} {d : I → ℂ} {t : V} {ω : Ω} {Φ : Response}
    (hu : ω.2.1 ∈ crossoverSourceCompactBasedLoopSet (j+1))
    (hΦ : Definition19Solves τ d t ω Φ) :
    crossoverCenterContinuumWindingSource d ((ω.1,t),ω.2) *
      crossoverCenterContinuumBorderAt τ d ((ω.1,t),ω.2) = definition19Weight d t ω Φ := by
  let F := crossoverMeanNormalizedFrame (definition19Y ω)
  let U := definition19U ω
  let A := schurFlagUpperOfSpectral d t
  have hF := definition19Frame_normalized ω.2.2
  have hU := definition19Unitary_val ω.1 ω.2.1 hu
  have hB : crossoverCenterContinuumBorderAt τ d ((ω.1,t),ω.2) =
      crossoverPathDeterminant F U Φ :=
    definition19_determinant τ (diagonal d) A ω.1 (crossoverPhysicalLimitGram ω.2.2)
      ω.2.1 F U hF hU Φ hΦ
  have hS : crossoverCenterContinuumSourceAt d ((ω.1,t),ω.2) =
      Complex.exp (crossoverPathSourceExponent (diagonal d) A F U) :=
    definition19_source ω.1 d A ω.2.2 ω.2.1 F U hF hU
  rw [hB, crossoverCenterContinuumWindingSource, hS]
  change crossoverSourceCompactWindingSignTest (j+1) (j+1) ω.2.1 * _ * _ = _
  rw [definition19Winding_sign ω.2.1 hu, mul_right_comm]
  rfl

end NHBandPoisson
