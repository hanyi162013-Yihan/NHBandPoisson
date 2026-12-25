module

public import NHBandPoisson.CrossoverPhysicalTensorPaths
public import NHBandPoisson.CrossoverSourceCompactWindingTest

/-! Definition 1.9. The left Haar anchor multiplies the determinant by
a constant of modulus one. Normalizing the determinant at the initial
time therefore gives the same based loop and the same winding number. -/

@[expose] public noncomputable section

open Matrix Set
open scoped Matrix.Norms.L2Operator Topology

namespace NHBandPoisson

variable {k : ℕ}
local notation "G" => ComplexUnitary (Fin k)
local notation "P" => C(unitInterval, EuclideanSpace ℂ (Fin k × Fin k))
local notation "proj" => Set.projIcc (0 : ℝ) 1 zero_le_one

theorem definition19_angular_mem (u : P) (hu : u ∈ crossoverSourceCompactBasedLoopSet k)
    (s : unitInterval) : crossoverCompactAngularMatrix (u s) ∈ Matrix.unitaryGroup (Fin k) ℂ := by
  obtain ⟨g, hg⟩ := hu.1 s
  rw [← hg]
  exact g.property

/-- The path U = a U₀ on the unit interval, extended constantly past
the endpoints. Off the set of based loops we use the constant path a. -/
def definition19Unitary (a : G) (u : P) : ℝ → G := by
  classical
  exact if hu : u ∈ crossoverSourceCompactBasedLoopSet k then
    fun s ↦ a * ⟨crossoverCompactAngularMatrix (u (proj s)), definition19_angular_mem u hu (proj s)⟩
  else fun _ ↦ a

theorem definition19Unitary_val (a : G) (u : P) (hu : u ∈ crossoverSourceCompactBasedLoopSet k) :
    ∀ s : unitInterval, (definition19Unitary a u s).val =
      a.val * crossoverCompactAngularMatrix (u s) := by
  intro s
  rw [definition19Unitary, dite_eq_left hu]
  change a.val * crossoverCompactAngularMatrix (u (proj s.val)) = _
  rw [projIcc_of_mem zero_le_one s.property]

theorem definition19Unitary_continuous (a : G) (u : P) : Continuous (definition19Unitary a u) := by
  unfold definition19Unitary
  split
  · exact continuous_const.mul
      ((continuous_crossoverCompactAngularMatrix.comp
        (u.continuous.comp continuous_projIcc)).subtype_mk _)
  · exact continuous_const

theorem definition19Unitary_endpoints (a : G) (u : P) :
    definition19Unitary a u 0 = a ∧ definition19Unitary a u 1 = a := by
  by_cases hu : u ∈ crossoverSourceCompactBasedLoopSet k
  · have h (s : unitInterval) (hs : u s = crossoverCompactUnitaryEmbedding (1 : G)) :
        definition19Unitary a u s = a := by
      apply Subtype.ext
      rw [definition19Unitary_val a u hu s, hs]
      exact Matrix.mul_one _
    exact ⟨h 0 hu.2.1, h 1 hu.2.2⟩
  · rw [definition19Unitary, dite_eq_right hu]
    exact ⟨rfl, rfl⟩

/-- Winding of the based compact bridge, with an arbitrary value off its support. -/
def definition19Winding (u : P) : ℤ := by
  classical
  exact if hu : u ∈ crossoverSourceCompactBasedLoopSet k then
    crossoverSourceCompactDeterminantWinding ⟨u, hu⟩ else 0

theorem definition19Winding_sign (u : P) (hu : u ∈ crossoverSourceCompactBasedLoopSet k) :
    crossoverSourceCompactWindingSignTest k k u = (-1 : ℂ)^((k : ℤ)*definition19Winding u) := by
  rw [definition19Winding, dite_eq_left hu]
  exact crossoverSourceCompactWindingSignTest_apply k ⟨u, hu⟩

/-- Multiplying the path by a fixed unitary leaves the normalized
determinant loop unchanged. In particular the identity holds for every
Haar anchor without an exceptional set in the anchor variable. -/
theorem definition19_normalized_determinant (a : G) (u : P)
    (hu : u ∈ crossoverSourceCompactBasedLoopSet k) (s : unitInterval) :
    (definition19Unitary a u s).val.det / (definition19Unitary a u 0).val.det =
      (crossoverSourceCompactDeterminantLoop (k := k) ⟨u, hu⟩).val s := by
  have ha : a.val.det ≠ 0 := norm_ne_zero_iff.mp (by
    rw [norm_det_complexUnitary_eq_one a]
    exact one_ne_zero)
  rw [definition19Unitary_val a u hu s, (definition19Unitary_endpoints a u).1,
    Matrix.det_mul, mul_div_cancel_left₀ _ ha]
  rfl

/-- An explicit logarithmic lift relative to the initial value certifies
that m is the winding number of det U, including the Haar factor. -/
theorem definition19Winding_lift (a : G) (u : P) (hu : u ∈ crossoverSourceCompactBasedLoopSet k) :
    ∃ f : C(unitInterval, ℂ), f 0 = 0 ∧
      (∀ s : unitInterval, Complex.exp (f s) =
        (definition19Unitary a u s).val.det / (definition19Unitary a u 0).val.det) ∧
      f 1 = (definition19Winding u : ℂ) * (2 * Real.pi * Complex.I) := by
  let p := crossoverSourceCompactDeterminantLoop (k := k) ⟨u, hu⟩
  obtain ⟨h₀, he⟩ := crossoverSourceCircleLoopLogLift_spec p
  refine ⟨crossoverSourceCircleLoopLogLift p, h₀, ?_, ?_⟩
  · intro s
    rw [definition19_normalized_determinant a u hu s]
    exact congrFun he s
  · rw [definition19Winding, dite_eq_left hu]
    exact crossoverSourceCircleLoopWinding_spec p

end NHBandPoisson

