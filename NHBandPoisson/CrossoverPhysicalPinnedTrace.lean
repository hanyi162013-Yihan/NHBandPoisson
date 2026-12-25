module

public import NHBandPoisson.CrossoverPinnedTraceCalibration
public import NHBandPoisson.CrossoverPhysicalPinnedSourceEntry

/-! Fixed-lag traces of the actual physical residual are controlled
by local relative frames and angles, including terms at exceptional cuts. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Kronecker Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "A" => Matrix (F×F) (F×F) ℂ
local notation "V" => Matrix (J×F) F ℂ

theorem trace_ginibreRingCausalSpatialBlock_physical_pinned_source_mul
    (Q : V) (T D U : M) (ε : ℝ) (i j : J) :
    let G (s : J) := (ginibreRingBlockRows Q s)ᴴ*ginibreRingBlockRows Q s
    let K := (ginibreRingBlockRows Q j)⁻¹*ginibreRingBlockRows Q i
    let E := ginibreRingCausalSpatialBlock
      (ginibreRingResidualBySite Q T D ε*ginibreRingCutAmplitudeTransfer Q) i j
    (E*((1:M) ⊗ₖ U)).trace =
      (crossoverPinnedSourceEntry ginibreRingOrdinaryWeight G ((ε:ℂ) • D) T 0 i j*
        (K ⊗ₖ U)).trace := by
  intro G K E
  let A₀ := ginibreRingBlockRows Q i ⊗ₖ (1:M)
  let A₁ := ginibreRingBlockRows Q j ⊗ₖ (1:M)
  let C := crossoverPinnedSourceEntry ginibreRingOrdinaryWeight G ((ε:ℂ) • D) T 0 i j
  have hE : E=A₀*C*A₁⁻¹ := ginibreRingCausalSpatialBlock_physical_pinned_source Q T D ε i j
  have hA : A₁⁻¹*((1:M) ⊗ₖ U)*A₀=K ⊗ₖ U := by
    unfold A₀ A₁ K
    rw [Matrix.inv_kronecker,inv_one,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,
      Matrix.mul_one,Matrix.one_mul,Matrix.mul_one]
  rw [hE,Matrix.mul_assoc A₀,Matrix.mul_assoc A₀,Matrix.trace_mul_comm A₀]
  calc
    _ = (C*(A₁⁻¹*((1:M) ⊗ₖ U)*A₀)).trace := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hA]

theorem norm_trace_ginibreRingCausalSpatialBlock_physical_pinned_source_mul_le
    (Q : V) (T D U : M) (ε : ℝ) (i j : J) (hT : T.trace=0) (hD : D.trace=0)
    {η : ℝ} (hη : 0≤η) :
    let G (s : J) := (ginibreRingBlockRows Q s)ᴴ*ginibreRingBlockRows Q s
    let K := (ginibreRingBlockRows Q j)⁻¹*ginibreRingBlockRows Q i
    let C := (∑ s, ginibreRingOrdinaryWeight i s • G s : M)
    let E := ginibreRingCausalSpatialBlock
      (ginibreRingResidualBySite Q T D ε*ginibreRingCutAmplitudeTransfer Q) i j
    (∀ s,ginibreRingOrdinaryWeight i s≠0 → ‖C⁻¹*G s*K-1‖≤η) →
    ‖(E*((1:M) ⊗ₖ U)).trace‖≤
      ‖K.trace‖*((k+1:ℝ)*|ε| * ‖D‖*‖U-1‖) + ((k+1:ℝ)*‖T‖*η)*‖U.trace‖ := by
  intro G K C E hClose
  rw [show (E*((1:M) ⊗ₖ U)).trace=_ from
    trace_ginibreRingCausalSpatialBlock_physical_pinned_source_mul Q T D U ε i j]
  have hD' : (((ε:ℂ) • D):M).trace=0 := by rw [Matrix.trace_smul,hD,smul_zero]
  simpa only [norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_assoc,Nat.cast_succ] using
    norm_trace_crossoverPinnedSourceEntry_mul_kronecker_le G ((ε:ℂ) • D) T K U i j hD' hT hη hClose

end NHBandPoisson
