module

public import NHBandPoisson.GinibreSpectralHeatLogMoments
public import Mathlib.Analysis.CStarAlgebra.Unitary.Span
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-! Any fixed-rank mean invariant under all unitary conjugations is a
scalar matrix. -/

@[expose] public noncomputable section

open Matrix Set
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F

theorem exists_eq_smul_one_of_crossover_unitaryConjInvariant (A : M)
    (hA : ∀ u : U, u.val * A * u.valᴴ = A) :
    ∃ a : ℂ, A = a • (1 : M) := by
  let C : M →ₗ[ℂ] M :=
    { toFun := fun B ↦ A * B - B * A
      map_add' := fun B D ↦ by simp only [Matrix.mul_add, Matrix.add_mul]; abel
      map_smul' := fun z B ↦ by
        simp only [Matrix.mul_smul, Matrix.smul_mul, smul_sub, RingHom.id_apply] }
  have hUnit (u : M) (hu : u ∈ unitary M) : u ∈ LinearMap.ker C := by
    have h := congrArg (fun B : M ↦ B * u) (hA ⟨u,hu⟩)
    change u * A * uᴴ * u = A * u at h
    have hu' : uᴴ * u = 1 := Unitary.star_mul_self_of_mem hu
    simp only [Matrix.mul_assoc, hu', Matrix.mul_one] at h
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr h.symm)
  have hSpan : Submodule.span ℂ (unitary M : Set M) ≤ LinearMap.ker C :=
    Submodule.span_le.mpr hUnit
  rw [CStarAlgebra.span_unitary] at hSpan
  have hComm (B : M) : A * B = B * A :=
    sub_eq_zero.mp (LinearMap.mem_ker.mp (hSpan Submodule.mem_top))
  have hDiag (i j : F) : A i i = A j j := by
    have h := congrArg (fun B : M ↦ B i j) (hComm (Matrix.single i j 1))
    simp [Matrix.mul_apply, Matrix.single, Matrix.of_apply, mul_ite, ite_mul] at h
    exact h
  have hOff (i j : F) (hij : i ≠ j) : A i j = 0 := by
    have h := congrArg (fun B : M ↦ B i j) (hComm (Matrix.single j j 1))
    simp [Matrix.mul_apply, Matrix.single, Matrix.of_apply, mul_ite, hij.symm] at h
    exact h
  by_cases hk : 0 < k
  · let i₀ : F := ⟨0,hk⟩
    refine ⟨A i₀ i₀, ?_⟩
    ext i j
    by_cases h : i = j
    · subst j
      simpa using hDiag i i₀
    · simp [h, hOff i j h]
  · refine ⟨0, ?_⟩
    ext i j
    exact (hk (i.val.zero_le.trans_lt i.isLt)).elim

end NHBandPoisson
