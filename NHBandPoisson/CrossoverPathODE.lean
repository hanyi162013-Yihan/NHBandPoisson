module

public import NHBandPoisson.CrossoverPathFunctional
public import Mathlib.Analysis.ODE.ExistUnique

/-! The continuum special determinant is independent of the choice of
solution of the path equation. At rank one it is a product of two
scalar integrals. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped Kronecker Matrix.Norms.L2Operator NNReal Topology

namespace NHBandPoisson

local notation "F[" k "]" => Fin k
local notation "M[" k "]" => Matrix (F[k]) (F[k]) ℂ
local notation "P[" k "]" => (F[k]×F[k])
local notation "A[" k "]" => (P[k] ⊕ P[k])
local notation "G[" k "]" => ComplexUnitary (F[k])
local notation "J" => Icc (0:ℝ) 1

theorem crossoverPathSolves_unique {k : ℕ} (τ : ℝ) (D B : M[k])
    (F : ℝ → M[k]) (U : ℝ → G[k]) (Φ Ψ : ℝ → Matrix (A[k]) (A[k]) ℂ)
    (hC : ContinuousOn (fun s ↦ crossoverPathCoefficient τ D B (F s) (U s)) J)
    (hΦ : CrossoverPathSolves τ D B F U Φ) (hΨ : CrossoverPathSolves τ D B F U Ψ) :
    EqOn Φ Ψ J := by
  let C (s : ℝ) := crossoverPathCoefficient τ D B (F s) (U s)
  let v (s : ℝ) (Q : Matrix (A[k]) (A[k]) ℂ) := C s*Q
  obtain ⟨s₀,hs₀,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0,by norm_num⟩ hC.norm
  have hLip (s : ℝ) (hs : s∈Ico (0:ℝ) 1) : LipschitzWith ‖C s₀‖₊ (v s) := by
    apply LipschitzWith.of_dist_le_mul
    intro X Y
    rw [dist_eq_norm,dist_eq_norm,← Matrix.mul_sub]
    exact (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (hmax (mem_Icc_of_Ico hs)) (norm_nonneg _))
  have hSubset (s : ℝ) (hs : s∈Ico (0:ℝ) 1) : J∈𝓝[Ici s] s := by
    have hA : Iio (1:ℝ)∈𝓝[Ici s] s :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs.2)
    filter_upwards [hA,self_mem_nhdsWithin] with t ht hts
    exact ⟨hs.1.trans hts,ht.le⟩
  exact ODE_solution_unique_of_mem_Icc_right (s:=fun _ ↦ Set.univ)
    (fun s hs ↦ (hLip s hs).lipschitzOnWith)
    (fun s hs ↦ (hΦ.2 s hs).continuousWithinAt)
    (fun s hs ↦ (hΦ.2 s (mem_Icc_of_Ico hs)).mono_of_mem_nhdsWithin (hSubset s hs))
    (fun _ _ ↦ Set.mem_univ _)
    (fun s hs ↦ (hΨ.2 s hs).continuousWithinAt)
    (fun s hs ↦ (hΨ.2 s (mem_Icc_of_Ico hs)).mono_of_mem_nhdsWithin (hSubset s hs))
    (fun _ _ ↦ Set.mem_univ _) (hΦ.1.trans hΨ.1.symm)

theorem crossoverPathDeterminant_congr {k : ℕ} (F : ℝ → M[k]) (U : ℝ → G[k])
    {Φ Ψ : ℝ → Matrix (A[k]) (A[k]) ℂ} (h : EqOn Φ Ψ J) :
    crossoverPathDeterminant F U Φ=crossoverPathDeterminant F U Ψ := by
  unfold crossoverPathDeterminant
  congr 1
  ext i j
  change (∫ s in (0:ℝ)..1, _)=(∫ s in (0:ℝ)..1, _)
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le zero_le_one] at hs
  dsimp only
  rw [h hs]

private theorem crossoverMatrixPathIntegral_blockDiagonal {I : Type*}
    (A B : ℝ → Matrix I I ℂ) :
    crossoverMatrixPathIntegral (fun s ↦ Matrix.fromBlocks (A s) 0 0 (B s))=
      Matrix.fromBlocks (crossoverMatrixPathIntegral A) 0 0 (crossoverMatrixPathIntegral B) := by
  ext i j
  cases i <;> cases j <;>
    simp [crossoverMatrixPathIntegral,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂]

theorem crossoverPathDeterminant_rankOne (τ : ℝ) (D : M[1]) (F : ℝ → M[1]) (U : ℝ → G[1])
    (Φ : ℝ → Matrix (A[1]) (A[1]) ℂ) (h : CrossoverPathSolves τ D D F U Φ) :
    crossoverPathDeterminant F U Φ=
      (∫ s in (0:ℝ)..1, F s 0 0*star ((U s).val 0 0))*
      (∫ s in (0:ℝ)..1, (F s)⁻¹ 0 0*(U s).val 0 0) := by
  rw [crossoverPathDeterminant_congr F U (crossoverPathSolves_rankOne_eq_one τ D F U Φ h)]
  unfold crossoverPathDeterminant
  let _ : Unique (P[1]) := ⟨⟨(0,0)⟩,fun _ ↦ Subsingleton.elim _ _⟩
  simp only [Matrix.mul_one,crossoverMatrixPathIntegral_blockDiagonal,
    Matrix.det_fromBlocks_zero₂₁,Matrix.det_unique]
  rfl

end NHBandPoisson
