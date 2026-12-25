module

public import NHBandPoisson.SchurFlagSpectralCoordinateSplit
public import NHBandPoisson.GinibreUnitarySpectralHeat
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! The pathwise integrand of Definition 1.7. The frame and unitary
paths, winding number and solution of the linear initial-value
problem are arguments to the functional. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace NHBandPoisson

local notation "F[" k "]" => Fin k
local notation "M[" k "]" => Matrix (F[k]) (F[k]) ℂ
local notation "P[" k "]" => (F[k]×F[k])
local notation "A[" k "]" => (P[k] ⊕ P[k])
local notation "G[" k "]" => ComplexUnitary (F[k])

def crossoverBrownianTime (τ : ℝ) : ℝ := 3*τ/2

def crossoverEffectiveRatio (τ : ℝ) (a : ℂ) : ℝ := τ/(1-‖a‖^2)

def crossoverMatrixPathIntegral {I : Type*} (A : ℝ → Matrix I I ℂ) : Matrix I I ℂ :=
  Matrix.of fun i j ↦ ∫ t in (0:ℝ)..1, A t i j

def crossoverMeanNormalizedFrame {k : ℕ} (P : ℝ → M[k]) (s : ℝ) : M[k] :=
  let K := CFC.sqrt (crossoverMatrixPathIntegral P)
  K⁻¹*P s*K⁻¹

def crossoverTensorSource {k : ℕ} (D A : M[k]) : Matrix (P[k]) (P[k]) ℂ :=
  (1:M[k]) ⊗ₖ D - A ⊗ₖ (1:M[k])

def crossoverPositiveTensor {k : ℕ} (F : M[k]) (U : G[k]) : Matrix (P[k]) (P[k]) ℂ :=
  F ⊗ₖ U.valᴴ

def crossoverInverseTensor {k : ℕ} (F : M[k]) (U : G[k]) : Matrix (P[k]) (P[k]) ℂ :=
  F⁻¹ ⊗ₖ U.val

def crossoverPathCoefficient {k : ℕ} (τ : ℝ) (D A F : M[k]) (U : G[k]) :
    Matrix (A[k]) (A[k]) ℂ :=
  let M := crossoverTensorSource D A
  ((Real.sqrt (crossoverBrownianTime τ):ℝ):ℂ) •
    Matrix.fromBlocks 0 (M*crossoverInverseTensor F U) (Mᴴ*crossoverPositiveTensor F U) 0

def CrossoverPathSolves {k : ℕ} (τ : ℝ) (D A : M[k]) (F : ℝ → M[k]) (U : ℝ → G[k])
    (Φ : ℝ → Matrix (A[k]) (A[k]) ℂ) : Prop :=
  Φ 0=1 ∧ ∀ s ∈ Icc (0:ℝ) 1,
    HasDerivWithinAt Φ (crossoverPathCoefficient τ D A (F s) (U s)*Φ s) (Icc (0:ℝ) 1) s

def crossoverPathDeterminant {k : ℕ} (F : ℝ → M[k]) (U : ℝ → G[k])
    (Φ : ℝ → Matrix (A[k]) (A[k]) ℂ) : ℂ :=
  (crossoverMatrixPathIntegral fun s ↦
    Matrix.fromBlocks (crossoverPositiveTensor (F s) (U s)) 0 0
      (crossoverInverseTensor (F s) (U s))*Φ s).det

def crossoverPathSourceExponent {k : ℕ} (D A : M[k]) (F : ℝ → M[k]) (U : ℝ → G[k]) : ℂ :=
  ∫ s in (0:ℝ)..1, ((U s).valᴴ*D*(U s).val*Dᴴ).trace-(Aᴴ*F s*A*(F s)⁻¹).trace

def crossoverPathSignedWeight {k : ℕ} (D A : M[k]) (F : ℝ → M[k]) (U : ℝ → G[k])
    (m : ℤ) (Φ : ℝ → Matrix (A[k]) (A[k]) ℂ) : ℂ :=
  (-1:ℂ)^((k:ℤ)*m)*crossoverPathDeterminant F U Φ*Complex.exp (crossoverPathSourceExponent D A F U)

def crossoverCompactPrefactor (k : ℕ) (τ c : ℝ) : ℂ :=
  let T := crossoverBrownianTime τ
  ((c*(2*Real.pi*T)^((k:ℝ)^2/2)*Real.exp (-τ*k*((k:ℝ)^2-1)/16):ℝ):ℂ)*
    ginibreUnitarySpectralHeat k T 1

def crossoverBridgeIntegral {Ω : Type*} [MeasurableSpace Ω]
    {k : ℕ} (τ c : ℝ) (μ : Measure Ω) (P : Ω → ℝ → M[k]) (U : Ω → ℝ → G[k])
    (m : Ω → ℤ) (x : F[k] → ℂ)
    (Φ : (FlagLowerEntry k → ℂ) → Ω → ℝ → Matrix (A[k]) (A[k]) ℂ) : ℂ :=
  crossoverCompactPrefactor k τ c *
    (∫ z : FlagLowerEntry k → ℂ, ∫ ω, crossoverPathSignedWeight (Matrix.diagonal x)
      (schurFlagUpperOfSpectral x z) (crossoverMeanNormalizedFrame (P ω)) (U ω) (m ω) (Φ z ω) ∂μ) /
      (Real.pi:ℂ)^(Fintype.card (FlagLowerEntry k))

theorem crossoverBrownianTime_effectiveRatio (τ : ℝ) (a : ℂ) :
    crossoverBrownianTime (crossoverEffectiveRatio τ a)=3*τ/(2*(1-‖a‖^2)) := by
  unfold crossoverBrownianTime crossoverEffectiveRatio
  by_cases h : (1-‖a‖^2:ℝ)=0
  · simp [h]
  · field_simp [h]

theorem crossoverTensorSource_rankOne (D : M[1]) : crossoverTensorSource D D=0 := by
  ext ⟨i,j⟩ ⟨u,v⟩
  rw [Subsingleton.elim i u,Subsingleton.elim j v,Subsingleton.elim v u]
  simp [crossoverTensorSource]

theorem crossoverPathSolves_rankOne_eq_one (τ : ℝ) (D : M[1]) (F : ℝ → M[1])
    (U : ℝ → G[1]) (Φ : ℝ → Matrix (A[1]) (A[1]) ℂ)
    (h : CrossoverPathSolves τ D D F U Φ) :
    EqOn Φ (fun _ ↦ 1) (Icc (0:ℝ) 1) := by
  have hD (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : HasDerivWithinAt Φ 0 (Icc (0:ℝ) 1) s := by
    simpa only [crossoverPathCoefficient,crossoverTensorSource_rankOne,Matrix.zero_mul,
      Matrix.conjTranspose_zero,Matrix.fromBlocks_zero,smul_zero] using h.2 s hs
  intro s hs
  rw [constant_of_derivWithin_zero (fun s hs ↦ (hD s hs).differentiableWithinAt)
    (fun s hs ↦ (hD s (mem_Icc_of_Ico hs)).derivWithin
      (uniqueDiffOn_Icc (by norm_num : (0:ℝ)<1) s (mem_Icc_of_Ico hs))) s hs,h.1]

private theorem crossover_rankOne_mul_comm (A B : M[1]) : A*B=B*A := by
  ext i j
  rw [Subsingleton.elim i 0,Subsingleton.elim j 0]
  simp [Matrix.mul_apply,mul_comm]

theorem crossoverPathSourceExponent_rankOne (D : M[1]) (F : ℝ → M[1])
    (U : ℝ → G[1]) (hF : ∀ s ∈ Icc (0:ℝ) 1, IsUnit (F s).det) :
    crossoverPathSourceExponent D D F U=0 := by
  unfold crossoverPathSourceExponent
  calc
    _ = ∫ _ : ℝ in (0:ℝ)..1, (0:ℂ) := by
      apply intervalIntegral.integral_congr
      intro s hs
      dsimp only
      rw [uIcc_of_le zero_le_one] at hs
      have hU : (U s).valᴴ*(U s).val=1 := Unitary.star_mul_self_of_mem (U s).property
      have hUnitary : (U s).valᴴ*D*(U s).val=D := by
        rw [Matrix.mul_assoc (U s).valᴴ D (U s).val,crossover_rankOne_mul_comm D (U s).val,
          ← Matrix.mul_assoc (U s).valᴴ (U s).val,hU,Matrix.one_mul]
      have hFrame : Dᴴ*F s*D*(F s)⁻¹=Dᴴ*D := by
        rw [Matrix.mul_assoc Dᴴ (F s) D,crossover_rankOne_mul_comm (F s) D,
          ← Matrix.mul_assoc Dᴴ D,Matrix.mul_assoc (Dᴴ*D) (F s) (F s)⁻¹,
          Matrix.mul_nonsing_inv _ (hF s hs),Matrix.mul_one]
      rw [hUnitary,hFrame,crossover_rankOne_mul_comm D Dᴴ,sub_self]
    _ = 0 := intervalIntegral.integral_zero

end NHBandPoisson
