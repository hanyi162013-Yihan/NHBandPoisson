module

public import NHBandPoisson.CrossoverPathODEExistence
public import NHBandPoisson.CrossoverFrameNormalization

/-! The determinant ODE has a solution for each continuous positive
frame and continuous unitary path. The determinant is fixed by the
paths and the two source matrices. -/

@[expose] public noncomputable section

open Matrix Set
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "G" => ComplexUnitary (Fin k)
local notation "J" => Icc (0:ℝ) 1
local notation "A" => ((Fin k×Fin k) ⊕ (Fin k×Fin k))

theorem continuousOn_crossoverPathCoefficient (τ : ℝ) (D B : M)
    (F : ℝ → M) (U : ℝ → G)
    (hF : ContinuousOn F J) (hU : ContinuousOn U J) (hI : ∀ s∈J, IsUnit (F s).det) :
    ContinuousOn (fun s ↦ crossoverPathCoefficient τ D B (F s) (U s)) J := by
  rw [continuousOn_iff_continuous_domRestrict] at hF hU ⊢
  have hU₀ : Continuous (fun s : J ↦ (U s).val) := continuous_subtype_val.comp hU
  have hF₀ : Continuous (fun s : J ↦ (F s)⁻¹) := by
    apply continuous_iff_continuousAt.mpr
    intro s
    have h := continuousAt_matrix_inv (F s.val) (by
      rw [show (Ring.inverse : ℂ → ℂ)=Inv.inv from funext Ring.inverse_eq_inv]
      exact continuousAt_inv₀ (hI s.val s.property).ne_zero)
    have hf : ContinuousAt (fun t : J ↦ F t.val) s := hF.continuousAt
    exact h.comp (f:=fun t : J ↦ F t.val) hf
  have hP : Continuous (fun s : J ↦ crossoverPositiveTensor (F s) (U s)) := by
    apply continuous_matrix
    rintro ⟨i,j⟩ ⟨p,q⟩
    change Continuous (fun s : J ↦ F s i p*((U s).valᴴ) j q)
    exact (hF.matrix_elem i p).mul (hU₀.matrix_conjTranspose.matrix_elem j q)
  have hInv : Continuous (fun s : J ↦ crossoverInverseTensor (F s) (U s)) := by
    apply continuous_matrix
    rintro ⟨i,j⟩ ⟨p,q⟩
    change Continuous (fun s : J ↦ (F s)⁻¹ i p*(U s).val j q)
    exact (hF₀.matrix_elem i p).mul (hU₀.matrix_elem j q)
  let D₀ := crossoverTensorSource D B
  have hTop : Continuous (fun s : J ↦ D₀*crossoverInverseTensor (F s) (U s)) := continuous_const.mul hInv
  have hBottom : Continuous (fun s : J ↦ D₀ᴴ*crossoverPositiveTensor (F s) (U s)) := continuous_const.mul hP
  change Continuous (fun s : J ↦ (Real.sqrt (crossoverBrownianTime τ):ℂ) •
    Matrix.fromBlocks 0 (D₀*crossoverInverseTensor (F s) (U s))
      (D₀ᴴ*crossoverPositiveTensor (F s) (U s)) 0)
  exact (continuous_const.matrix_fromBlocks hTop hBottom continuous_const).const_smul
    ((Real.sqrt (crossoverBrownianTime τ)):ℂ)

theorem exists_crossoverPathSolves_meanNormalized (τ : ℝ) (D B : M)
    (P : ℝ → M) (U : ℝ → G) (hP : ContinuousOn P J) (hU : ContinuousOn U J)
    (hPos : ∀ s∈J, (P s).PosDef) :
    let F := crossoverMeanNormalizedFrame P
    ∃ Φ : ℝ → Matrix A A ℂ, CrossoverPathSolves τ D B F U Φ ∧
      ∀ Ψ, CrossoverPathSolves τ D B F U Ψ →
        EqOn Ψ Φ J ∧ crossoverPathDeterminant F U Ψ=crossoverPathDeterminant F U Φ := by
  intro F
  obtain ⟨hF,hPositive,_⟩ := crossoverMeanNormalizedFrame_properties P hP hPos
  have hC := continuousOn_crossoverPathCoefficient τ D B F U hF hU
    (fun s hs ↦ (Matrix.isUnit_iff_isUnit_det _).mp (hPositive s hs).isUnit)
  obtain ⟨Φ,hΦ⟩ := exists_crossoverPathSolves τ D B F U hC
  refine ⟨Φ,hΦ,fun Ψ hΨ ↦ ?_⟩
  have hEq := crossoverPathSolves_unique τ D B F U Ψ Φ hC hΨ hΦ
  exact ⟨hEq,crossoverPathDeterminant_congr F U hEq⟩

end NHBandPoisson
