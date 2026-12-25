module

public import PeriodicBands.PrincipalCoupledComparison

/-! # Exterior Schur-area energy is controlled by the actual full-array energy -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory EllipticLaw
open scoped BigOperators ENNReal Matrix.Norms.Elementwise
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000

theorem matrix_frobenius_sq_from_blocks {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ) (C : Matrix κ ι ℂ) (E : Matrix κ κ ℂ) :
    matrixFrobeniusSq (Matrix.fromBlocks A B C E) =
      matrixFrobeniusSq A + matrixFrobeniusSq B + matrixFrobeniusSq C + matrixFrobeniusSq E := by
  simp only [matrixFrobeniusSq, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Finset.sum_add_distrib]
  ring

theorem matrix_frobenius_sq_measurable {ι κ Ω : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace Ω] (A : Ω → Matrix ι κ ℂ) (hA : Measurable A) :
    Measurable (fun q => matrixFrobeniusSq (A q)) := by
  unfold matrixFrobeniusSq
  exact Finset.measurable_sum _ (fun i _ => Finset.measurable_sum _ (fun j _ => hA.eval_matrix.norm.pow_const 2))

theorem principal_outside_frobenius_budget {Ω Λ ι κ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Λ] [Fintype ι] [Fintype κ]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ] (μ : Measure Λ) [IsProbabilityMeasure μ]
    (A : Λ → Matrix ι ι ℂ) (B : Ω → Matrix ι κ ℂ) (C : Ω → Matrix κ ι ℂ) (E : Ω → Matrix κ κ ℂ)
    (hB : Measurable B) (hC : Measurable C) (hE : Measurable E)
    (o : Λ → Ω) (hO : MeasurePreserving o μ ρ)
    (hFull : Integrable (fun q => matrixFrobeniusSq (Matrix.fromBlocks (A q) (B (o q)) (C (o q)) (E (o q)))) μ)
    {M : ℝ} (hMean : (∫ q, matrixFrobeniusSq (Matrix.fromBlocks (A q) (B (o q)) (C (o q)) (E (o q))) ∂μ) ≤ M) :
    Integrable (fun q => matrixFrobeniusSq (B q)) ρ ∧
    Integrable (fun q => matrixFrobeniusSq (C q)) ρ ∧
    Integrable (fun q => matrixFrobeniusSq (E q)) ρ ∧
    (∫ q, matrixFrobeniusSq (B q) / 2 + matrixFrobeniusSq (C q) / 2 + matrixFrobeniusSq (E q) ∂ρ) ≤ M := by
  have hBMeas := matrix_frobenius_sq_measurable B hB
  have hCMeas := matrix_frobenius_sq_measurable C hC
  have hEMeas := matrix_frobenius_sq_measurable E hE
  have hDominates (q : Λ) : matrixFrobeniusSq (B (o q)) ≤ matrixFrobeniusSq (Matrix.fromBlocks (A q) (B (o q)) (C (o q)) (E (o q))) ∧
      matrixFrobeniusSq (C (o q)) ≤ matrixFrobeniusSq (Matrix.fromBlocks (A q) (B (o q)) (C (o q)) (E (o q))) ∧
      matrixFrobeniusSq (E (o q)) ≤ matrixFrobeniusSq (Matrix.fromBlocks (A q) (B (o q)) (C (o q)) (E (o q))) := by
    rw [matrix_frobenius_sq_from_blocks]
    have hA0 := matrixFrobeniusSq_nonneg (A q)
    have hB0 := matrixFrobeniusSq_nonneg (B (o q))
    have hC0 := matrixFrobeniusSq_nonneg (C (o q))
    have hE0 := matrixFrobeniusSq_nonneg (E (o q))
    constructor
    · linarith
    constructor <;> linarith
  have hBI : Integrable (fun q => matrixFrobeniusSq (B (o q))) μ :=
    hFull.mono_nonneg (hBMeas.comp hO.measurable).aestronglyMeasurable
      (ae_of_all μ (fun q => matrixFrobeniusSq_nonneg _)) (ae_of_all μ (fun q => (hDominates q).1))
  have hCI : Integrable (fun q => matrixFrobeniusSq (C (o q))) μ :=
    hFull.mono_nonneg (hCMeas.comp hO.measurable).aestronglyMeasurable
      (ae_of_all μ (fun q => matrixFrobeniusSq_nonneg _)) (ae_of_all μ (fun q => (hDominates q).2.1))
  have hEI : Integrable (fun q => matrixFrobeniusSq (E (o q))) μ :=
    hFull.mono_nonneg (hEMeas.comp hO.measurable).aestronglyMeasurable
      (ae_of_all μ (fun q => matrixFrobeniusSq_nonneg _)) (ae_of_all μ (fun q => (hDominates q).2.2))
  have hBρ := (hO.integrable_comp hBMeas.aestronglyMeasurable).mp hBI
  have hCρ := (hO.integrable_comp hCMeas.aestronglyMeasurable).mp hCI
  have hEρ := (hO.integrable_comp hEMeas.aestronglyMeasurable).mp hEI
  refine ⟨hBρ, hCρ, hEρ, ?_⟩
  let K := fun q => matrixFrobeniusSq (B q) / 2 + matrixFrobeniusSq (C q) / 2 + matrixFrobeniusSq (E q)
  have hKρ : Integrable K ρ := ((hBρ.div_const 2).add (hCρ.div_const 2)).add hEρ
  have hKμ : Integrable (fun q => K (o q)) μ := hO.integrable_comp_of_integrable hKρ
  have hBound : (∫ q, K (o q) ∂μ) ≤ (∫ q, matrixFrobeniusSq (Matrix.fromBlocks (A q) (B (o q)) (C (o q)) (E (o q))) ∂μ) := by
    apply integral_mono hKμ hFull
    intro q
    change K (o q) ≤ matrixFrobeniusSq (Matrix.fromBlocks (A q) (B (o q)) (C (o q)) (E (o q)))
    rw [matrix_frobenius_sq_from_blocks]
    dsimp only [K]
    nlinarith [matrixFrobeniusSq_nonneg (A q), matrixFrobeniusSq_nonneg (B (o q)),
      matrixFrobeniusSq_nonneg (C (o q)), matrixFrobeniusSq_nonneg (E (o q))]
  have hEq := integral_comp_measurePreserving hO hKρ.aestronglyMeasurable
  dsimp only [K] at hEq hBound
  linarith

end PeriodicBands
