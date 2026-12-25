module

public import PeriodicBands.ComplexProjectionGeometry
public import PeriodicBands.ExponentialSelectorRetention

/-! # Complex column selection and exponential Hilbert--Schmidt mass retention -/

@[expose] public section
noncomputable section
open MeasureTheory Matrix
open scoped BigOperators Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

def complexSelectedColumns {κ ι : Type*} (T : Matrix κ ι ℂ) (σ : ι → Bool) : Matrix κ ι ℂ :=
  fun i j => if σ j then T i j else 0

def complexColumnEnergy {κ ι : Type*} [Fintype κ] (T : Matrix κ ι ℂ) (j : ι) : ℝ :=
  ∑ i, ‖T i j‖ ^ 2

theorem complexSelectedColumns_eq_mul_diagonal {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Matrix κ ι ℂ) (σ : ι → Bool) :
    complexSelectedColumns T σ = T * Matrix.diagonal (fun j => if σ j then (1 : ℂ) else 0) := by
  ext i j
  rw [Matrix.mul_diagonal]
  cases h : σ j <;> simp [complexSelectedColumns, h]

theorem complexSelectedColumns_norm_le_one {κ ι : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] (T : Matrix κ ι ℂ) (hT : ‖T‖ ≤ 1) (σ : ι → Bool) :
    ‖complexSelectedColumns T σ‖ ≤ 1 := by
  have hDiag : ‖(Matrix.diagonal (fun j => if σ j then (1 : ℂ) else 0) : Matrix ι ι ℂ)‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro j
    cases σ j <;> simp
  rw [complexSelectedColumns_eq_mul_diagonal]
  calc
    _ ≤ ‖T‖ * ‖Matrix.diagonal (fun j => if σ j then (1 : ℂ) else 0)‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ 1 * 1 := mul_le_mul hT hDiag (norm_nonneg _) zero_le_one
    _ = 1 := by norm_num

theorem complexColumnEnergy_bounds {κ ι : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] (T : Matrix κ ι ℂ) (hT : ‖T‖ ≤ 1) (j : ι) :
    complexColumnEnergy T j ∈ Set.Icc 0 1 := by
  refine ⟨Finset.sum_nonneg (fun i _ => sq_nonneg _), ?_⟩
  have h := complex_contraction_image_energy_le T hT (Pi.single j 1)
  have hSingle (i : ι) : ‖(Pi.single j (1 : ℂ) : ι → ℂ) i‖ ^ 2 = if i = j then 1 else 0 := by
    by_cases hij : i = j
    · subst i; simp
    · simp [Pi.single_apply, hij]
  have hTotal : (∑ i, ‖(Pi.single j (1 : ℂ) : ι → ℂ) i‖ ^ 2) = 1 := by
    simp only [hSingle]
    simp
  simpa only [complexColumnEnergy, Matrix.mulVec_single_one, Matrix.col_apply, hTotal] using h

theorem complexSelectedColumns_energy {κ ι : Type*} [Fintype κ] [Fintype ι]
    (T : Matrix κ ι ℂ) (σ : ι → Bool) :
    (∑ i, ∑ j, ‖complexSelectedColumns T σ i j‖ ^ 2) =
      EllipticLaw.sampledMass (complexColumnEnergy T) σ := by
  rw [Finset.sum_comm]
  simp only [EllipticLaw.sampledMass, complexColumnEnergy, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  cases h : σ j <;> simp [complexSelectedColumns, EllipticLaw.bernoulliBit, h]

theorem original_selector_retains_complex_column_energy {κ ι : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] (T : Matrix κ ι ℂ) (hT : ‖T‖ ≤ 1) (p : unitInterval) :
    (EllipticLaw.subsetSamplingMeasure p).real
      {σ : ι → Bool | (∑ i, ∑ j, ‖complexSelectedColumns T σ i j‖ ^ 2) ≤
        (p : ℝ) * (∑ i, ∑ j, ‖T i j‖ ^ 2) / 2} ≤
      Real.exp (-((p : ℝ) ^ 2 / 2) * ∑ i, ∑ j, ‖T i j‖ ^ 2) := by
  have h := independent_selector_weighted_exponential_retention p (complexColumnEnergy T)
    (by norm_num : (0 : ℝ) < 1) (complexColumnEnergy_bounds T hT)
  have hTotal : (∑ j, complexColumnEnergy T j) = ∑ i, ∑ j, ‖T i j‖ ^ 2 := by
    exact Finset.sum_comm
  simpa only [← complexSelectedColumns_energy, hTotal, mul_one] using h

end PeriodicBands
