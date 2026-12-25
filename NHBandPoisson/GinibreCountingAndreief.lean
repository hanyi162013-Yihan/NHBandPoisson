module

public import NHBandPoisson.GinibreAlternatingKernelComposition
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Counting-measure Andréief converts the absolutely convergent
alternating lattice sum into a determinant of one-variable sums. -/

@[expose] public noncomputable section

open MeasureTheory Matrix
open scoped BigOperators

namespace NHBandPoisson

variable {A : Type*} [Countable A] [MeasurableSpace A] [MeasurableSingletonClass A]

theorem ginibreCount_pi_eq_count (k : ℕ) :
    (Measure.pi fun _ : Fin k ↦ (Measure.count : Measure A)) =
      (Measure.count : Measure (Fin k → A)) := by
  apply Measure.ext_of_singleton
  intro a
  rw [Measure.pi_singleton]
  simp

variable {k : ℕ}
local notation "F" => Fin k
local notation "P" => Equiv.Perm F
local notation "C" => (Measure.count : Measure A)

theorem ginibreCountingAndreief (f g : F → A → ℂ)
    (hf : ∀ i j, Summable (fun x ↦ ‖f i x*g j x‖)) :
    Summable (fun a : F → A ↦ ‖(Matrix.of fun i j ↦ f j (a i)).det *
      (Matrix.of fun i j ↦ g j (a i)).det‖) ∧
    (∑' a : F → A, (Matrix.of fun i j ↦ f j (a i)).det *
      (Matrix.of fun i j ↦ g j (a i)).det) =
        (k.factorial:ℂ)*(Matrix.of fun i j ↦ ∑' x, f i x*g j x).det := by
  classical
  let μ := Measure.pi fun _ : F ↦ C
  let B (y : F → A) := (Matrix.of fun i j ↦ f j (y i)).det*(Matrix.of fun i j ↦ g j (y i)).det
  have hfg (i j : F) : Integrable (fun x ↦ f i x*g j x) C := integrable_count_iff.mpr (hf i j)
  let sign (p : P) : ℂ := (↑(Equiv.Perm.sign p : ℤˣ) : ℤ)
  let T (p q : P) (y : F → A) : ℂ := (sign p*sign q) * ∏ i, f (p i) (y i)*g (q i) (y i)
  have hB (y : F → A) : B y = ∑ p, ∑ q, T p q y := by
    unfold B
    rw [← Matrix.det_transpose (Matrix.of fun i j ↦ f j (y i)),
      ← Matrix.det_transpose (Matrix.of fun i j ↦ g j (y i))]
    simp only [Matrix.det_apply',Matrix.transpose_apply,Matrix.of_apply]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum,T,Finset.prod_mul_distrib]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    unfold sign
    ac_rfl
  have hT (p q : P) : Integrable (T p q) μ :=
    (Integrable.fin_nat_prod (f := fun i x ↦ f (p i) x*g (q i) x)
      (μ := fun _ : F ↦ C) fun i ↦ hfg (p i) (q i)).const_mul _
  have hInt : Integrable B μ := by
    rw [funext hB]
    exact integrable_finsetSum _ (fun p _ ↦ integrable_finsetSum _ (fun q _ ↦ hT p q))
  have hCount : μ = (Measure.count : Measure (F → A)) := ginibreCount_pi_eq_count k
  have hSum : Summable fun a : F → A ↦ ‖B a‖ := integrable_count_iff.mp (hCount ▸ hInt)
  have hIntegral : (∫ y, B y ∂μ) = ∑' y, B y := by
    rw [hCount, integral_countable (hCount ▸ hInt)]
    simp [measureReal_def]
  refine ⟨hSum, ?_⟩
  change (∑' y, B y) = _
  rw [← hIntegral]
  have hAnd := integral_ginibreAlternatingKernel_comp C f g hfg
  simp_rw [integral_countable (hfg _ _), measureReal_def, Measure.count_singleton, ENNReal.toReal_one,
    one_smul] at hAnd
  exact hAnd

end NHBandPoisson
