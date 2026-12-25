module

public import NHBandPoisson.RevisedCoreSignTail
public import NHBandPoisson.RevisedCoreLower

/-! A lower probability bound for the entries of the inverse of the
completion, summed over both possible source ends. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

variable {W : ℕ}
local notation "R" => Site W 2
local notation "M" => BandMatrix W 2

theorem revisedCore_block_tail (hW : 0 < W) (μ : Measure M) [IsFiniteMeasure μ]
    (h : RevisedCoreEndRotations μ) (j : R) (b : Fin 2) (i : Fin W) :
    μ.real {Y | W/2 ≤ ∑ k : Fin W, ‖Y j (b,k)‖^2} ≤
      12 * μ.real {Y | 1/4 ≤ ‖Y j (b,i)‖^2} := by
  choose U hU using (fun σ ↦ revisedCore_flat_unitary hW σ i)
  let D (σ : Fin W → Bool) : M := diagonalBlockMatrix (fun _ ↦ (U σ).val)
  let S := {Y : M | 1/4 ≤ ‖Y j (b,i)‖^2}
  have hs : MeasurableSet S := measurableSet_le measurable_const
    ((measurable_id.eval_matrix (i:=j) (j:=(b,i))).norm.pow_const 2)
  refine revisedCore_sign_tail μ (fun k (Y : M) ↦ Y j (b,k))
    (by positivity : 0 < (W:ℝ)/2) _ (fun σ ↦ (fun Y ↦ Y*D σ) ⁻¹' S)
    (measurableSet_le measurable_const (Finset.measurable_fun_sum _ (fun k _ ↦
      (measurable_id.eval_matrix (i:=j) (j:=(b,k))).norm.pow_const 2)))
    (fun σ ↦ (h (U σ)).measurable hs) (fun _ hy ↦ hy) ?_ ?_
  · intro Y σ hy
    have he : ∑ k : Fin W, revisedCoreSign σ k • Y j (b,k) =
        (Real.sqrt W:ℂ) * (Y*D σ) j (b,i) := by
      change _ = (Real.sqrt W:ℂ) * extractBlock (Y*D σ) j.1 b j.2 i
      rw [extractBlock_mul_diagonalBlockMatrix,Matrix.mul_apply,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      change revisedCoreSign σ k * Y j (b,k) =
        (Real.sqrt W:ℂ) * (Y j (b,k) * (U σ).val k i)
      rw [← hU σ]
      ring
    rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,
      Real.sq_sqrt (Nat.cast_nonneg _)] at hy
    change 1/4 ≤ ‖(Y*D σ) j (b,i)‖^2
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < W)
    linarith
  · intro σ
    exact le_of_eq (congrArg ENNReal.toReal
      ((h (U σ)).measure_preimage hs.nullMeasurableSet))

theorem revisedCore_row_tail (hW : 0 < W) (μ : Measure M) [IsFiniteMeasure μ]
    (h : RevisedCoreEndRotations μ) (j : R) :
    (W:ℝ) * μ.real {Y | W ≤ ∑ i, ‖Y j i‖^2} ≤
      12 * ∑ i, μ.real {Y | 1/4 ≤ ‖Y j i‖^2} := by
  let S (b : Fin 2) := {Y : M | W/2 ≤ ∑ k : Fin W, ‖Y j (b,k)‖^2}
  have hs : {Y : M | W ≤ ∑ i, ‖Y j i‖^2} ⊆ S 0 ∪ S 1 := by
    intro Y
    simp only [S,mem_union,mem_ofPred_eq,Fintype.sum_prod_type,Fin.sum_univ_two]
    intro h₀
    by_contra! h₁
    linarith
  refine (mul_le_mul_of_nonneg_left
    ((measureReal_mono hs).trans (measureReal_union_le _ _)) (Nat.cast_nonneg W)).trans ?_
  have hb (b : Fin 2) : (W:ℝ) * μ.real (S b) ≤
      12 * ∑ i, μ.real {Y | 1/4 ≤ ‖Y j (b,i)‖^2} := by
    have hh := Finset.sum_le_sum (s:=Finset.univ)
      (fun i _ ↦ revisedCore_block_tail hW μ h j b i)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum] at hh
    exact hh
  rw [Fintype.sum_prod_type,Fin.sum_univ_two,mul_add,mul_add]
  exact add_le_add (hb 0) (hb 1)

end NHBandPoisson
