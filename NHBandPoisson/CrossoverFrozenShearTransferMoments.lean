module

public import NHBandPoisson.CrossoverFrozenShearTransferTube
public import NHBandPoisson.GinibreFrameQuadraticTransferTail

/-! Uniform exponential moments of the frozen tube control follow
from the transfer bounds for the independent lower frame and diagonal. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

variable {k n : ℕ}
local notation "X[" k "," n "]" => Fin n → HermitianMatrixCoordinates k

def crossoverFrozenShearTransferHeight (p : X[k,n] × (Fin n → ℝ)) : ℝ :=
  ginibreScalarDiagonalIntervalSupport 1 p.2 / 2 + ginibreFrameClosedDisjointTransferLog 1 p.1

theorem measurable_crossoverFrozenShearTransferHeight :
    Measurable (crossoverFrozenShearTransferHeight (k := k) (n := n)) :=
  (((measurable_ginibreScalarDiagonalIntervalSupport 1).comp measurable_snd).div_const _).add
    ((measurable_ginibreFrameClosedDisjointTransferLog 1).comp measurable_fst)

theorem crossoverFrozenShearTransferHeight_nonneg (p : X[k,n] × (Fin n → ℝ)) :
    0 ≤ crossoverFrozenShearTransferHeight p := by
  have ha : 0 ≤ ginibreScalarDiagonalIntervalSupport 1 p.2 := by
    simpa only [ginibreScalarDiagonalIntervalSupport, Finset.sum_empty] using
      sum_abs_ginibreScalarCutIntervalSum_le_support
        (ginibreScalarDiagonalSiteReadout p.2) ∅ 1 (by simp) (by simp) (by simp)
  exact add_nonneg (div_nonneg ha (by norm_num)) (ginibreFrameClosedDisjointTransferLog_nonneg 1 p.1)

theorem exists_lintegral_exp_crossoverFrozenShearTransferHeight_le
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (k : ℕ) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ {n : ℕ} {q W : ℝ} (hq : 0 ≤ q) (hBulk : q ≤ 1 - δ) (hW : 0 < W) {t : ℝ}, 0 ≤ t →
        let hK := (ginibreCyclicComplexRowCovariance_bounds hq hδ hBulk hW n).1
        let μ := ginibreFrameHierarchicalLaw n q W hK k
        let ν := ginibreScalarTangentFreeLaw n q W
        let v := (n + 1 : ℝ) / W
        (∫⁻ p, ENNReal.ofReal (Real.exp (t * crossoverFrozenShearTransferHeight p)) ∂μ.prod ν) ≤
          ENNReal.ofReal (Real.exp (A * t * Real.sqrt v + B * t ^ 2 * v)) := by
  obtain ⟨A, B, hA, hB, hTransfer⟩ := exists_lintegral_exp_ginibreFrameHierarchicalTransfer_le hδ hδ' k
  obtain ⟨C, hC, D, hD, hDiagonal⟩ := exists_integral_exp_ginibreScalarDiagonalIntervalSupport_le hδ hδ'
  refine ⟨A + C / 2, B + D / 4, by positivity, by positivity, ?_⟩
  intro n q W hq hBulk hW t ht hK μ ν v
  let f (x : X[k,n]) := ENNReal.ofReal (Real.exp (t * ginibreFrameClosedDisjointTransferLog 1 x))
  let g (a : Fin n → ℝ) := ENNReal.ofReal (Real.exp ((t / 2) * ginibreScalarDiagonalIntervalSupport 1 a))
  have hf : Measurable f := (Real.measurable_exp.comp
    ((measurable_ginibreFrameClosedDisjointTransferLog 1).const_mul t)).ennreal_ofReal
  have hg : Measurable g := (Real.measurable_exp.comp
    ((measurable_ginibreScalarDiagonalIntervalSupport 1).const_mul (t / 2))).ennreal_ofReal
  have hfB : (∫⁻ x, f x ∂μ) ≤ ENNReal.ofReal (Real.exp (A * t * Real.sqrt v + B * t ^ 2 * v)) := by
    simpa only [Nat.cast_one, one_mul, mul_one] using hTransfer hq hBulk hW 1 ht
  obtain ⟨hgI, hgRaw⟩ := hDiagonal n hq hBulk hW 1 (show 0 ≤ t / 2 from by positivity)
  have hgB : (∫⁻ a, g a ∂ν) ≤
      ENNReal.ofReal (Real.exp (C * (t / 2) * Real.sqrt v + D * (t / 2) ^ 2 * v)) := by
    unfold g
    rw [← ofReal_integral_eq_lintegral_ofReal hgI (ae_of_all _ fun _ ↦ Real.exp_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    simpa only [Nat.cast_one, mul_one] using hgRaw
  have hFactor (p : X[k,n] × (Fin n → ℝ)) :
      ENNReal.ofReal (Real.exp (t * crossoverFrozenShearTransferHeight p)) = f p.1 * g p.2 := by
    unfold f g crossoverFrozenShearTransferHeight
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 2
    ring
  simp only [hFactor]
  rw [lintegral_prod_mul hf.aemeasurable hg.aemeasurable]
  refine (mul_le_mul' hfB hgB).trans_eq ?_
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  congr 2
  ring

theorem exists_crossoverFrozenShearTransferHeight_tail
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (k : ℕ) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ {n : ℕ} {q W : ℝ} (hq : 0 ≤ q) (hBulk : q ≤ 1 - δ) (hW : 0 < W) {s : ℝ}, 0 ≤ s →
        let hK := (ginibreCyclicComplexRowCovariance_bounds hq hδ hBulk hW n).1
        let μ := ginibreFrameHierarchicalLaw n q W hK k
        let ν := ginibreScalarTangentFreeLaw n q W
        let v := (n + 1 : ℝ) / W
        (μ.prod ν) {p | A * Real.sqrt v + s ≤ crossoverFrozenShearTransferHeight p} ≤
          ENNReal.ofReal (Real.exp (-(s ^ 2 / (4 * (B * v))))) := by
  obtain ⟨A, B, hA, hB, hM⟩ := exists_lintegral_exp_crossoverFrozenShearTransferHeight_le hδ hδ' k
  refine ⟨A, B, hA, hB, ?_⟩
  intro n q W hq hBulk hW s hs hK μ ν v
  refine (ginibreMeasure_ge_of_exp_bound (μ.prod ν) measurable_crossoverFrozenShearTransferHeight
    (C := 1) (a := A * Real.sqrt v) (b := B * v) (by dsimp [v]; positivity) ?_ hs).trans_eq (one_mul _)
  intro t ht
  rw [one_mul]
  refine (hM hq hBulk hW ht).trans_eq ?_
  congr 2
  ring

end NHBandPoisson
