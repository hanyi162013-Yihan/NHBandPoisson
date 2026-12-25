module

public import NHBandPoisson.CrossoverSourcePositivePathAverage

/-! The three cyclic tangent products in the positive source cross
term have an asymptotically scalar sum on the actual quadratic reference. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator Topology ENNReal

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "U[" k "," l "]" => (GinibreHermitianComponent k → RingIncrements (l+1))

def crossoverSourcePositiveRingScalar (k l : ℕ) (q : ℝ) : ℂ :=
  let w := crossoverScalarARWeight q (l+1)
  (k : ℂ) * ((crossoverScalarFilterVariance (l+1) w : ℂ) +
    2 * (crossoverScalarFilterAdjacentCovariance (l+1) w : ℂ))

def crossoverSourcePositiveTangentRingCentered {k l : ℕ} (q W : ℝ) (u : U[k+1,l]) : M[k+1] :=
  let e := finRotate (l+1)
  let H (i : Fin (l+1)) := (ginibreFrameActualTangentPrefix u i).val
  let Y := crossoverSourcePositiveStandardized W (ginibreFrameQuadraticReadout u)
  ∑ i, H i * ((l+1 : ℝ)⁻¹ • (Y i*(Y i+Y (e i)+Y (e.symm i)) -
    crossoverSourcePositiveRingScalar (k+1) l q • (1 : M[k+1]))) * (H i)⁻¹

set_option maxHeartbeats 6300000 in
theorem tendsto_measureReal_crossoverSourcePositive_tangentRingCentered_gt
    (q : ℕ → ℝ) {q₀ δ τ : ℝ} (hq₀ : 0 ≤ q₀)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1 - δ)
    (hQL : Tendsto q atTop (𝓝 q₀)) (l : ℕ → ℕ) (hL : Tendsto l atTop atTop)
    (W : ℕ → ℝ) (hW : ∀ n, 0 < W n) (hWide : Tendsto W atTop atTop) (hτ : 0 < τ)
    (hRatio : Tendsto (fun n ↦ (l n + 1 : ℝ) / W n) atTop (𝓝 τ))
    (k : ℕ) (hFin : ∀ n, ginibreFrameQuadraticTangentMeasure k (l n) (q n) (W n) univ < ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    let μ (n : ℕ) := ((crossoverQuadraticFrameArrayMeasure k (l n) (q n) (W n) (hFin n)).normalize :
      Measure U[k+1,l n])
    Tendsto (fun n ↦ (μ n).real {u | ε < ‖crossoverSourcePositiveTangentRingCentered (q n) (W n) u‖})
      atTop (𝓝 0) := by
  intro μ
  let e (n : ℕ) := finRotate (l n+1)
  let H (n : ℕ) (u : U[k+1,l n]) (i : Fin (l n+1)) := (ginibreFrameActualTangentPrefix u i).val
  let y (n : ℕ) (u : U[k+1,l n]) := crossoverSourcePositiveStandardized (W n) (ginibreFrameQuadraticReadout u)
  let Z (n : ℕ) (r s : Fin 2) (u : U[k+1,l n]) (i : Fin (l n+1)) :=
    (l n+1 : ℝ)⁻¹ • crossoverSourcePositiveLocalProduct (q n) r s (y n u) i
  let A (n : ℕ) (u : U[k+1,l n]) := ∑ i, H n u i * Z n 0 0 u i * (H n u i)⁻¹
  let B (n : ℕ) (u : U[k+1,l n]) := ∑ i, H n u i * Z n 0 1 u i * (H n u i)⁻¹
  let C (n : ℕ) (u : U[k+1,l n]) := ∑ i, H n u ((e n).symm i) * Z n 1 0 u i * (H n u ((e n).symm i))⁻¹
  let μ₀ (n : ℕ) := (crossoverQuadraticFrameArrayMeasure k (l n) (q n) (W n) (hFin n)).normalize
  let : ∀ n, IsProbabilityMeasure (μ n) := fun n ↦ inferInstanceAs (IsProbabilityMeasure (μ₀ n : Measure U[k+1,l n]))
  have hε' : 0 < ε/3 := by positivity
  have hA : Tendsto (fun n ↦ (μ n).real {u | ε/3 < ‖A n u‖}) atTop (𝓝 0) :=
    tendsto_measureReal_crossoverSourcePositive_prefixAverage_gt q hq₀ hδ hδ' hq hBulk hQL l hL
      W hW hWide hτ hRatio k hFin 0 0 hε'
  have hB : Tendsto (fun n ↦ (μ n).real {u | ε/3 < ‖B n u‖}) atTop (𝓝 0) :=
    tendsto_measureReal_crossoverSourcePositive_prefixAverage_gt q hq₀ hδ hδ' hq hBulk hQL l hL
      W hW hWide hτ hRatio k hFin 0 1 hε'
  have hC : Tendsto (fun n ↦ (μ n).real {u | ε/3 < ‖C n u‖}) atTop (𝓝 0) :=
    tendsto_measureReal_crossoverSourcePositive_markedPrefixAverage_gt q hq₀ hδ hδ' hq hBulk hQL l hL
      W hW hWide hτ hRatio k hFin (fun n i ↦ (e n).symm i) 1 0 hε'
  have hEq (n : ℕ) (u : U[k+1,l n]) : crossoverSourcePositiveTangentRingCentered (q n) (W n) u =
      A n u+B n u+C n u := by
    unfold C
    rw [← Equiv.sum_comp (e n) (fun i ↦ H n u ((e n).symm i) * Z n 1 0 u i * (H n u ((e n).symm i))⁻¹)]
    unfold A B
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Equiv.symm_apply_apply,← Matrix.add_mul,← Matrix.mul_add,← smul_add, Z,
      crossoverSourcePositiveLocalProduct,crossoverAdjacentCovarianceMatrix,Fin.val_zero,Fin.val_one,
      pow_zero,pow_one,Equiv.Perm.one_apply,zero_ne_one,one_ne_zero,ite_true,ite_false,e]
    congr 3
    rw [show (crossoverSourcePositiveRingScalar (k+1) (l n) (q n)) =
      (crossoverScalarFilterVariance (l n+1) (crossoverScalarARWeight (q n) (l n+1)) : ℂ) * (k+1 : ℕ) +
      (crossoverScalarFilterAdjacentCovariance (l n+1) (crossoverScalarARWeight (q n) (l n+1)) : ℂ) * (k+1 : ℕ) +
      (crossoverScalarFilterAdjacentCovariance (l n+1) (crossoverScalarARWeight (q n) (l n+1)) : ℂ) * (k+1 : ℕ) by
        unfold crossoverSourcePositiveRingScalar; ring]
    simp only [Matrix.mul_add, add_smul]
    abel
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) (.of_forall fun n ↦ ?_) (by
    simpa only [zero_add] using (hA.add hB).add hC)
  let E : Set U[k+1,l n] := {u | ε/3 < ‖A n u‖}
  let F : Set U[k+1,l n] := {u | ε/3 < ‖B n u‖}
  let G : Set U[k+1,l n] := {u | ε/3 < ‖C n u‖}
  calc
    _ ≤ (μ n).real ((E ∪ F) ∪ G) := by
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro u hu
      by_contra hb
      have h₁ : ‖A n u‖ ≤ ε/3 := le_of_not_gt fun h ↦ hb (Or.inl (Or.inl h))
      have h₂ : ‖B n u‖ ≤ ε/3 := le_of_not_gt fun h ↦ hb (Or.inl (Or.inr h))
      have h₃ : ‖C n u‖ ≤ ε/3 := le_of_not_gt fun h ↦ hb (Or.inr h)
      have ht := (norm_add_le (A n u+B n u) (C n u)).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃)
      change ε < ‖crossoverSourcePositiveTangentRingCentered (q n) (W n) u‖ at hu
      rw [hEq] at hu
      linarith only [ht,hu]
    _ ≤ (μ n).real E + (μ n).real F + (μ n).real G :=
      (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)

end NHBandPoisson
