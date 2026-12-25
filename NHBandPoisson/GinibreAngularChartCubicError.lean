module

public import NHBandPoisson.GinibreCyclicIncrementChart
public import NHBandPoisson.GinibreAngularCubicReplacement

/-! On the actual nonlinear cyclic chart, replacing the angles by the
linear inverse costs a sum of fourth powers of the new increments. -/

@[expose] public noncomputable section

open Matrix Set
open scoped BigOperators Matrix.Norms.Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

set_option maxHeartbeats 1400000 in
theorem exists_ginibreAngularChartCubicError (hk : 0 < k) {qMax : ℝ}
    (hMax₀ : 0 ≤ qMax) (hMax : qMax < 1) :
    ∃ s D : ℝ, 0 < s ∧ 0 < D ∧
      ∀ (l : ℕ) (q : ℝ), q ∈ Icc (0:ℝ) qMax → ∀ ζ : Fin (l+1) → M,
        (∀ i, (ζ i).IsHermitian ∧ ‖ζ i‖ ≤ s) →
        let p := (finRotate (l+1)).symm
        let β₀ := ginibreAngularIncrementWeight q
        let β₁ := 1-β₀
        let Y := ginibreCyclicLinearFilterInverse p β₀ β₁ (l+1) ζ
        ∃ ξ : Fin (l+1) → M, (∀ i, (ξ i).IsHermitian) ∧
          ginibreCyclicIncrementTransfer p β₀ β₁ ξ = ζ ∧
          |∑ i : Fin (l+1), ((ginibreAngularMixedCubic (ξ (p i)) (ξ i)).re -
            (ginibreAngularMixedCubic (Y (p i)) (Y i)).re)| ≤ D*∑ i, ‖ζ i‖^4 := by
  obtain ⟨r,s,b,C,hr,hs,hb₀,hb,hC,hChart⟩ :=
    exists_ginibreCyclicIncrementChart (k:=k) hk hMax₀ hMax
  let K := C*(1+s)
  let D := 6*(k:ℝ)*(2*(K/(1-b))^4+(C/(1-b))^2)
  have hK : 0 < K := by unfold K; positivity
  have hD : 0 < D := by unfold D; positivity
  refine ⟨s,D,hs,hD,?_⟩
  intro l q hq ζ hζ p β₀ β₁ Y
  obtain ⟨ξ,hξ,hξH,hForward,hRec,hUnique,hMem,hDiff⟩ := hChart l q hq ζ hζ
  refine ⟨ξ,hξH,hForward,?_⟩
  let v (j : Fin (l+1)) := ‖ζ j‖
  have hv (j : Fin (l+1)) : 0 ≤ v j := norm_nonneg _
  have hM₂ (i : Fin (l+1)) :
      ginibreGeometricMemory p b (fun j ↦ (v j)^2) i ≤ s*ginibreGeometricMemory p b v i := by
    unfold ginibreGeometricMemory
    rw [← tsum_mul_left]
    apply (summable_ginibreGeometricMemory p hb₀.le hb _ (fun j ↦ sq_nonneg (v j)) i).tsum_le_tsum
    · intro n
      rw [mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hb₀.le _)
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (hζ _).2 (hv _)
    · exact (summable_ginibreGeometricMemory p hb₀.le hb v hv i).mul_left s
  have hX (i : Fin (l+1)) : ‖ξ i‖ ≤ K*ginibreGeometricMemory p b v i := by
    apply (hMem i).trans
    apply mul_le_mul_of_nonneg_right _ (ginibreGeometricMemory_nonneg p hb₀.le v hv i)
    exact le_mul_of_one_le_right hC.le (by linarith)
  have hY (i : Fin (l+1)) : ‖Y i‖ ≤ K*ginibreGeometricMemory p b v i := by
    calc
      _ ≤ ‖Y i-ξ i‖+‖ξ i‖ := norm_le_norm_sub_add _ _
      _ ≤ C*(s*ginibreGeometricMemory p b v i)+C*ginibreGeometricMemory p b v i := by
        rw [norm_sub_rev]
        exact add_le_add ((hDiff i).trans (mul_le_mul_of_nonneg_left (hM₂ i) hC.le)) (hMem i)
      _ = _ := by unfold K; ring
  exact abs_sum_ginibreAngularMixedCubic_replace_of_memory_le p ξ Y hb₀.le hb hK.le hC.le
    v hv hX hY hDiff

end NHBandPoisson
