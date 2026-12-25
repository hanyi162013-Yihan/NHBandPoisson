module

public import NHBandPoisson.GinibreAngularFilterUniform
public import NHBandPoisson.GinibreCyclicContraction
public import NHBandPoisson.GinibreIncrementRecursionControl

/-! The inverse change of increments on a fixed cyclic angular chart. -/

@[expose] public noncomputable section

open Function Matrix
open scoped BigOperators Matrix.Norms.Operator NNReal

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

private theorem isClosed_ginibreHermitian_operator :
    letI : TopologicalSpace M :=
      Matrix.linftyOpNormedAddCommGroup.toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    IsClosed {X : M | X.IsHermitian} :=
  isClosed_eq ginibreMatrixConjTranspose_lipschitz.continuous continuous_id

theorem exists_ginibreCyclicIncrementInverse {qMax : ℝ} (hqMax₀ : 0 ≤ qMax) (hqMax₁ : qMax < 1) :
    ∃ r s : ℝ, ∃ η : ℝ≥0, 0 < r ∧ 0 < s ∧ η < 1 ∧
      ∀ (l : ℕ) (q : ℝ), 0≤q → q≤qMax → ∀ ζ : Fin (l+1) → M,
        (∀ j, (ζ j).IsHermitian ∧ ‖ζ j‖≤s) →
        let β₀ := ginibreAngularIncrementWeight q
        let β₁ := 1-β₀
        let prev := (finRotate (l+1)).symm
        ∃ ξ : Fin (l+1) → M, ‖ξ‖≤r ∧ (∀ j, (ξ j).IsHermitian) ∧
          (∀ j, ξ j = ginibreIncrementRecursionStep β₀ β₁ (ξ (prev j)) (ζ j)) ∧
          (∀ ψ : Fin (l+1) → M, ‖ψ‖≤r → (∀ j, (ψ j).IsHermitian) →
            (∀ j, ψ j = ginibreIncrementRecursionStep β₀ β₁ (ψ (prev j)) (ζ j)) → ψ=ξ) ∧
          (∀ j, ginibreMatrixExponential (Complex.I • (β₀ • ξ (prev j))) *
              ginibreMatrixExponential (Complex.I • (β₁ • ξ j)) =
            ginibreMatrixExponential (Complex.I • ζ j)) ∧
          (∀ j, ‖ξ j‖ ≤ (∑ m ∈ Finset.range (l+1), (η:ℝ)^m*(2*‖ζ (prev^[m] j)‖)) /
            (1-(η:ℝ)^(l+1))) := by
  obtain ⟨ρ,⟨hρ₀,hρ₁⟩,hρ⟩ := exists_ginibreAngularIncrementWeight_uniform_ratio hqMax₀ hqMax₁
  obtain ⟨r,s,η,hr,hs,hη,hControl⟩ :=
    exists_ginibreIncrementRecursion_control (k:=k) hρ₀ hρ₁
  refine ⟨r,s,η,hr,hs,hη,fun l q hq₀ hq₁ ζ hζ ↦ ?_⟩
  dsimp only
  let β₀ := ginibreAngularIncrementWeight q
  let β₁ := 1-β₀
  let prev : Fin (l+1) → Fin (l+1) := (finRotate (l+1)).symm
  have hβ₁ : 1/2 ≤ β₁ := by
    have hβ₀ := (ginibreAngularIncrementWeight_contracts q hq₀ (hq₁.trans_lt hqMax₁)).1
    dsimp only [β₁,β₀]
    linarith
  obtain ⟨hMap,hLip,hHerm,hZero,hExp⟩ := hControl β₀ β₁ (by dsimp [β₁]; ring) hβ₁ (hρ q ⟨hq₀,hq₁⟩)
  obtain ⟨ξ,⟨hξ,hξH,hRec⟩,hUnique⟩ := existsUnique_ginibreCyclicRecursion prev
    (ginibreIncrementRecursionStep β₀ β₁) ζ {X : M | X.IsHermitian}
    isClosed_ginibreHermitian_operator isHermitian_zero hr.le hη hζ hHerm hMap hLip
  refine ⟨ξ,hξ,hξH,hRec,fun ψ hψ hψH hψR ↦ hUnique ψ ⟨hψ,hψH,hψR⟩,?_,?_⟩
  · intro j
    have h := hExp (ξ (prev j)) (ζ j) ((norm_le_pi_norm ξ _).trans hξ) (hζ j).2
    rw [← hRec j] at h
    change ginibreMatrixExponential (Complex.I • (β₀ • ξ (prev j))) *
      ginibreMatrixExponential (Complex.I • (β₁ • ξ j)) = _
    rw [h,← mul_assoc]
    have hc := (((Commute.refl (ξ (prev j))).smul_left β₀).smul_right (-β₀)).smul_left Complex.I
    rw [← ginibreMatrixExponential_add_of_commute (hc.smul_right Complex.I),← smul_add,
      ← add_smul,add_neg_cancel,zero_smul,smul_zero,ginibreMatrixExponential,NormedSpace.exp_zero,one_mul]
  · have hStep (j : Fin (l+1)) : ‖ξ j‖ ≤ (η:ℝ)*‖ξ (prev j)‖+2*‖ζ j‖ := by
      let T := ginibreIncrementRecursionStep (k:=k) β₀ β₁
      have hL := hLip (ξ (prev j)) 0 (ζ j) ((norm_le_pi_norm ξ _).trans hξ)
        (by simpa using hr.le) (hζ j).2
      have hI : β₁⁻¹ ≤ 2 := by
        rw [← one_div]
        exact (div_le_iff₀ (by linarith : 0 < β₁)).mpr (by linarith)
      calc
        ‖ξ j‖ = ‖T (ξ (prev j)) (ζ j)‖ := congrArg norm (hRec j)
        _ ≤ ‖T (ξ (prev j)) (ζ j)-T 0 (ζ j)‖+‖T 0 (ζ j)‖ := norm_le_norm_sub_add _ _
        _ ≤ (η:ℝ)*‖ξ (prev j)‖+2*‖ζ j‖ := by
          refine add_le_add (by simpa only [sub_zero] using hL) ?_
          change ‖ginibreIncrementRecursionStep β₀ β₁ 0 (ζ j)‖ ≤ 2*‖ζ j‖
          rw [hZero _ (hζ j).2,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ β₁⁻¹)]
          exact mul_le_mul_of_nonneg_right hI (norm_nonneg _)
    intro j
    exact ginibreCyclicRecursion_geometric_le prev (fun j ↦ ‖ξ j‖) (fun j ↦ 2*‖ζ j‖)
      η.coe_nonneg (by exact hη) hStep (Nat.succ_ne_zero l) (ginibreFinRotateSymm_iterate_cycle l j)

end NHBandPoisson
