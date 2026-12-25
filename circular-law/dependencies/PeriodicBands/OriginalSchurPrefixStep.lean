module

public import PeriodicBands.ConditionalInverseNorm
public import PeriodicBands.MatrixInverseMeasurability
public import PeriodicBands.SchurInverseNormBounds

/-! # One original-law Schur-prefix probability step

The fresh lower diagonal square is independent of arbitrary outside data,
which may include all earlier diagonal squares. Prefix failures and the
off-block polynomial cutoff are charged once. This is the induction step,
with explicit inverse-norm exponent, rather than the complete block theorem.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000

def SchurPrefixBadEvent {Ω ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (A : Ω → Matrix ι ι ℂ) (B : Ω → Matrix ι κ ℂ)
    (C : Ω → Matrix κ ι ℂ) (D : Ω → Matrix κ κ ℂ) (M : ℝ) (a : ℕ) : Set Ω :=
  {ω | ¬IsUnit (A ω) ∨ M ^ a < ‖(A ω)⁻¹‖ ∨ M ^ a < ‖B ω‖ ∨
    M ^ a < ‖C ω‖ ∨ M ^ a < ‖D ω‖}

theorem schurPrefixBadEvent_measurableSet {Ω ι κ : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Ω → Matrix ι ι ℂ) (B : Ω → Matrix ι κ ℂ)
    (C : Ω → Matrix κ ι ℂ) (D : Ω → Matrix κ κ ℂ)
    (hA : Measurable A) (hB : Measurable B) (hC : Measurable C) (hD : Measurable D)
    (M : ℝ) (a : ℕ) : MeasurableSet (SchurPrefixBadEvent A B C D M a) := by
  have hUnit : MeasurableSet {ω | ¬IsUnit (A ω)} := (hA matrix_isUnit_measurableSet).compl
  have hInv : Measurable (fun ω => ‖(A ω)⁻¹‖) := (matrix_actual_inverse_measurable.comp hA).norm
  exact hUnit.union ((measurableSet_lt measurable_const hInv).union
    ((measurableSet_lt measurable_const hB.norm).union
      ((measurableSet_lt measurable_const hC.norm).union (measurableSet_lt measurable_const hD.norm))))

theorem finite_family_original_schur_prefix_step
    {F : Type*} [Fintype F] [Nonempty F]
    (laws : F → RealEntryLaw) {ell L : ℝ} (hell : 0 < ell) (hL : 0 < L) (a : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      ∀ tags : Fin (n + 1) → Fin (n + 1) → F,
      ∀ θ : Fin (n + 1) → Fin (n + 1) → ℝ, (∀ i j, θ i j ∈ Set.Icc ell L) →
      ∀ (Ω : Type*) [MeasurableSpace Ω] (ι : Type*) [Fintype ι] [DecidableEq ι],
      ∀ μ : Measure Ω, ∀ _hμ : IsProbabilityMeasure μ,
      ∀ A : Ω → Matrix ι ι ℂ, ∀ B : Ω → Matrix ι (Fin (n + 1)) ℂ,
      ∀ C : Ω → Matrix (Fin (n + 1)) ι ℂ,
      ∀ D : Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
      Measurable A → Measurable B → Measurable C → Measurable D →
      (μ.prod (Measure.pi (fun i : Fin (n + 1) => Measure.pi (fun j => (laws (tags i j)).law)))).real
        {z | ¬IsUnit (Matrix.fromBlocks (A z.1) (B z.1) (C z.1)
              (originalRectangularNoise θ z.2 + D z.1)) ∨
          ((n + 1 : ℕ) : ℝ) ^ (30 * a + 53) <
            ‖(Matrix.fromBlocks (A z.1) (B z.1) (C z.1)
              (originalRectangularNoise θ z.2 + D z.1))⁻¹‖} ≤
        min 1 (μ.real (SchurPrefixBadEvent A B C D ((n + 1 : ℕ) : ℝ) a) +
          K * (1 + Real.log ((n + 1 : ℕ) : ℝ)) *
            Real.sqrt ((1 + Real.log ((n + 1 : ℕ) : ℝ)) / (n + 1 : ℕ))) := by
  obtain ⟨K, hK, hTail⟩ := finite_family_original_least_singular_nat_polynomial laws hell hL (3 * a + 1)
  refine ⟨K, hK, ?_⟩
  filter_upwards [hTail, eventually_ge_atTop 1] with n hTail hn
  intro tags θ hθ Ω _mΩ ι _fι _dι μ hμ A B C D hA hB hC hD
  letI : IsProbabilityMeasure μ := hμ
  let w := n + 1
  let k := 6 * a + 10
  let ν := Measure.pi (fun i : Fin (n + 1) => Measure.pi (fun j => (laws (tags i j)).law))
  let T := fun z : Ω × (Fin (n + 1) → Fin (n + 1) → ℝ) =>
    Matrix.fromBlocks (A z.1) (B z.1) (C z.1) (originalRectangularNoise θ z.2 + D z.1)
  let E : Set (Ω × (Fin (n + 1) → Fin (n + 1) → ℝ)) :=
    {z | ¬IsUnit (T z) ∨ ((n + 1 : ℕ) : ℝ) ^ (30 * a + 53) < ‖(T z)⁻¹‖}
  have hw : 0 < w := by dsimp only [w]; omega
  have hwR : (2 : ℝ) ≤ w := by exact_mod_cast (show 2 ≤ w by dsimp only [w]; omega)
  have hw1 : (1 : ℝ) ≤ w := by linarith
  have hNoise : Continuous (originalRectangularNoise θ) := by unfold originalRectangularNoise; fun_prop
  have hT : Measurable T := matrix_fromBlocks_measurable _ _ _ _
    (hA.comp measurable_fst) (hB.comp measurable_fst) (hC.comp measurable_fst)
    ((hNoise.measurable.comp measurable_snd).add (hD.comp measurable_fst))
  have hE : MeasurableSet E := matrix_inverse_failure_measurableSet T hT _
  have hBad := schurPrefixBadEvent_measurableSet A B C D hA hB hC hD (w : ℝ) a
  have hp : 0 ≤ K * (1 + Real.log ((n + 1 : ℕ) : ℝ)) *
      Real.sqrt ((1 + Real.log ((n + 1 : ℕ) : ℝ)) / (n + 1 : ℕ)) := by
    have hLog : 0 ≤ Real.log ((n + 1 : ℕ) : ℝ) := Real.log_nonneg hw1
    positivity
  apply le_min (measureReal_le_one (μ := μ.prod ν))
  apply product_event_real_le_bad_plus_bound μ ν hE hBad hp
  intro ω hω
  have hGood : IsUnit (A ω) ∧ ‖(A ω)⁻¹‖ ≤ (w : ℝ) ^ a ∧ ‖B ω‖ ≤ (w : ℝ) ^ a ∧
      ‖C ω‖ ≤ (w : ℝ) ^ a ∧ ‖D ω‖ ≤ (w : ℝ) ^ a := by
    simpa only [SchurPrefixBadEvent, Set.mem_ofPred_eq, not_or, not_not, not_lt] using hω
  let F₀ := D ω - C ω * (A ω)⁻¹ * B ω
  have hF : ‖F₀‖ ≤ (w : ℝ) ^ (3 * a + 1) :=
    schur_deformation_norm_polynomial (A ω) (B ω) (C ω) (D ω) hwR a
      hGood.2.1 hGood.2.2.1 hGood.2.2.2.1 hGood.2.2.2.2
  have hPower : (w : ℝ) ^ a ≤ (w : ℝ) ^ k := pow_le_pow_right₀ hw1 (by dsimp only [k]; omega)
  have hSub : {x | (ω, x) ∈ E} ⊆
      {x : Fin (n + 1) → Fin (n + 1) → ℝ |
        matrixSingularValues (originalRectangularNoise θ x + F₀) n < 1 / (w : ℝ) ^ k} := by
    intro x hx
    by_contra hNot
    have hLower : 1 / (w : ℝ) ^ k ≤ matrixSingularValues (originalRectangularNoise θ x + F₀) (w - 1) := by
      simpa only [w, Nat.add_sub_cancel] using le_of_not_gt hNot
    have ht : 0 < 1 / (w : ℝ) ^ k := by positivity
    have hUnit := isUnit_of_least_singular_lower hw (originalRectangularNoise θ x + F₀) ht hLower
    have hInv := inverse_operator_norm_of_least_singular_lower hw
      (originalRectangularNoise θ x + F₀) ht hLower
    simp only [one_div_one_div] at hInv
    have hPEq : originalRectangularNoise θ x + D ω - C ω * (A ω)⁻¹ * B ω =
        originalRectangularNoise θ x + F₀ := by dsimp only [F₀]; abel
    have hUnitP : IsUnit (originalRectangularNoise θ x + D ω - C ω * (A ω)⁻¹ * B ω) := hPEq.symm ▸ hUnit
    have hUnitT := schur_prefix_isUnit (A ω) (B ω) (C ω) (originalRectangularNoise θ x + D ω)
      hGood.1 hUnitP
    have hInvP : ‖(originalRectangularNoise θ x + D ω - C ω * (A ω)⁻¹ * B ω)⁻¹‖ ≤ (w : ℝ) ^ k :=
      hPEq.symm ▸ hInv
    have hInvT := schur_inverse_norm_polynomial (A ω) (B ω) (C ω)
      (originalRectangularNoise θ x + D ω) hGood.1 hUnitP hwR k
      (hGood.2.1.trans hPower) (hGood.2.2.1.trans hPower) (hGood.2.2.2.1.trans hPower) hInvP
    have hExponent : 5 * k + 3 = 30 * a + 53 := by dsimp only [k]; omega
    rw [hExponent] at hInvT
    change ¬IsUnit (T (ω, x)) ∨ (w : ℝ) ^ (30 * a + 53) < ‖(T (ω, x))⁻¹‖ at hx
    rcases hx with hx | hx
    · exact hx hUnitT
    · exact not_lt_of_ge hInvT hx
  apply (measureReal_mono (μ := ν) (h₂ := measure_ne_top _ _) hSub).trans
  have h := hTail tags θ hθ F₀ hF
  have hExponent : 2 * (3 * a + 1) + 8 = k := by dsimp only [k]; omega
  rw [hExponent] at h
  exact h.trans (min_le_right _ _)

end PeriodicBands
