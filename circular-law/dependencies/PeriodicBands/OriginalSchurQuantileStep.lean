module

public import PeriodicBands.OriginalSchurPrefixStep
public import PeriodicBands.SchurPivotLeastSingularSuccess
public import PeriodicBands.SchurQuantileFromPivot
public import PeriodicBands.MatrixQuantileBoundMeasurability
public import PeriodicBands.OriginalSimultaneousQuantiles

/-! # One joint original-law Schur step for norm and power quantiles

The quantile constant c is chosen once for the law family, before the
polynomial exponent a. Thus the same c can be used at every block step.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 7000000

def SchurQuantilePrefixBadEvent {Ω ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (A : Ω → Matrix ι ι ℂ) (B : Ω → Matrix ι κ ℂ)
    (C : Ω → Matrix κ ι ℂ) (D : Ω → Matrix κ κ ℂ)
    (w : ℝ) (a M q₀ d : ℕ) (K : ℝ) (H : Ω → ℝ) : Set Ω :=
  SchurPrefixBadEvent A B C D w a ∪
    {ω | ¬MatrixQuantileBound M q₀ K (H ω) d (A ω)⁻¹}

theorem finite_family_original_schur_quantile_step
    {F : Type*} [Fintype F] [Nonempty F] (laws : F → RealEntryLaw)
    {ell L : ℝ} (hell : 0 < ell) (hL : 0 < L) :
    ∃ c : ℝ, 0 < c ∧ ∀ a : ℕ, ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ q₀ d M : ℕ, 2 ≤ q₀ → 1 ≤ d → n + 1 ≤ M →
      ∀ K : ℝ, 1 ≤ K → 1 / c ≤ K →
      ∀ tags : Fin (n + 1) → Fin (n + 1) → F,
      ∀ θ : Fin (n + 1) → Fin (n + 1) → ℝ, (∀ i j, θ i j ∈ Set.Icc ell L) →
      ∀ (Ω : Type*) [MeasurableSpace Ω] (ι : Type*) [Fintype ι] [DecidableEq ι],
      ∀ μ : Measure Ω, ∀ _hμ : IsProbabilityMeasure μ,
      ∀ A : Ω → Matrix ι ι ℂ, ∀ B : Ω → Matrix ι (Fin (n + 1)) ℂ,
      ∀ C : Ω → Matrix (Fin (n + 1)) ι ℂ,
      ∀ D : Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
      Measurable A → Measurable B → Measurable C → Measurable D →
      ∀ H : Ω → ℝ, Measurable H → (∀ ω, 1 ≤ H ω) →
      (∀ ω, (∑ i, ∑ j, ‖B ω i j‖ ^ 2) ≤ H ω ^ 2 * M) →
      (∀ ω, (∑ i, ∑ j, ‖C ω i j‖ ^ 2) ≤ H ω ^ 2 * M) →
      (μ.prod (Measure.pi (fun i : Fin (n + 1) => Measure.pi (fun j => (laws (tags i j)).law)))).real
        {z | ¬IsUnit (Matrix.fromBlocks (A z.1) (B z.1) (C z.1)
              (originalRectangularNoise θ z.2 + D z.1)) ∨
          ((n + 1 : ℕ) : ℝ) ^ (30 * a + 53) <
            ‖(Matrix.fromBlocks (A z.1) (B z.1) (C z.1)
              (originalRectangularNoise θ z.2 + D z.1))⁻¹‖ ∨
          ¬MatrixQuantileBound M (max 26 (13 * q₀))
            (5 * K ^ 5 * (26 : ℝ) ^ (5 * d)) (H z.1) (5 * d)
            (Matrix.fromBlocks (A z.1) (B z.1) (C z.1)
              (originalRectangularNoise θ z.2 + D z.1))⁻¹} ≤
        min 1 (μ.real (SchurQuantilePrefixBadEvent A B C D ((n + 1 : ℕ) : ℝ) a M q₀ d K H) +
          C₀ * (1 + Real.log ((n + 1 : ℕ) : ℝ)) *
            Real.sqrt ((1 + Real.log ((n + 1 : ℕ) : ℝ)) / (n + 1 : ℕ)) +
          3 * (((n + 1 : ℕ) : ℝ) ^ 2) * Real.exp (-c * q₀)) := by
  obtain ⟨c, hc, hQuant⟩ := finite_family_original_simultaneous_quantiles laws hell hL
  refine ⟨c, hc, ?_⟩
  intro a
  obtain ⟨C₀, hC₀, hLeast⟩ := finite_family_original_least_singular_nat_polynomial laws hell hL (3 * a + 1)
  refine ⟨C₀, hC₀, ?_⟩
  filter_upwards [hLeast, eventually_ge_atTop 3] with n hLeast hn
  intro q₀ d M hq₀ hd hwM K hK hKc tags θ hθ Ω _mΩ ι _fι _dι μ hμ A B C D hA hB hC hD H hH hH1 hBE hCE
  letI : IsProbabilityMeasure μ := hμ
  let w := n + 1
  let k := 6 * a + 10
  let G := 5 * K ^ 5 * (26 : ℝ) ^ (5 * d)
  let ν := Measure.pi (fun i : Fin (n + 1) => Measure.pi (fun j => (laws (tags i j)).law))
  let T := fun z : Ω × (Fin (n + 1) → Fin (n + 1) → ℝ) =>
    Matrix.fromBlocks (A z.1) (B z.1) (C z.1) (originalRectangularNoise θ z.2 + D z.1)
  let E := {z : Ω × (Fin (n + 1) → Fin (n + 1) → ℝ) |
    ¬IsUnit (T z) ∨ (w : ℝ) ^ (30 * a + 53) < ‖(T z)⁻¹‖ ∨
      ¬MatrixQuantileBound M (max 26 (13 * q₀)) G (H z.1) (5 * d) (T z)⁻¹}
  let Bad := SchurQuantilePrefixBadEvent A B C D (w : ℝ) a M q₀ d K H
  have hw4 : 4 ≤ w := by dsimp only [w]; omega
  have hwR : (2 : ℝ) ≤ w := by exact_mod_cast (show 2 ≤ w by omega)
  have hwPos : (0 : ℝ) < w := by linarith
  have hNoise : Continuous (originalRectangularNoise θ) := by unfold originalRectangularNoise; fun_prop
  have hT : Measurable T := matrix_fromBlocks_measurable _ _ _ _
    (hA.comp measurable_fst) (hB.comp measurable_fst) (hC.comp measurable_fst)
    (hNoise.measurable.comp measurable_snd |>.add (hD.comp measurable_fst))
  have hTInv := matrix_actual_inverse_measurable.comp hT
  have hTUnit : MeasurableSet {z | ¬IsUnit (T z)} := (hT matrix_isUnit_measurableSet).compl
  have hTNorm : MeasurableSet {z | (w : ℝ) ^ (30 * a + 53) < ‖(T z)⁻¹‖} :=
    measurableSet_lt measurable_const hTInv.norm
  have hTQuant := matrixQuantileBound_measurableSet (fun z => (T z)⁻¹) hTInv
    (fun z => H z.1) (hH.comp measurable_fst) M (max 26 (13 * q₀)) (5 * d) G
  have hE : MeasurableSet E := hTUnit.union (hTNorm.union hTQuant.compl)
  have hBad : MeasurableSet Bad := (schurPrefixBadEvent_measurableSet A B C D hA hB hC hD (w : ℝ) a).union
    (matrixQuantileBound_measurableSet (fun ω => (A ω)⁻¹) (matrix_actual_inverse_measurable.comp hA)
      H hH M q₀ d K).compl
  have hp : 0 ≤ C₀ * (1 + Real.log (w : ℝ)) * Real.sqrt ((1 + Real.log (w : ℝ)) / w) +
      3 * (w : ℝ) ^ 2 * Real.exp (-c * q₀) := by
    have hLog := Real.log_nonneg (show (1 : ℝ) ≤ w by linarith)
    positivity
  apply le_min (measureReal_le_one (μ := μ.prod ν))
  have hProduct := product_event_real_le_bad_plus_bound μ ν hE hBad hp (fun ω hω => by
    have hNotNorm : ω ∉ SchurPrefixBadEvent A B C D (w : ℝ) a := fun h => hω (Or.inl h)
    have hGood : IsUnit (A ω) ∧ ‖(A ω)⁻¹‖ ≤ (w : ℝ) ^ a ∧ ‖B ω‖ ≤ (w : ℝ) ^ a ∧
        ‖C ω‖ ≤ (w : ℝ) ^ a ∧ ‖D ω‖ ≤ (w : ℝ) ^ a := by
      simpa only [SchurPrefixBadEvent, Set.mem_ofPred_eq, not_or, not_not, not_lt] using hNotNorm
    have hAI : MatrixQuantileBound M q₀ K (H ω) d (A ω)⁻¹ := by
      by_contra h
      exact hω (Or.inr h)
    let F₀ := D ω - C ω * (A ω)⁻¹ * B ω
    let BadLeast := {x : Fin (n + 1) → Fin (n + 1) → ℝ |
      matrixSingularValues (originalRectangularNoise θ x + F₀) n < 1 / (w : ℝ) ^ k}
    let BadQuant := {x : Fin (n + 1) → Fin (n + 1) → ℝ | ∃ j : Fin (n + 1), q₀ ≤ j.val ∧
      matrixSingularValues (originalRectangularNoise θ x + F₀) (w - j.val - 1) < c * j.val / w}
    have hF : ‖F₀‖ ≤ (w : ℝ) ^ (3 * a + 1) := schur_deformation_norm_polynomial
      (A ω) (B ω) (C ω) (D ω) hwR a hGood.2.1 hGood.2.2.1 hGood.2.2.2.1 hGood.2.2.2.2
    have hSub : {x | (ω, x) ∈ E} ⊆ BadLeast ∪ BadQuant := by
      intro x hx
      by_contra hNot
      have hNotLeast : x ∉ BadLeast := fun h => hNot (Or.inl h)
      have hNotQuant : x ∉ BadQuant := fun h => hNot (Or.inr h)
      have hLower : 1 / (w : ℝ) ^ k ≤ matrixSingularValues (originalRectangularNoise θ x + F₀) (w - 1) := by
        simpa only [BadLeast, Set.mem_ofPred_eq, w, Nat.add_sub_cancel] using le_of_not_gt hNotLeast
      have hPEq : originalRectangularNoise θ x + D ω - C ω * (A ω)⁻¹ * B ω =
          originalRectangularNoise θ x + F₀ := by dsimp only [F₀]; abel
      have hLeastP : 1 / (w : ℝ) ^ k ≤ matrixSingularValues
          (originalRectangularNoise θ x + D ω - C ω * (A ω)⁻¹ * B ω) (w - 1) := hPEq.symm ▸ hLower
      have hBlock := schur_prefix_inverse_of_pivot_least_singular (show 2 ≤ w by omega)
        (show a ≤ k by dsimp only [k]; omega) (A ω) (B ω) (C ω) (originalRectangularNoise θ x + D ω)
        hGood.1 hGood.2.1 hGood.2.2.1 hGood.2.2.2.1 hLeastP
      have hPUnit := isUnit_of_least_singular_lower (show 0 < w by omega)
        (originalRectangularNoise θ x + D ω - C ω * (A ω)⁻¹ * B ω)
        (by positivity : 0 < 1 / (w : ℝ) ^ k) hLeastP
      have hPivot : ∀ j : Fin (n + 1), q₀ ≤ j.val → c * j.val / w ≤ matrixSingularValues
          (originalRectangularNoise θ x + D ω - C ω * (A ω)⁻¹ * B ω) (w - j.val - 1) := by
        intro j hj
        rw [hPEq]
        by_contra h
        exact hNotQuant ⟨j, hj, lt_of_not_ge h⟩
      have hBlockQuant := schur_inverse_quantile_bound_from_original_pivot (A ω) (B ω) (C ω)
        (originalRectangularNoise θ x + D ω) hGood.1 hPUnit (show 0 < q₀ by omega) hwM hd
        hc hK hKc (hH1 ω) hAI (hBE ω) (hCE ω) hPivot
      have hExponent : 5 * k + 3 = 30 * a + 53 := by dsimp only [k]; omega
      rw [hExponent] at hBlock
      change ¬IsUnit (T (ω, x)) ∨ (w : ℝ) ^ (30 * a + 53) < ‖(T (ω, x))⁻¹‖ ∨
        ¬MatrixQuantileBound M (max 26 (13 * q₀)) G (H ω) (5 * d) (T (ω, x))⁻¹ at hx
      rcases hx with hx | hx | hx
      · exact hx hBlock.1
      · exact not_lt_of_ge hBlock.2 hx
      · exact hx hBlockQuant
    apply (measureReal_mono (μ := ν) (h₂ := measure_ne_top _ _) hSub).trans
    apply (measureReal_union_le BadLeast BadQuant).trans
    have hLeastBound := hLeast tags θ hθ F₀ hF
    have hExponent : 2 * (3 * a + 1) + 8 = k := by dsimp only [k]; omega
    rw [hExponent] at hLeastBound
    exact add_le_add (hLeastBound.trans (min_le_right _ _))
      ((hQuant w q₀ hw4 hq₀ tags θ hθ F₀).trans (min_le_right _ _)))
  simpa only [E, T, G, Bad, add_assoc] using hProduct

end PeriodicBands
