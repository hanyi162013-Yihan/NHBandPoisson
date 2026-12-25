module

public import PeriodicBands.OriginalSchurQuantileStep
public import PeriodicBands.CoarseDimensionFailureRate
public import PeriodicBands.ComparableBlockWidths

/-! # One Schur step for a dense square comparable to a common ambient dimension

The fresh width w may differ at every step. The norm invariant and all
failure budgets are expressed in M, uniformly when w<=M<=R*w.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped BigOperators Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 7000000

theorem schurQuantilePrefixBadEvent_mono_threshold {Ω ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (A : Ω → Matrix ι ι ℂ) (B : Ω → Matrix ι κ ℂ)
    (C : Ω → Matrix κ ι ℂ) (D : Ω → Matrix κ κ ℂ)
    {S T : ℝ} {a b M q₀ d : ℕ} {K : ℝ} {H : Ω → ℝ} (hPow : T ^ b ≤ S ^ a) :
    SchurQuantilePrefixBadEvent A B C D S a M q₀ d K H ⊆
      SchurQuantilePrefixBadEvent A B C D T b M q₀ d K H := by
  intro ω hω
  rcases hω with hω | hω
  · left
    rcases hω with hω | hω | hω | hω | hω
    · exact Or.inl hω
    · exact Or.inr (Or.inl (lt_of_le_of_lt hPow hω))
    · exact Or.inr (Or.inr (Or.inl (lt_of_le_of_lt hPow hω)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (lt_of_le_of_lt hPow hω))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (lt_of_le_of_lt hPow hω))))
  · right
    exact hω

theorem finite_family_original_comparable_schur_quantile_step
    {F : Type*} [Fintype F] [Nonempty F] (laws : F → RealEntryLaw)
    {ell L : ℝ} (hell : 0 < ell) (hL : 0 < L) :
    ∃ c : ℝ, 0 < c ∧ ∀ R : ℕ, 0 < R → ∀ a : ℕ, ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ᶠ M : ℕ in atTop,
      ∀ w : ℕ, w ≤ M → M ≤ R * w →
      ∀ q₀ d : ℕ, 2 ≤ q₀ → 1 ≤ d → ∀ K : ℝ, 1 ≤ K → 1 / c ≤ K →
      ∀ tags : Fin w → Fin w → F, ∀ θ : Fin w → Fin w → ℝ,
      (∀ i j, θ i j ∈ Set.Icc ell L) →
      ∀ (Ω : Type*) [MeasurableSpace Ω] (ι : Type*) [Fintype ι] [DecidableEq ι],
      ∀ μ : Measure Ω, ∀ _hμ : IsProbabilityMeasure μ,
      ∀ A : Ω → Matrix ι ι ℂ, ∀ B : Ω → Matrix ι (Fin w) ℂ,
      ∀ C : Ω → Matrix (Fin w) ι ℂ, ∀ D : Ω → Matrix (Fin w) (Fin w) ℂ,
      Measurable A → Measurable B → Measurable C → Measurable D →
      ∀ H : Ω → ℝ, Measurable H → (∀ ω, 1 ≤ H ω) →
      (∀ ω, (∑ i, ∑ j, ‖B ω i j‖ ^ 2) ≤ H ω ^ 2 * M) →
      (∀ ω, (∑ i, ∑ j, ‖C ω i j‖ ^ 2) ≤ H ω ^ 2 * M) →
      (μ.prod (Measure.pi (fun i : Fin w => Measure.pi (fun j => (laws (tags i j)).law)))).real
        {z | ¬IsUnit (Matrix.fromBlocks (A z.1) (B z.1) (C z.1) (originalRectangularNoise θ z.2 + D z.1)) ∨
          (M : ℝ) ^ (60 * a + 53) <
            ‖(Matrix.fromBlocks (A z.1) (B z.1) (C z.1) (originalRectangularNoise θ z.2 + D z.1))⁻¹‖ ∨
          ¬MatrixQuantileBound M (max 26 (13 * q₀))
            (5 * K ^ 5 * (26 : ℝ) ^ (5 * d)) (H z.1) (5 * d)
            (Matrix.fromBlocks (A z.1) (B z.1) (C z.1) (originalRectangularNoise θ z.2 + D z.1))⁻¹} ≤
        min 1 (μ.real (SchurQuantilePrefixBadEvent A B C D (M : ℝ) a M q₀ d K H) +
          C₀ * coarseLeastSingularRate M + 3 * (M : ℝ) ^ 2 * Real.exp (-c * q₀)) := by
  obtain ⟨c, hc, hStep⟩ := finite_family_original_schur_quantile_step laws hell hL
  refine ⟨c, hc, ?_⟩
  intro R hR a
  obtain ⟨C₀, hC₀, hFresh⟩ := hStep (2 * a)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hFresh
  have hRR : (0 : ℝ) < R := by exact_mod_cast hR
  refine ⟨C₀ * Real.sqrt (R : ℝ), by positivity, ?_⟩
  filter_upwards [comparable_block_width_eventually R (max (N + 1) 4) hR] with M hWidth
  intro w hwM hAspect
  obtain ⟨hwLarge, hMSquare⟩ := hWidth w hAspect
  cases w with
  | zero => omega
  | succ n =>
      have hn : N ≤ n := by omega
      have hw : 0 < n + 1 := by omega
      have hwmR : ((n + 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast hwM
      have hMSquareR : (M : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hMSquare
      have hPow : (M : ℝ) ^ a ≤ ((n + 1 : ℕ) : ℝ) ^ (2 * a) := by
        have h := pow_le_pow_left₀ (Nat.cast_nonneg M : (0 : ℝ) ≤ M) hMSquareR a
        simpa only [← pow_mul] using h
      intro q₀ d hq₀ hd K hK hKc tags θ hθ Ω _mΩ ι _fι _dι μ hμ A B C D hA hB hC hD H hH hH1 hBE hCE
      letI : IsProbabilityMeasure μ := hμ
      let ν := μ.prod (Measure.pi (fun i : Fin (n + 1) => Measure.pi (fun j => (laws (tags i j)).law)))
      let T := fun z : Ω × (Fin (n + 1) → Fin (n + 1) → ℝ) =>
        Matrix.fromBlocks (A z.1) (B z.1) (C z.1) (originalRectangularNoise θ z.2 + D z.1)
      have hOutPow := pow_le_pow_left₀ (Nat.cast_nonneg (n + 1) : (0 : ℝ) ≤ (n + 1 : ℕ))
        hwmR (60 * a + 53)
      have hSub : {z | ¬IsUnit (T z) ∨ (M : ℝ) ^ (60 * a + 53) < ‖(T z)⁻¹‖ ∨
          ¬MatrixQuantileBound M (max 26 (13 * q₀)) (5 * K ^ 5 * (26 : ℝ) ^ (5 * d))
            (H z.1) (5 * d) (T z)⁻¹} ⊆
          {z | ¬IsUnit (T z) ∨ ((n + 1 : ℕ) : ℝ) ^ (60 * a + 53) < ‖(T z)⁻¹‖ ∨
          ¬MatrixQuantileBound M (max 26 (13 * q₀)) (5 * K ^ 5 * (26 : ℝ) ^ (5 * d))
            (H z.1) (5 * d) (T z)⁻¹} := by
        intro z hz
        rcases hz with hz | hz | hz
        · exact Or.inl hz
        · exact Or.inr (Or.inl (lt_of_le_of_lt hOutPow hz))
        · exact Or.inr (Or.inr hz)
      apply (measureReal_mono (μ := ν) (h₂ := measure_ne_top _ _) hSub).trans
      have h := hN n hn q₀ d M hq₀ hd hwM K hK hKc tags θ hθ Ω ι μ hμ
        A B C D hA hB hC hD H hH hH1 hBE hCE
      rw [show 30 * (2 * a) + 53 = 60 * a + 53 by omega] at h
      apply h.trans
      apply min_le_min le_rfl
      have hBad := measureReal_mono (μ := μ) (h₂ := measure_ne_top _ _)
        (schurQuantilePrefixBadEvent_mono_threshold A B C D hPow (M := M) (q₀ := q₀) (d := d) (K := K) (H := H))
      have hRate : C₀ * (1 + Real.log ((n + 1 : ℕ) : ℝ)) *
          Real.sqrt ((1 + Real.log ((n + 1 : ℕ) : ℝ)) / (n + 1 : ℕ)) ≤
            (C₀ * Real.sqrt (R : ℝ)) * coarseLeastSingularRate M := by
        have hRate := mul_le_mul_of_nonneg_left (coarseLeastSingularRate_comparable hw hwM hAspect) hC₀.le
        simpa only [coarseLeastSingularRate, mul_assoc] using hRate
      have hExpBudget : 3 * (((n + 1 : ℕ) : ℝ) ^ 2) * Real.exp (-c * q₀) ≤
          3 * (M : ℝ) ^ 2 * Real.exp (-c * q₀) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Nat.cast_nonneg (n + 1) : (0 : ℝ) ≤ (n + 1 : ℕ)) hwmR 2) (by norm_num))
            (Real.exp_pos _).le
      exact add_le_add (add_le_add hBad hRate) hExpBudget

end PeriodicBands
