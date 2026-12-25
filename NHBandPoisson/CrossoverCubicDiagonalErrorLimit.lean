module

public import NHBandPoisson.CrossoverCubicDiagonalErrorBound
public import NHBandPoisson.CrossoverTubeProbability

/-! Tight cyclic entry and centered pair sums suffice for the
unscaled diagonal error to remain bounded in probability. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

theorem measure_lt_norm_le_of_integral_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f : X → ℂ) {L C R : ℝ} (hL : 0 < L) (hR : 0 < R)
    (hI : Integrable (fun x ↦ ‖f x‖^2) μ) (h : (∫ x, ‖f x‖^2 ∂μ) ≤ L * C) :
    μ {x | R * Real.sqrt L < ‖f x‖} ≤ ENNReal.ofReal (C / R^2) := by
  let E (x : X) := ENNReal.ofReal (‖f x‖^2)
  have hA : AEMeasurable E μ := hI.aemeasurable.ennreal_ofReal
  have hDen : 0 < L * R^2 := mul_pos hL (pow_pos hR 2)
  have hSub : {x | R * Real.sqrt L < ‖f x‖} ⊆ {x | ENNReal.ofReal (L * R^2) ≤ E x} := by
    intro x hx
    change ENNReal.ofReal (L * R^2) ≤ ENNReal.ofReal (‖f x‖^2)
    apply ENNReal.ofReal_le_ofReal
    have hn : 0 ≤ R * Real.sqrt L := by positivity
    have h := pow_le_pow_left₀ hn (le_of_lt hx) 2
    simpa only [mul_pow, Real.sq_sqrt hL.le, mul_comm (R^2)] using h
  calc
    _ ≤ (∫⁻ x, E x ∂μ) / ENNReal.ofReal (L * R^2) :=
      (measure_mono hSub).trans (meas_ge_le_lintegral_div hA (ENNReal.ofReal_pos.mpr hDen).ne' ENNReal.ofReal_ne_top)
    _ ≤ ENNReal.ofReal (C / R^2) := by
      rw [show (∫⁻ x, E x ∂μ) = ENNReal.ofReal (∫ x, ‖f x‖^2 ∂μ) from
        (ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _ ↦ sq_nonneg _)).symm]
      calc
        _ ≤ ENNReal.ofReal (L * C) / ENNReal.ofReal (L * R^2) := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          gcongr
        _ = _ := by rw [← ENNReal.ofReal_div_of_pos hDen, mul_div_mul_left _ _ hL.ne']

set_option maxHeartbeats 6000000 in
theorem tendsto_measure_crossoverCubicDiagonalError {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) {k : ℕ} (r : Fin 3 → Fin 2 × GinibreHermitianComponent (k + 1))
    (L : ℕ → ℕ) (hL : ∀ n, 0 < L n) (s : ℕ → ℝ) (hs : Tendsto s atTop atTop)
    (v : ℕ → Fin 2 → Fin 2 → ℝ) (y : ∀ n, Ω n → Fin (L n) → HermitianMatrixCoordinates (k + 1))
    (C : ℝ) (hC : 0 ≤ C)
    (hS : ∀ n a, let F (p : Ω n) := ∑ i, crossoverCubicLocalComponent (y n p) i (r a)
      Integrable (fun p ↦ ‖F p‖^2) (μ n) ∧ (∫ p, ‖F p‖^2 ∂μ n) ≤ (L n : ℝ) * C)
    (hQ : ∀ n a b, let F (p : Ω n) := ∑ i,
      (crossoverCubicLocalComponent (y n p) i (r a) * crossoverCubicLocalComponent (y n p) i (r b) -
        crossoverFrameComplexPairCovariance (v n) (r a) (r b))
      Integrable (fun p ↦ ‖F p‖^2) (μ n) ∧ (∫ p, ‖F p‖^2 ∂μ n) ≤ (L n : ℝ) * C)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ μ n {p | ε ≤ ‖(∑ i, crossoverCubicMeanError (v n) r
      (fun d ↦ crossoverCubicLocalComponent (y n p) i (r d))
      (fun d ↦ crossoverCubicDiagonalMean (y n p) (r d).2)) / (s n : ℂ)‖}) atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.2
  intro δ hδ
  by_cases ht : δ = ⊤
  · simp only [ht, le_top, eventually_true]
  have hd : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' ht
  obtain ⟨R, hR₁, hR₂⟩ : ∃ R : ℝ, 1 ≤ R ∧ 12 * C / R^2 ≤ δ.toReal := by
    let R := 1 + 12 * C / δ.toReal
    have h₀ : 0 ≤ 12 * C / δ.toReal := by positivity
    have h₁ : 1 ≤ R := by dsimp [R]; linarith only [h₀]
    have hr : 12 * C / δ.toReal ≤ R^2 := by dsimp [R]; nlinarith only [h₀, sq_nonneg (12 * C / δ.toReal)]
    exact ⟨R, h₁, (div_le_iff₀ (by positivity)).2 (by
      have h := (div_le_iff₀ hd).1 hr
      simpa [mul_comm] using h)⟩
  let S (n : ℕ) (a : Fin 3) (p : Ω n) := ∑ i, crossoverCubicLocalComponent (y n p) i (r a)
  let Q (n : ℕ) (ab : Fin 3 × Fin 3) (p : Ω n) := ∑ i,
    (crossoverCubicLocalComponent (y n p) i (r ab.1) * crossoverCubicLocalComponent (y n p) i (r ab.2) -
      crossoverFrameComplexPairCovariance (v n) (r ab.1) (r ab.2))
  have hSL (n : ℕ) (a : Fin 3) : μ n {p | R * Real.sqrt (L n) < ‖S n a p‖} ≤ ENNReal.ofReal (C / R^2) :=
    measure_lt_norm_le_of_integral_sq (S n a) (Nat.cast_pos.mpr (hL n))
      (zero_lt_one.trans_le hR₁) (hS n a).1 (hS n a).2
  have hQL (n : ℕ) (ab : Fin 3 × Fin 3) : μ n {p | R * Real.sqrt (L n) < ‖Q n ab p‖} ≤ ENNReal.ofReal (C / R^2) :=
    measure_lt_norm_le_of_integral_sq (Q n ab) (Nat.cast_pos.mpr (hL n))
      (zero_lt_one.trans_le hR₁) (hQ n ab.1 ab.2).1 (hQ n ab.1 ab.2).2
  let B := 3 * R^2 + 4 * R^3
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hScale : ∀ᶠ n in atTop, B / ε < s n := (tendsto_atTop.1 hs) (B / ε + 1) |>.mono
    (fun _ h ↦ (lt_add_one _).trans_le h)
  filter_upwards [hScale] with n hn
  let E (p : Ω n) := ∑ i, crossoverCubicMeanError (v n) r
    (fun d ↦ crossoverCubicLocalComponent (y n p) i (r d))
    (fun d ↦ crossoverCubicDiagonalMean (y n p) (r d).2)
  let U := ⋃ a : Fin 3, {p | R * Real.sqrt (L n) < ‖S n a p‖}
  let V := ⋃ ab : Fin 3 × Fin 3, {p | R * Real.sqrt (L n) < ‖Q n ab p‖}
  have hn₀ : 0 < s n := (div_nonneg hB hε.le).trans_lt hn
  have hSub : {p | ε ≤ ‖E p / (s n : ℂ)‖} ⊆ U ∪ V := by
    intro p hp
    by_contra h
    have hSm (a : Fin 3) : ‖S n a p‖ ≤ R * Real.sqrt (L n) := le_of_not_gt <|
      fun ha ↦ h (Or.inl (mem_iUnion.mpr ⟨a, ha⟩))
    have hQm (a b : Fin 3) : ‖Q n (a,b) p‖ ≤ R * Real.sqrt (L n) := le_of_not_gt <|
      fun hab ↦ h (Or.inr (mem_iUnion.mpr ⟨(a,b), hab⟩))
    have hErr : ‖E p‖ ≤ B := norm_sum_crossoverCubicMeanError_le_of_sqrt_bounds (hL n)
      (v n) r (y n p) (fun i d ↦ crossoverCubicLocalComponent (y n p) i (r d))
      (zero_le_one.trans hR₁) (fun _ _ ↦ rfl) hSm hQm
    change ε ≤ ‖E p / (s n : ℂ)‖ at hp
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hn₀.le] at hp
    exact (not_lt_of_ge ((le_div_iff₀ hn₀).1 hp |>.trans hErr))
      (by simpa [mul_comm] using (div_lt_iff₀ hε).1 hn)
  change μ n {p | ε ≤ ‖E p / (s n : ℂ)‖} ≤ δ
  have hBound (J : Type) [Fintype J] (S : J → Set (Ω n))
      (hJ : ∀ j, μ n (S j) ≤ ENNReal.ofReal (C / R^2)) :
      μ n (⋃ j, S j) ≤ (Fintype.card J : ℝ≥0∞) * ENNReal.ofReal (C / R^2) := by
    refine (measure_iUnion_le S).trans ?_
    simpa only [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := (Finset.univ : Finset J)) (fun j _ ↦ hJ j))
  calc
    _ ≤ μ n U + μ n V := (measure_mono hSub).trans (measure_union_le _ _)
    _ ≤ 3 * ENNReal.ofReal (C / R^2) + 9 * ENNReal.ofReal (C / R^2) := by
      exact add_le_add (by simpa [U] using hBound (Fin 3) _ (hSL n))
        (by simpa [V] using hBound (Fin 3 × Fin 3) _ (hQL n))
    _ = ENNReal.ofReal (12 * C / R^2) := by
      rw [show (3 : ℝ≥0∞) = ENNReal.ofReal (3 : ℝ) by norm_num,
        show (9 : ℝ≥0∞) = ENNReal.ofReal (9 : ℝ) by norm_num,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    _ ≤ δ := (ENNReal.ofReal_le_ofReal hR₂).trans_eq (ENNReal.ofReal_toReal ht)

end NHBandPoisson
