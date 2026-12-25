module

public import NHBandPoisson.PoissonShortColumn
public import NHBandPoisson.PoissonColumnFixedEndpoint

/-! Section 6.2, Step 2. The completed inverse column estimate
with no bulk-dependent cutoff on the length. The distance is taken
from the nearest block in the window and may be zero. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}


variable {δ : ℝ}

private theorem fill_short (hδ : 0 < δ) (m : ℕ) {C a : ℝ} (hC : 0 < C)
    (F : ℕ → ℂ → ℕ → ℝ)
    (hF : ∀ W w l, 0 ≤ F W w l)
    (hs : ∀ᶠ W : ℕ in atTop, ∀ w ∈ bulk δ, ∀ l ≤ m, Real.exp (-a) ≤ F W w l)
    (h : ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, m ≤ n → n ≤ W^2 → ∀ w ∈ bulk δ,
      ∀ i : Site W n, revisedCoreEnd i.1 → ∀ k : Fin n, ∀ l : ℕ,
      (∀ b ∈ revisedCoreBlocks k, l ≤ openBlockDistance i.1 b) →
      let G := fun X ↦ ‖revisedCoreInverseWindow i k (revisedCoreCompletion w X)‖
      Integrable G (openMatrixLaw W n) ∧
      (∫ X, G X ∂openMatrixLaw W n) ≤ C * Real.sqrt W * F W w l) :
    ∃ D > 0, ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, 2 ≤ n → n ≤ W^2 → ∀ w ∈ bulk δ,
    ∀ i : Site W n, revisedCoreEnd i.1 → ∀ k : Fin n, ∀ l : ℕ,
    (∀ b ∈ revisedCoreBlocks k, l ≤ openBlockDistance i.1 b) →
    let G := fun X ↦ ‖revisedCoreInverseWindow i k (revisedCoreCompletion w X)‖
    Integrable G (openMatrixLaw W n) ∧
    (∫ X, G X ∂openMatrixLaw W n) ≤ D * Real.sqrt W * F W w l := by
  obtain ⟨A,hA,h'⟩ := poisson_short_completed_column hδ m
  refine ⟨max C (A*Real.exp a),lt_of_lt_of_le hC (le_max_left _ _),?_⟩
  filter_upwards [h,h',hs] with W hW hW' hs' n hn hn' w hz i hi k l hl
  rcases le_total m n with hmn|hnm
  · have ht := hW n hmn hn' w hz i hi k l hl
    exact ⟨ht.1,ht.2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)) (hF W w l))⟩
  · have ht := hW' n hn hnm w hz i hi k
    have hk := hl k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl rfl⟩)
    unfold openBlockDistance at hk
    have hle := hs' w hz l (by omega)
    refine ⟨ht.1,ht.2.trans ?_⟩
    calc
      A * Real.sqrt W = A * Real.exp a * Real.sqrt W * Real.exp (-a) := by
        rw [mul_right_comm A, mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
        hle (Real.exp_pos _).le (by positivity)

/-- Equation (6.8) on every interval with at least two blocks. -/
theorem poisson_equation_6_8_all (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ C > 0, ∃ d > 0, ∀ᶠ W : ℕ in atTop,
    ∀ n : ℕ, 2 ≤ n → n ≤ W^2 → ∀ w ∈ bulk δ, ∀ i : Site W n, revisedCoreEnd i.1 →
    ∀ k : Fin n, ∀ l : ℕ, (∀ b ∈ revisedCoreBlocks k, l ≤ openBlockDistance i.1 b) →
    let G := fun X ↦ ‖revisedCoreInverseWindow i k (revisedCoreCompletion w X)‖
    Integrable G (openMatrixLaw W n) ∧
    (∫ X, G X ∂openMatrixLaw W n) ≤ C * Real.sqrt W * Real.exp (-(d/W)*(l:ℝ)) := by
  obtain ⟨m,_,C,hC,d,hd,h⟩ := poisson_equation_6_8_fixed hδ hδ'
  have hs : ∀ᶠ W : ℕ in atTop, ∀ _w ∈ bulk δ, ∀ l ≤ m,
      Real.exp (-d) ≤ Real.exp (-(d/W)*(l:ℝ)) := by
    filter_upwards [eventually_gt_atTop m] with W hW w _ l hl
    have hw : 0 < (W:ℝ) := by exact_mod_cast (show 0 < W by omega)
    rw [neg_mul,Real.exp_le_exp,neg_le_neg_iff,div_mul_eq_mul_div,div_le_iff₀ hw]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hl.trans hW.le) hd.le
  obtain ⟨D,hD,h'⟩ := fill_short hδ m hC (fun W _ l ↦ Real.exp (-(d/W)*(l:ℝ)))
    (fun _ _ _ ↦ (Real.exp_pos _).le) hs h
  exact ⟨D,hD,d,hd,h'⟩

/-- The ordinary rate 3/32−ε and the exceptional exponential term can
also be kept separate on the entire range. -/
theorem poisson_equation_6_8_all_two_terms {ε : ℝ}
    (hδ : 0 < δ) (hδ' : δ < 1) (hε : 0 < ε) (hε' : ε < 3/32) :
    ∃ C > 0, ∃ b > 0, ∀ᶠ W : ℕ in atTop,
    ∀ n : ℕ, 2 ≤ n → n ≤ W^2 → ∀ w ∈ bulk δ, ∀ i : Site W n, revisedCoreEnd i.1 →
    ∀ k : Fin n, ∀ l : ℕ, (∀ a ∈ revisedCoreBlocks k, l ≤ openBlockDistance i.1 a) →
    let G := fun X ↦ ‖revisedCoreInverseWindow i k (revisedCoreCompletion w X)‖
    Integrable G (openMatrixLaw W n) ∧
    (∫ X, G X ∂openMatrixLaw W n) ≤ C * Real.sqrt W *
      (Real.exp (-(3/32-ε)*((l:ℝ)/probeRatioScale W (‖w‖^2))) + Real.exp (-b*W)) := by
  obtain ⟨m,_,C,hC,b,hb,h⟩ := poisson_equation_6_8_two_terms hδ hδ' hε hε'
  let a := 3/32-ε
  let F (W : ℕ) (w : ℂ) (l : ℕ) :=
    Real.exp (-a*((l:ℝ)/probeRatioScale W (‖w‖^2))) + Real.exp (-b*W)
  have hs : ∀ᶠ W : ℕ in atTop, ∀ w ∈ bulk δ, ∀ l ≤ m, Real.exp (-a) ≤ F W w l := by
    filter_upwards [eventually_gt_atTop 0,
      (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (m/(2*δ/3))]
      with W hw hW w hz l hl
    obtain ⟨hp,hle,_⟩ := probeRatioScale_bounds (by positivity : (0:ℝ)<W) hδ
      (show ‖w‖^2 ∈ Icc 0 (1-δ) from ⟨sq_nonneg _,hz⟩)
    apply le_add_of_le_of_nonneg _ (Real.exp_pos _).le
    rw [Real.exp_le_exp,neg_mul,neg_le_neg_iff]
    exact mul_le_of_le_one_right (sub_nonneg.mpr hε'.le)
      ((div_le_one hp).mpr ((Nat.cast_le.mpr hl).trans
        (((div_le_iff₀ (by positivity)).mp hW).trans hle)))
  obtain ⟨D,hD,h'⟩ := fill_short hδ m hC F (fun _ _ _ ↦ by unfold F; positivity) hs h
  exact ⟨D,hD,b,hb,h'⟩

end NHBandPoisson
