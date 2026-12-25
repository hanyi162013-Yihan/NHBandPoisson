module

public import NHBandPoisson.PoissonColumnFixedTransfer
public import NHBandPoisson.PoissonColumnSharpTransfer

/-! Section 6.2, (6.8), with a fixed minimum path length. The factor
3/32 comes from the three-halves power in the comparison of endpoint
shifts. The two terms have distinct geometric origins. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {δ ε : ℝ}


/-- The single-block version of the endpoint estimate after both shifts
have been removed, including the exceptional contribution. -/
theorem poisson_completed_block_ratio (hδ : 0 < δ) (hδ' : δ < 1)
    (hε : 0 < ε) (hε' : ε < 3/32) :
    ∃ m : ℕ, 2 ≤ m ∧ ∃ C > 0, ∃ b > 0, ∀ᶠ W : ℕ in atTop,
    ∀ n : ℕ, m ≤ n → n ≤ W^2 → ∀ w ∈ bulk δ, ∀ i : Site W n, revisedCoreEnd i.1 →
    ∀ k : Fin n,
    (∫⁻ X, ENNReal.ofReal (revisedCoreBlockQuot i k (revisedCoreCompletion w X))
      ∂openMatrixLaw W n) ≤ ENNReal.ofReal (C *
        (Real.exp (-(3/32-ε)*poissonColumnTime i k w) + Real.exp (-b*W))) := by
  obtain ⟨A,hA,h⟩ := poisson_sharp_transfer_block hδ hδ' hε hε'
  obtain ⟨m,hm,K,hK,b,hb,h₁⟩ := poisson_column_fixed_transfer hδ hδ'
  refine ⟨m,hm,K*(K*(A+1)),by positivity,b,hb,?_⟩
  filter_upwards [h,h₁] with W hW hT n hn hn' w hz i hi k
  exact hT n hn hn' w hz i hi k A hA _ _ (Or.inr rfl)
    (hW n (hm.trans hn) hn' w hz i k)

/-- For the window of (6.8), keep the ordinary decay and the exponentially
rare failure of the direction estimate as separate terms. -/
theorem poisson_equation_6_8_two_terms (hδ : 0 < δ) (hδ' : δ < 1)
    (hε : 0 < ε) (hε' : ε < 3/32) :
    ∃ m : ℕ, 2 ≤ m ∧ ∃ C > 0, ∃ b > 0, ∀ᶠ W : ℕ in atTop,
    ∀ n : ℕ, m ≤ n → n ≤ W^2 → ∀ w ∈ bulk δ, ∀ i : Site W n, revisedCoreEnd i.1 →
    ∀ k : Fin n, ∀ l : ℕ, (∀ a ∈ revisedCoreBlocks k, l ≤ openBlockDistance i.1 a) →
    let F := fun X ↦ ‖revisedCoreInverseWindow i k (revisedCoreCompletion w X)‖
    Integrable F (openMatrixLaw W n) ∧
    (∫ X, F X ∂openMatrixLaw W n) ≤ C * Real.sqrt W *
      (Real.exp (-(3/32-ε)*((l:ℝ)/probeRatioScale W (‖w‖^2))) + Real.exp (-b*W)) := by
  obtain ⟨A,hA,h⟩ := poisson_sharp_transfer_window hδ hδ' hε hε'
  obtain ⟨m,hm,K,hK,b,hb,h₁⟩ := poisson_column_fixed_transfer hδ hδ'
  refine ⟨m,hm,3 * Real.sqrt 3 * (K*(K*(A+1))),by positivity,b,hb,?_⟩
  filter_upwards [h,h₁] with W hW hT n hn hn' w hz i hi k l hl
  have ht := hT n hn hn' w hz i hi k A hA _ (revisedCoreWindowQuot i k) (Or.inl rfl)
    (hW n (hm.trans hn) hn' w hz i k l hl)
  have hx := poisson_column_completion_mean (Nat.zero_lt_of_lt i.2.isLt)
    w i k (by positivity) ht
  exact ⟨hx.1,hx.2.trans_eq (by ring)⟩

private theorem completion_decay {w q a b d x : ℝ} (hw : 0 < w)
    (hδ : 0 < δ) (hq : q ∈ Icc 0 (1-δ)) (hx : 0 ≤ x) (hx' : x ≤ w^2)
    (hd : 0 < d) (h₁ : d ≤ a) (h₂ : d ≤ b) :
    Real.exp (-a*(x / probeRatioScale w q)) + Real.exp (-b*w) ≤
      2 * Real.exp (-(d/w)*x) := by
  obtain ⟨hs,_,hs'⟩ := probeRatioScale_bounds hw hδ hq
  rw [two_mul]
  apply add_le_add <;> apply Real.exp_le_exp.mpr
  · have he := mul_le_mul h₁ (div_le_div_of_nonneg_left hx hs hs')
      (div_nonneg hx hw.le) (hd.le.trans h₁)
    rw [neg_mul,neg_mul,neg_le_neg_iff,show d/w*x = d*(x/w) by ring]
    exact he
  · have he := (mul_le_mul_of_nonneg_left hx' hd.le).trans
      (mul_le_mul_of_nonneg_right h₂ (sq_nonneg w))
    field_simp
    nlinarith only [he]

/-- Pure exponential (6.8), with a lower cutoff independent of W. -/
theorem poisson_equation_6_8_fixed (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ m : ℕ, 2 ≤ m ∧ ∃ C > 0, ∃ d > 0, ∀ᶠ W : ℕ in atTop,
    ∀ n : ℕ, m ≤ n → n ≤ W^2 → ∀ w ∈ bulk δ, ∀ i : Site W n, revisedCoreEnd i.1 →
    ∀ k : Fin n, ∀ l : ℕ, (∀ a ∈ revisedCoreBlocks k, l ≤ openBlockDistance i.1 a) →
    let F := fun X ↦ ‖revisedCoreInverseWindow i k (revisedCoreCompletion w X)‖
    Integrable F (openMatrixLaw W n) ∧
    (∫ X, F X ∂openMatrixLaw W n) ≤ C * Real.sqrt W * Real.exp (-(d/W)*(l:ℝ)) := by
  obtain ⟨m,hm,C,hC,b,hb,h⟩ := poisson_equation_6_8_two_terms hδ hδ'
    (show (0:ℝ)<1/32 by norm_num) (by norm_num)
  let d := min (3/32-1/32:ℝ) b
  have hd : 0 < d := lt_min (by norm_num) hb
  refine ⟨m,hm,2*C,by positivity,d,hd,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with W hW hw n hn hn' w hz i hi k l hl
  have he := hW n hn hn' w hz i hi k l hl
  have h₁ := hl k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl rfl⟩)
  unfold openBlockDistance at h₁
  have hl' : (l:ℝ) ≤ (W:ℝ)^2 := by exact_mod_cast (show l ≤ W^2 by omega)
  have hd' := completion_decay (by positivity : 0 < (W:ℝ)) hδ
    (show ‖w‖^2 ∈ Icc 0 (1-δ) from ⟨sq_nonneg _,hz⟩) (Nat.cast_nonneg l) hl'
    hd (min_le_left _ _) (min_le_right _ _)
  exact ⟨he.1,he.2.trans ((mul_le_mul_of_nonneg_left hd' (by positivity)).trans_eq (by ring))⟩

end NHBandPoisson

