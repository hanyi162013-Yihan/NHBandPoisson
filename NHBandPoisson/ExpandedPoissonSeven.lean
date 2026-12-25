module

public import NHBandPoisson.ExpandedPoissonScale
public import NHBandPoisson.ExpandedPoissonDerivative

/-! Lemma 7.1 and equation (7.4) on the pointwise spectral law. The
constants are uniform in the spectral parameter, the length and the
choice of chart. The thresholds include equality. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace NHBandPoisson

open ExpandedPoisson

variable {δ : ℝ}

theorem poisson_lemma7_1_quantitative (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ C > 0, ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, W ≤ n → n ≤ W^2 →
      ∀ z ∈ bulk δ, ∀ j : Site W n,
        Integrable (B z) (M j z) ∧ (∫ p, B z p ∂M j z) ≤ C*W ∧
        ∀ A : ℝ, 1 ≤ A → U j z {p | B z p ≤ W / (1024*A^32)} ≤ ENNReal.ofReal (C/A) := by
  obtain ⟨D,hD,hm⟩ := derivative_first hδ hδ'
  obtain ⟨E,hE,ht⟩ := derivative_tail hδ hδ'
  refine ⟨max D E,lt_max_of_lt_left hD,?_⟩
  filter_upwards [hm,ht] with W h₁ h₂
  intro n hn hn' z hz j
  have hp (p : Marked W n) : 0 ≤ B z p := inv_nonneg.mpr (Real.sqrt_nonneg _)
  obtain ⟨hi,he⟩ := integral_of_nonneg_le (measurable_B z) hp (by positivity : 0 ≤ D*W)
    (h₁ n hn hn' z hz j)
  refine ⟨hi,he.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)),?_⟩
  intro A hA
  exact (h₂ n hn hn' z hz j A hA).trans (ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right (le_max_right _ _) (zero_le_one.trans hA)))

/-- The small threshold works for every width beyond one common cutoff,
including all smaller thresholds and all bulk points. -/
theorem poisson_lemma7_1_pointwise (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ C > 0, ∃ W₀ : ℕ, ∀ ε > 0, ∃ b > 0, ∀ W n : ℕ, W₀ ≤ W → W ≤ n → n ≤ W^2 →
      ∀ z ∈ bulk δ, ∀ j : Site W n,
        Integrable (B z) (M j z) ∧ (∫ p, B z p ∂M j z) ≤ C*W ∧
        ∀ t ∈ Icc (0:ℝ) b, U j z {p | B z p ≤ t*W} ≤ ENNReal.ofReal ε := by
  obtain ⟨C,hC,h⟩ := poisson_lemma7_1_quantitative hδ hδ'
  obtain ⟨W₀,hW₀⟩ := eventually_atTop.mp h
  refine ⟨C,hC,W₀,?_⟩
  intro ε hε
  let A := max 1 (C/ε)
  have hA : 1 ≤ A := le_max_left _ _
  have ha := zero_lt_one.trans_le hA
  refine ⟨(1024*A^32)⁻¹,by positivity,?_⟩
  intro W n hW hn hn' z hz j
  obtain ⟨hi,hm,ht⟩ := hW₀ W hW n hn hn' z hz j
  refine ⟨hi,hm,?_⟩
  intro t h
  have he : t*W ≤ W/(1024*A^32) :=
    (mul_le_mul_of_nonneg_right h.2 (Nat.cast_nonneg _)).trans_eq (inv_mul_eq_div _ _)
  have hε' : C/A ≤ ε := (div_le_iff₀ ha).mpr (by
    rw [mul_comm]
    exact (div_le_iff₀ hε).mp (le_max_right _ _))
  exact (measure_mono (fun _ hp ↦ le_trans hp he)).trans
    ((ht A hA).trans (ENNReal.ofReal_le_ofReal hε'))

/-- Equation (7.4) for every positive width. The scaled shift has a uniform
exponential tail, and in range (i) the scale is eventually one. -/
theorem poisson_equation_7_4 (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ c>0, ∃ C>0,
      (∀ᶠ W : ℕ in atTop, ∀ n : ℕ, W ≤ n → n ≤ W^2 → shiftScale c W n = 1) ∧
      ∀ᶠ n : ℕ in atTop, ∀ W : ℕ, 0<W →
        1 ≤ shiftScale c W n ∧ shiftScale c W n ≤ C*Real.log (2*n) ∧
        ∀ z ∈ bulk δ, ∀ i : Site W n,
        Integrable (fun p ↦ Real.log (1 + probeOpenShift i z p)) (probeExteriorLaw i) ∧
        (∫ p, Real.log (1 + probeOpenShift i z p) ∂probeExteriorLaw i) ≤
          C + Real.log (shiftScale c W n) ∧
        ∀ t : ℝ, 0 ≤ t → U i z {p | t ≤ shift z p / shiftScale c W n} ≤
          ENNReal.ofReal (C * Real.exp (-t/2)) := by
  obtain ⟨c,hc,D,hD,hd⟩ := exterior_shift hδ hδ'.le
  obtain ⟨E,hE,R,hR,he⟩ := U_shift_tail hδ hδ'
  let C := max (1/Real.log 2 + 3/c) (max D E)
  have hD' : D ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hE' : E ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨c,hc,C,hD.trans_le hD',?_,?_⟩
  · filter_upwards [eventually_gt_atTop 0,shiftScale_short hc] with W hW h n hn hn'
    exact h n (hW.trans_le hn) hn'
  filter_upwards [eventually_ge_atTop R,hd] with n hn h
  intro W hW
  have hn' := hR.trans_le hn
  have hL : 0 ≤ Real.log (2*n) := Real.log_nonneg (by
    have : (1:ℝ) ≤ n := by exact_mod_cast hn'
    linarith)
  have hs := shiftScale_one c W n
  refine ⟨hs,(shiftScale_bound hc hn' W).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hL),?_⟩
  intro z hz i
  obtain ⟨hi,hm⟩ := exterior_log_le (c:=c) hW hδ z hz i hD.le (fun hl ↦ h W hW hl z hz i)
  refine ⟨hi,hm.trans (add_le_add_left hD' _),?_⟩
  intro t ht
  have sub : {p : Marked W n | t ≤ shift z p / shiftScale c W n} ⊆ {p | t ≤ shift z p} :=
    fun _ hp ↦ (le_mul_of_one_le_right ht hs).trans ((le_div_iff₀ (zero_lt_one.trans_le hs)).mp hp)
  exact (measure_mono sub).trans ((he W n hW hn z hz i t).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hE' (Real.exp_pos _).le)))

end NHBandPoisson
