module

public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import Mathlib.Tactic

/-! The products over nonconstant cycle modes used in the exclusion
and normalization estimates in §12.1 of arXiv:2612.04018. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

def cycleAveragingFourierValue (L j : ℕ) : ℝ :=
  (1+2*Real.cos (2*Real.pi*j/L))/3

theorem cycleAveragingFourierValue_mem (L j : ℕ) :
    -(1/3:ℝ) ≤ cycleAveragingFourierValue L j ∧ cycleAveragingFourierValue L j ≤ 1 := by
  unfold cycleAveragingFourierValue
  constructor <;> linarith [Real.neg_one_le_cos (2*Real.pi*j/L), Real.cos_le_one (2*Real.pi*j/L)]

theorem one_sub_cycleAveragingFourierValue_pos {L j : ℕ} (hj : 0 < j) (hjL : j < L) :
    0 < 1 - cycleAveragingFourierValue L j := by
  let θ := 2*Real.pi*j/L
  have hL : 0 < (L:ℝ) := by exact_mod_cast (hj.trans hjL)
  have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
  have hjL' : (j:ℝ) < L := by exact_mod_cast hjL
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hθ' : θ < 2*Real.pi := by
    exact (div_lt_iff₀ hL).mpr (mul_lt_mul_of_pos_left hjL' (by positivity))
  have hcos : Real.cos θ < 1 := lt_of_le_of_ne (Real.cos_le_one _) fun h ↦
    hθ.ne' ((Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos]) hθ').mp h)
  change 0 < 1 - (1+2*Real.cos θ)/3
  linarith

theorem prod_one_sub_cycleAveragingFourierValue (m : ℕ) :
    (∏ j ∈ Finset.range m, (1 - cycleAveragingFourierValue (m+1) (j+1))) =
      ((m+1:ℕ):ℝ)^2 / 3^m := by
  let ζ := Complex.exp (2*(Real.pi:ℂ)*Complex.I/((m+1:ℕ):ℂ))
  have hζ : IsPrimitiveRoot ζ (m+1) := Complex.isPrimitiveRoot_exp _ (Nat.succ_ne_zero _)
  have hMode (j : ℕ) :
      1 - cycleAveragingFourierValue (m+1) (j+1) = ‖1-ζ^(j+1)‖^2/3 := by
    let θ : ℝ := 2*Real.pi*(j+1)/(m+1)
    have he : ζ^(j+1) = Complex.exp ((θ:ℂ)*Complex.I) := by
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul]
      congr 1
      dsimp [θ]
      push_cast
      ring
    rw [he,← Complex.normSq_eq_norm_sq]
    simp only [cycleAveragingFourierValue,Nat.cast_add,Nat.cast_one]
    change 1 - (1+2*Real.cos θ)/3 = _
    simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,
      Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  simp_rw [hMode]
  rw [Finset.prod_div_distrib,Finset.prod_pow,← norm_prod,hζ.prod_one_sub_pow_eq_order]
  have hN : ‖(m:ℂ)+1‖ = (m:ℝ)+1 := by
    simpa only [Nat.cast_add,Nat.cast_one] using Complex.norm_natCast (m+1)
  simp [hN,Nat.cast_add]

/-- The massive factor has a uniform positive margin on the whole cycle
for a center in a fixed smaller bulk disk. -/
theorem cycleAveraging_massive_factor_bounds {δ q : ℝ} (hδ : 0 < δ) (hq₀ : 0 ≤ q)
    (hq : q ≤ 1-δ) (L j : ℕ) :
    min (2/3:ℝ) (2*δ) ≤ 1 + (1-2*q)*cycleAveragingFourierValue L j ∧
      1 + (1-2*q)*cycleAveragingFourierValue L j ≤ 2 := by
  obtain ⟨hp₀,hp₁⟩ := cycleAveragingFourierValue_mem L j
  by_cases hb : 0 ≤ 1-2*q
  · constructor
    · apply (min_le_left _ _).trans
      have hl := mul_le_mul_of_nonneg_left hp₀ hb
      linarith
    · have hu := mul_le_mul_of_nonneg_left hp₁ hb
      linarith
  · have hb' : 1-2*q ≤ 0 := le_of_not_ge hb
    constructor
    · apply (min_le_right _ _).trans
      have hl := mul_le_mul_of_nonpos_left hp₁ hb'
      linarith
    · have hu := mul_le_mul_of_nonpos_left hp₀ hb'
      linarith

end NHBandPoisson
