module

public import NHBandPoisson.OpenPathCompensatedCoercivity
public import NHBandPoisson.GibbsFiniteness

/-! Finite positive partition functions for globally controlled log tilts
of the compensated open potential. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal BigOperators

namespace NHBandPoisson

theorem measurable_openPathCompensatedEnergy (q r : ℝ) (n : ℕ) :
    Measurable (openPathCompensatedEnergy (n := n) q r) := by
  unfold openPathCompensatedEnergy openPathFlatLineEnergy openPathPotential openPathVertexRatio
    openPathVertexLeft openPathVertexRight ratioEnergy
  fun_prop

def openPathCompensatedGibbsWeight {n : ℕ} (q r W : ℝ) (H : (Fin (n + 1) → ℝ) → ℝ)
    (y : Fin (n + 1) → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-W * openPathCompensatedEnergy q r y + H y))

theorem measurable_openPathCompensatedGibbsWeight {n : ℕ} (q r W : ℝ)
    {H : (Fin (n + 1) → ℝ) → ℝ} (hH : Measurable H) :
    Measurable (openPathCompensatedGibbsWeight q r W H) :=
  ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    (((measurable_openPathCompensatedEnergy q r n).const_mul (-W)).add hH))

theorem openPathCompensatedEnergy_ge_sum_abs_sub {q r : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 2 / 3)
    (hr : 0 ≤ r) (hr' : r ≤ 2 / 3) {n : ℕ} (y : Fin (n + 1) → ℝ) :
    ((1 - 3 * q / 2) / 198) * ((∑ i, |y i|) - ((n + 1 : ℕ) : ℝ) / 4) ≤
      openPathCompensatedEnergy q r y := by
  let C := (1 - 3 * q / 2) / 198
  have hC : 0 ≤ C := by unfold C; linarith only [hq']
  have h (t : ℝ) : |t| - 1 / 4 ≤ min (t ^ 2) |t| := by
    apply le_min
    · nlinarith only [sq_nonneg (|t| - 1 / 2), sq_abs t]
    · linarith
  refine (mul_le_mul_of_nonneg_left ?_ hC).trans (openPathCompensatedEnergy_coercive hq hq' hr hr' y)
  have he := Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ h (y j))
  simpa only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one_div] using he

theorem openPathCompensatedGibbsWeight_lintegral_ne_top {q r W L : ℝ} (hq : 0 ≤ q) (hq' : q < 2 / 3)
    (hr : 0 ≤ r) (hr' : r ≤ 2 / 3) (hW : 0 ≤ W) {n : ℕ}
    {H : (Fin (n + 1) → ℝ) → ℝ} (hLip : ∀ y, H y - H 0 ≤ L * ∑ i, |y i|)
    (hGap : L < W * ((1 - 3 * q / 2) / 198)) :
    (∫⁻ x, openPathCompensatedGibbsWeight q r W H x) ≠ ∞ := by
  let C := (1 - 3 * q / 2) / 198
  let a := W * C - L
  let M : ℝ := (n + 1 : ℕ)
  let b := W * C * M / 4 + H 0
  have ha : 0 < a := sub_pos.mpr hGap
  have hUpper (x : Fin (n + 1) → ℝ) :
      openPathCompensatedGibbsWeight q r W H x ≤
        ENNReal.ofReal (Real.exp b) * ENNReal.ofReal (Real.exp (-(a * ∑ i, |x i|))) := by
    unfold openPathCompensatedGibbsWeight
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have hE := mul_le_mul_of_nonneg_left (openPathCompensatedEnergy_ge_sum_abs_sub hq hq'.le hr hr' x) hW
    change W * (C * ((∑ i, |x i|) - M / 4)) ≤ _ at hE
    unfold a b
    linarith only [hE, hLip x]
  have hm : Measurable (fun x : Fin (n + 1) → ℝ ↦ ENNReal.ofReal (Real.exp (-(a * ∑ i, |x i|)))) := by
    fun_prop
  refine ((lintegral_mono hUpper).trans_lt ?_).ne
  rw [lintegral_const_mul _ hm]
  exact (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (lintegral_exp_neg_abs_sum_ne_top (n + 1) ha)).lt_top

theorem openPathCompensatedGibbsWeight_lintegral_pos {n : ℕ} (q r W : ℝ)
    {H : (Fin (n + 1) → ℝ) → ℝ} (hH : Measurable H) :
    0 < ∫⁻ x, openPathCompensatedGibbsWeight q r W H x := by
  rw [lintegral_pos_iff_support (measurable_openPathCompensatedGibbsWeight q r W hH)]
  have hS : Function.support (openPathCompensatedGibbsWeight q r W H) = Set.univ := by
    ext x
    exact iff_of_true (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' (Set.mem_univ _)
  rw [hS]
  exact pos_iff_ne_zero.mpr (NeZero.ne _)

end NHBandPoisson
