module

public import NHBandPoisson.PathGibbsScore
public import NHBandPoisson.GibbsFiniteness

/-! The open-chain Gibbs potential is coercive in the free edge coordinates. -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace NHBandPoisson

theorem one_le_openPathVertexRatio {n : ℕ} (x : Fin n → ℝ) (b : Fin (n+1)) :
    1 ≤ openPathVertexRatio x b := by
  have hl : 0 ≤ openPathVertexLeft x b := Finset.sum_nonneg fun i _ ↦ by split <;> positivity
  have hr : 0 ≤ openPathVertexRight x b := Finset.sum_nonneg fun i _ ↦ by split <;> positivity
  unfold openPathVertexRatio
  linarith

theorem openPathPotential_lower {n : ℕ} (q : Fin (n+1) → ℝ) (x : Fin n → ℝ)
    (hq₀ : ∀ b, 0 ≤ q b) (hq₁ : ∀ b, q b ≤ 1) :
    (∑ i, |x i|) / 2 - (n+1 : ℝ)*(Real.log 3+1) ≤ openPathPotential q x := by
  let D (b : Fin (n+1)) := openPathVertexRatio x b
  let V (b : Fin (n+1)) := Real.log (D b)
  have hD (b : Fin (n+1)) : 0 < D b := openPathVertexRatio_pos _ _
  have hV (b : Fin (n+1)) : 0 ≤ V b := Real.log_nonneg (one_le_openPathVertexRatio _ _)
  have hL (b : Fin (n+1)) : 0 ≤ openPathVertexLeft x b := Finset.sum_nonneg fun i _ ↦ by split <;> positivity
  have hR (b : Fin (n+1)) : 0 ≤ openPathVertexRight x b := Finset.sum_nonneg fun i _ ↦ by split <;> positivity
  have hcoord (i : Fin n) : |x i| ≤ V i.castSucc + V i.succ := by
    have he₁ : Real.exp (x i) ≤ D i.castSucc := by
      dsimp only [D,openPathVertexRatio]
      rw [openPathVertexRight_castSucc]
      linarith only [hL i.castSucc]
    have he₂ : Real.exp (-x i) ≤ D i.succ := by
      dsimp only [D,openPathVertexRatio]
      rw [openPathVertexLeft_succ]
      linarith only [hR i.succ]
    have h₁ := Real.log_le_log (Real.exp_pos _) he₁
    have h₂ := Real.log_le_log (Real.exp_pos _) he₂
    rw [Real.log_exp] at h₁ h₂
    change x i ≤ V i.castSucc at h₁
    change -x i ≤ V i.succ at h₂
    rw [abs_le]
    constructor <;> linarith only [h₁,h₂,hV i.castSucc,hV i.succ]
  have hs : (∑ i, |x i|) ≤ 2 * ∑ b, V b := by
    have h₁ := Fin.sum_univ_castSucc V
    have h₂ := Fin.sum_univ_succ V
    have hh := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦ hcoord i)
    rw [Finset.sum_add_distrib] at hh
    linarith only [hh,h₁,h₂,hV 0,hV (Fin.last n)]
  have hloc (b : Fin (n+1)) : V b - (Real.log 3+1) ≤ ratioEnergy (q b) (D b) := by
    have hh : 0 ≤ q b * (3 / D b) := mul_nonneg (hq₀ b) (div_nonneg (by norm_num) (hD b).le)
    unfold ratioEnergy V
    rw [Real.log_div (hD b).ne' (by norm_num)]
    linarith only [hh, hq₁ b]
  have hsum := Finset.sum_le_sum (fun b (_ : b ∈ Finset.univ) ↦ hloc b)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hsum
  change _ ≤ ∑ b, ratioEnergy (q b) (D b)
  linarith only [hsum,hs]

/-- The Lebesgue partition function is finite once the energy slope
dominates that of the prefactor. -/
theorem openPathGibbsWeight_lintegral_ne_top {n : ℕ} (q : Fin (n+1) → ℝ)
    (hq₀ : ∀ b, 0 ≤ q b) (hq₁ : ∀ b, q b ≤ 1) {W L : ℝ} (hW : 0 ≤ W) (hgap : L < W/2)
    {H : (Fin n → ℝ) → ℝ}
    (hLip : ∀ x, H x - H 0 ≤ L * ∑ i, |x i|) :
    (∫⁻ x, openPathGibbsWeight q W H x) ≠ ∞ := by
  let K := W * (n+1 : ℝ) * (Real.log 3+1) + H 0
  let a := W/2-L
  have ha : 0 < a := sub_pos.mpr hgap
  have hupper (x : Fin n → ℝ) : openPathGibbsWeight q W H x ≤
      ENNReal.ofReal (Real.exp K) * ENNReal.ofReal (Real.exp (-(a * ∑ i, |x i|))) := by
    have hE := mul_le_mul_of_nonneg_left (openPathPotential_lower q x hq₀ hq₁) hW
    unfold openPathGibbsWeight
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr _)
    dsimp only [K,a]
    linarith only [hE,hLip x]
  have hm : Measurable (fun x : Fin n → ℝ ↦ ENNReal.ofReal (Real.exp (-(a * ∑ i, |x i|)))) := by
    fun_prop
  refine ((lintegral_mono hupper).trans_lt ?_).ne
  rw [lintegral_const_mul _ hm]
  exact (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (lintegral_exp_neg_abs_sum_ne_top n ha)).lt_top

theorem openPathGibbsWeight_lintegral_pos {n : ℕ} (q : Fin (n+1) → ℝ) (W : ℝ)
    {H : (Fin n → ℝ) → ℝ} (hH : Measurable H) :
    0 < ∫⁻ x, openPathGibbsWeight q W H x := by
  have hs : Function.support (openPathGibbsWeight q W H) = univ := by
    ext x
    have h := ENNReal.ofReal_pos.mpr (Real.exp_pos (-W * openPathPotential q x + H x))
    simp [Function.mem_support, (ne_of_gt h : openPathGibbsWeight q W H x ≠ 0)]
  rw [lintegral_pos_iff_support (measurable_openPathGibbsWeight q W hH), hs]
  exact pos_iff_ne_zero.mpr (NeZero.ne _)

end NHBandPoisson
