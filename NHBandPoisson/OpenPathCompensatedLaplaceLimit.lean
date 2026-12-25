module

public import NHBandPoisson.OpenPathCompensatedGibbs
public import NHBandPoisson.OpenPathCompensatedTaylorScale
public import NHBandPoisson.NormalizedPositiveDensityLimit

/-! The nonlinear compensated Gibbs law has a Gaussian Laplace limit
at fixed chain length, with a uniform logarithmic prefactor bound. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology BigOperators Matrix ENNReal

namespace NHBandPoisson

def openPathCoercivityConstant (q : ℝ) : ℝ := (1 - 3 * q / 2) / 198

theorem openPathCoercivityConstant_pos {q : ℝ} (hq : q < 2 / 3) :
    0 < openPathCoercivityConstant q := by unfold openPathCoercivityConstant; linarith

def scaledOpenPathCompensatedDensity {n : ℕ} (q r W : ℝ)
    (H : (Fin (n + 1) → ℝ) → ℝ) (x : Fin (n + 1) → ℝ) : ℝ :=
  let y (i : Fin (n + 1)) := (Real.sqrt W)⁻¹ * x i
  Real.exp (-W * openPathCompensatedEnergy q r y + (H y - H 0))

theorem measurable_scaledOpenPathCompensatedDensity {n : ℕ} (q r W : ℝ)
    {H : (Fin (n + 1) → ℝ) → ℝ} (hH : Measurable H) :
    Measurable (scaledOpenPathCompensatedDensity q r W H) := by
  let S (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) := (Real.sqrt W)⁻¹ * x i
  have hS : Measurable S := .of_eval fun i ↦ (measurable_pi_apply i).const_mul _
  exact Real.measurable_exp.comp
    ((((measurable_openPathCompensatedEnergy q r n).comp hS).const_mul (-W)).add
      ((hH.comp hS).sub_const _))

def openPathLaplaceEnvelope {n : ℕ} (q : ℝ) (x : Fin (n + 1) → ℝ) : ℝ :=
  let C := openPathCoercivityConstant q
  Real.exp (C * ((n + 1 : ℕ) : ℝ) / 4) * Real.exp (-((C / 2) * ∑ i, |x i|))

theorem integrable_openPathLaplaceEnvelope {q : ℝ} (hq : q < 2 / 3) (n : ℕ) :
    Integrable (openPathLaplaceEnvelope (n := n) q) := by
  let C := openPathCoercivityConstant q
  let a := C / 2
  let F (x : Fin (n + 1) → ℝ) := Real.exp (-(a * ∑ i, |x i|))
  have ha : 0 < a := half_pos (openPathCoercivityConstant_pos hq)
  have hF : Measurable F := by unfold F; fun_prop
  have hI : Integrable F :=
    (integrable_toReal_of_lintegral_ne_top hF.ennreal_ofReal.aemeasurable
      (lintegral_exp_neg_abs_sum_ne_top (n + 1) ha)).congr
      (ae_of_all _ fun x ↦ ENNReal.toReal_ofReal (Real.exp_pos _).le)
  exact hI.const_mul _

theorem scaled_huber_eq {W : ℝ} (hWp : 0 < W) (x : ℝ) :
    W * min (((Real.sqrt W)⁻¹ * x) ^ 2) |(Real.sqrt W)⁻¹ * x| =
      min (x ^ 2) (Real.sqrt W * |x|) := by
  have hs : 0 < Real.sqrt W := Real.sqrt_pos.mpr hWp
  have hQ : W * (((Real.sqrt W)⁻¹ * x) ^ 2) = x ^ 2 := by
    rw [mul_pow, inv_pow, Real.sq_sqrt hWp.le]
    field_simp [hWp.ne']
  have hM : W * (Real.sqrt W)⁻¹ = Real.sqrt W := by
    calc
      _ = (Real.sqrt W) ^ 2 * (Real.sqrt W)⁻¹ :=
        congrArg (fun t ↦ t * (Real.sqrt W)⁻¹) (Real.sq_sqrt hWp.le).symm
      _ = _ := by field_simp [hs.ne']
  have hL : W * |(Real.sqrt W)⁻¹ * x| = Real.sqrt W * |x| := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hs), ← mul_assoc, hM]
  rw [mul_min_of_nonneg _ _ hWp.le, hQ, hL]

private theorem scaled_huber_ge {W : ℝ} (hW : 1 ≤ W) (x : ℝ) :
    min (x ^ 2) |x| ≤ W * min (((Real.sqrt W)⁻¹ * x) ^ 2) |(Real.sqrt W)⁻¹ * x| := by
  rw [scaled_huber_eq (zero_lt_one.trans_le hW)]
  have hS : 1 ≤ Real.sqrt W := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hW
  exact min_le_min le_rfl (le_mul_of_one_le_left (abs_nonneg _) hS)

theorem sum_abs_sub_quarter_le_sum_huber {n : ℕ} (x : Fin (n + 1) → ℝ) :
    (∑ i, |x i|) - ((n + 1 : ℕ) : ℝ) / 4 ≤ ∑ i, min ((x i) ^ 2) |x i| := by
  have h (i : Fin (n + 1)) : |x i| - 1 / 4 ≤ min ((x i) ^ 2) |x i| := by
    refine le_min ?_ (by linarith)
    nlinarith only [sq_nonneg (|x i| - 1 / 2), sq_abs (x i)]
  simpa only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one_div] using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ h i)

theorem scaledOpenPathCompensatedDensity_le_envelope {q r W L : ℝ}
    (hq : 0 ≤ q) (hq' : q < 2 / 3) (hr : 0 ≤ r) (hr' : r ≤ 2 / 3) (hW : 1 ≤ W)
    (hGap : L ≤ (openPathCoercivityConstant q / 2) * Real.sqrt W)
    {n : ℕ} {H : (Fin (n + 1) → ℝ) → ℝ} (hLip : ∀ y, |H y - H 0| ≤ L * ∑ i, |y i|)
    (x : Fin (n + 1) → ℝ) :
    scaledOpenPathCompensatedDensity q r W H x ≤ openPathLaplaceEnvelope q x := by
  let C := openPathCoercivityConstant q
  let s := Real.sqrt W
  let y (i : Fin (n + 1)) := s⁻¹ * x i
  let A := ∑ i, |x i|
  let B := ∑ i, min ((x i) ^ 2) |x i|
  have hC : 0 < C := openPathCoercivityConstant_pos hq'
  have hW₀ : 0 ≤ W := zero_le_one.trans hW
  have hs : 0 < s := Real.sqrt_pos.mpr (zero_lt_one.trans_le hW)
  have hE := mul_le_mul_of_nonneg_left (openPathCompensatedEnergy_coercive hq hq'.le hr hr' y) hW₀
  have hS : B ≤ W * ∑ i, min ((y i) ^ 2) |y i| := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ scaled_huber_ge hW (x i)
  have hE' : C * B ≤ W * openPathCompensatedEnergy q r y := by
    have h := mul_le_mul_of_nonneg_left hS hC.le
    change W * (C * ∑ i, min ((y i) ^ 2) |y i|) ≤ _ at hE
    linarith only [h, hE]
  have hB : A - ((n + 1 : ℕ) : ℝ) / 4 ≤ B := sum_abs_sub_quarter_le_sum_huber x
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hl : H y - H 0 ≤ (C / 2) * A := by
    have h := (le_abs_self _).trans (hLip y)
    have hb : L * s⁻¹ ≤ C / 2 := by
      rw [← div_eq_mul_inv]
      exact (div_le_iff₀ hs).mpr hGap
    simp only [y, abs_mul, abs_of_pos (inv_pos.mpr hs), ← Finset.mul_sum] at h
    exact h.trans ((by ring : L * (s⁻¹ * A) = (L * s⁻¹) * A).le.trans
      (mul_le_mul_of_nonneg_right hb hA))
  unfold openPathLaplaceEnvelope
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have ht := mul_le_mul_of_nonneg_left hB hC.le
  change -W * openPathCompensatedEnergy q r y + (H y - H 0) ≤
    C * ((n + 1 : ℕ) : ℝ) / 4 + -((C / 2) * A)
  linarith only [ht, hl, hE']

def openPathFlatGaussianWeight {n : ℕ} (q : ℝ) (x : Fin (n + 1) → ℝ) : ℝ :=
  Real.exp (-(x ⬝ᵥ (openPathFlatPrecision q n *ᵥ x)) / 2)

theorem measurable_openPathFlatGaussianWeight (q : ℝ) (n : ℕ) :
    Measurable (openPathFlatGaussianWeight (n := n) q) := by
  unfold openPathFlatGaussianWeight Matrix.mulVec dotProduct
  fun_prop

theorem tendsto_scaledOpenPathCompensatedDensity {n : ℕ} (q r L : ℝ)
    (W : ℕ → ℝ) (hW : ∀ k, 0 < W k) (hWidth : Tendsto W atTop atTop)
    (H : ℕ → (Fin (n + 1) → ℝ) → ℝ)
    (hLip : ∀ k y, |H k y - H k 0| ≤ L * ∑ i, |y i|) (x : Fin (n + 1) → ℝ) :
    Tendsto (fun k ↦ scaledOpenPathCompensatedDensity q r (W k) (H k) x)
      atTop (𝓝 (openPathFlatGaussianWeight q x)) := by
  let t (k : ℕ) := (Real.sqrt (W k))⁻¹
  let y (k : ℕ) (i : Fin (n + 1)) := t k * x i
  let A := ∑ i, |x i|
  have ht : Tendsto t atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hWidth)
  have hE := tendsto_scaled_openPathCompensatedEnergy q r x W hW hWidth
  have hH : Tendsto (fun k ↦ H k (y k) - H k 0) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (g := fun k ↦ L * (t k * A)) (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) ?_
    · have h := hLip k (y k)
      rw [Real.norm_eq_abs]
      have htk : 0 < t k := inv_pos.mpr (Real.sqrt_pos.mpr (hW k))
      simp only [y, abs_mul, abs_of_pos htk, ← Finset.mul_sum] at h
      exact h
    · have h := (ht.mul_const A).const_mul L
      simpa only [zero_mul, mul_zero] using h
  have hB := hE.neg.add hH
  have h := (Real.continuous_exp.tendsto _).comp hB
  simpa only [Function.comp_def, add_zero, neg_div, neg_mul, scaledOpenPathCompensatedDensity,
    openPathFlatGaussianWeight, y, t] using h

end NHBandPoisson
