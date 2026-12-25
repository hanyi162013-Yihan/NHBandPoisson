module

public import NHBandPoisson.RevisedOpenCofactor
public import Mathlib.Tactic.FieldSimp

/-! The local edge matrices from (2.8) in forward edge coordinates.
The estimates use a common error for the three shares and the fraction
of unforced rows. No regularity is needed for positivity. -/

@[expose] public noncomputable section

namespace NHBandPoisson.RevisedOpen

/-- The two adjacent shares are p and s. The coefficient L is q times
the spectral multiplier. The two oriented increments enter with opposite signs. -/
def edgeBlock (p s L : ℝ) : Block :=
  ⟨p + (L-1)*p^2, (1-L)*p*s, s + (L-1)*s^2⟩

theorem edgeBlock_quadratic (p s L x y : ℝ) :
    let B := edgeBlock p s L
    B.a * x^2 + 2 * B.b * x * y + B.c * y^2 =
      p * x^2 + s * y^2 - (-p*x+s*y)^2 + L * (-p*x+s*y)^2 := by
  simp only [edgeBlock]
  ring

theorem edgeBlock_positive {p s L : ℝ} (hp : 0 ≤ p) (hs : 0 ≤ s) (hps : p+s ≤ 1)
    (hL : 0 ≤ L) : (edgeBlock p s L).positive := by
  simp only [Block.positive, edgeBlock]
  refine ⟨?_,?_,?_⟩
  · nlinarith [mul_nonneg hL (sq_nonneg p)]
  · nlinarith [mul_nonneg hL (sq_nonneg s)]
  · rw [← sub_nonneg]
    rw [show (p + (L-1)*p^2) * (s + (L-1)*s^2) - ((1-L)*p*s)^2 =
      (p*s)*((1-(p+s))+L*(p+s)) by ring]
    exact mul_nonneg (mul_nonneg hp hs)
      (add_nonneg (sub_nonneg.mpr hps) (mul_nonneg hL (add_nonneg hp hs)))

private theorem edgeBlock_margin {p s L δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hp : |p - 1/3| ≤ δ / 48) (hs : |s - 1/3| ≤ δ / 48)
    (hL : 0 ≤ L) (hL' : L ≤ 4 / δ) :
    1/16 ≤ p + (L-1)*p^2 - |(1-L)*p*s| := by
  obtain ⟨hp₁,hp₂⟩ := abs_le.mp hp
  obtain ⟨hs₁,hs₂⟩ := abs_le.mp hs
  have hp' : 1/4 ≤ p := by linarith
  have hp0 : 0 ≤ p := by linarith
  have hs0 : 0 ≤ s := by linarith
  rw [abs_mul, abs_mul, abs_of_nonneg hp0, abs_of_nonneg hs0]
  have h₀ : 1/16 ≤ p * (1/4) := by linarith
  by_cases hl : L ≤ 1
  · rw [abs_of_nonneg (sub_nonneg.mpr hl)]
    rw [show p + (L-1)*p^2 - (1-L)*p*s = p * (1 - (p+s) + L*(p+s)) by ring]
    exact h₀.trans (mul_le_mul_of_nonneg_left
      (by linarith [mul_nonneg hL (add_nonneg hp0 hs0)]) hp0)
  · rw [abs_of_nonpos (by linarith : 1 - L ≤ 0)]
    rw [show p + (L-1)*p^2 - -(1-L)*p*s = p * (1 - (L-1)*(s-p)) by ring]
    have hd : (L-1)*(s-p) ≤ (L-1)*(δ/24) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have ht := (le_div_iff₀ hδ).mp hL'
    exact h₀.trans (mul_le_mul_of_nonneg_left (by linarith) hp0)

theorem edgeBlock_dominant {p s L δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hp : |p - 1/3| ≤ δ / 48) (hs : |s - 1/3| ≤ δ / 48)
    (hL : 0 ≤ L) (hL' : L ≤ 4 / δ) :
    (edgeBlock p s L).dominant (1/16) := by
  refine ⟨edgeBlock_margin hδ hδ' hp hs hL hL', ?_⟩
  simpa only [edgeBlock, mul_right_comm (1-L) s p] using edgeBlock_margin hδ hδ' hs hp hL hL'

/-- Fractional normalization of the multiplier 3 W p_ii / a_i. -/
def beta (x t : ℝ) : ℝ := 3 * x / t

theorem beta_rows {W a : ℕ} (x : ℝ) :
    beta x ((a : ℝ) / W) = 3 * W * x / a := by
  unfold beta
  rw [div_div_eq_mul_div]
  ring

theorem beta_estimates {δ q τ x t : ℝ} (hδ : 0 < δ) (hq : 0 ≤ q)
    (hbulk : δ ≤ 1 - q) (hτ : τ ≤ δ / 48)
    (hx : |x - 1/3| ≤ τ) (ht : |t - (1-q)| ≤ τ) :
    0 ≤ beta x t ∧ beta x t ≤ 4/δ ∧ |beta x t - (1-q)⁻¹| ≤ 8*τ/δ^2 := by
  obtain ⟨hx₁,hx₂⟩ := abs_le.mp hx
  obtain ⟨ht₁,ht₂⟩ := abs_le.mp ht
  have ht' : δ/2 ≤ t := by linarith
  have htpos : 0 < t := by linarith
  have hqpos : 0 < 1-q := by linarith
  unfold beta
  refine ⟨div_nonneg (by linarith) htpos.le, ?_, ?_⟩
  · rw [div_le_div_iff₀ htpos hδ]
    nlinarith
  have he : 3*x/t - (1-q)⁻¹ = (3*(x-1/3)*(1-q) - (t-(1-q))) / (t*(1-q)) := by
    field_simp
    ring
  rw [he,abs_div,abs_of_pos (mul_pos htpos hqpos)]
  have hn : |3*(x-1/3)*(1-q) - (t-(1-q))| ≤ 4*τ := by
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos hqpos]
    linarith [mul_le_of_le_one_right (abs_nonneg (x-1/3)) (by linarith : 1-q ≤ 1)]
  have hd : δ^2/2 ≤ t*(1-q) := by
    nlinarith [mul_le_mul ht' hbulk hδ.le htpos.le]
  calc
    _ ≤ (4*τ)/(δ^2/2) := (div_le_div_of_nonneg_right hn (mul_pos htpos hqpos).le).trans
        (div_le_div_of_nonneg_left ((abs_nonneg _).trans hn) (by positivity) hd)
    _ = _ := by ring

theorem edgeBlock_cutoff {p s x t q δ τ : ℝ} (hδ : 0 < δ) (hq : 0 ≤ q)
    (hbulk : δ ≤ 1 - q) (hτ : τ ≤ δ / 48)
    (hp : |p - 1/3| ≤ τ) (hs : |s - 1/3| ≤ τ)
    (hx : |x - 1/3| ≤ τ) (ht : |t - (1-q)| ≤ τ) :
    (edgeBlock p s (q * beta x t)).dominant (1/16) ∧
      |beta x t - (1-q)⁻¹| ≤ 8*τ/δ^2 := by
  obtain ⟨hb,hb',he⟩ := beta_estimates hδ hq hbulk hτ hx ht
  exact ⟨edgeBlock_dominant hδ (by linarith) (hp.trans hτ) (hs.trans hτ)
    (mul_nonneg hq hb) ((mul_le_of_le_one_left hb (by linarith)).trans hb'), he⟩

end NHBandPoisson.RevisedOpen
