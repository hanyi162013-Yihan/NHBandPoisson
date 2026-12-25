module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-! The three-phase scalar ordinary factor suppresses large
angular increments in the absolute radial integral. -/

@[expose] public noncomputable section

namespace NHBandPoisson

def crossoverRankOneAngularFactor (p x : ℝ) : ℂ :=
  (Complex.exp ((p:ℂ)*Complex.I)+1+Complex.exp (-(x:ℂ)*Complex.I))/3

theorem crossoverRankOneAngularFactor_normSq (p x : ℝ) :
    ‖crossoverRankOneAngularFactor p x‖^2=
      (3+2*(Real.cos p+Real.cos x+Real.cos (p+x)))/9 := by
  rw [← Complex.normSq_eq_norm_sq]
  unfold crossoverRankOneAngularFactor
  rw [Complex.normSq_div,show Complex.normSq (3:ℂ)=9 by norm_num [Complex.normSq_apply],
    Complex.normSq_apply,Complex.add_re,Complex.add_re,Complex.add_im,Complex.add_im,
    Complex.one_re,Complex.one_im,Complex.exp_re,Complex.exp_re,Complex.exp_im,Complex.exp_im]
  simp only [neg_mul,Complex.neg_re,Complex.neg_im,Complex.mul_I_re,Complex.mul_I_im,
    Complex.ofReal_re,Complex.ofReal_im,neg_zero,Real.exp_zero,one_mul,Real.sin_neg,Real.cos_neg]
  have hP := Real.sin_sq_add_cos_sq p
  have hX := Real.sin_sq_add_cos_sq x
  rw [Real.cos_add]
  nlinarith only [hP,hX]

theorem norm_crossoverRankOneAngularFactor_le_one_sub (p x : ℝ) (hp : |p|≤Real.pi) (hx : |x|≤Real.pi) :
    ‖crossoverRankOneAngularFactor p x‖≤1-(2/(9*Real.pi^2))*(p^2+x^2) := by
  let r := (2/(9*Real.pi^2))*(p^2+x^2)
  have h₁ := Real.cos_le_one_sub_mul_cos_sq hp
  have h₂ := Real.cos_le_one_sub_mul_cos_sq hx
  have h₃ := Real.cos_le_one (p+x)
  have hBound : ‖crossoverRankOneAngularFactor p x‖^2≤1-2*r := by
    rw [crossoverRankOneAngularFactor_normSq]
    have hr : 2*r=(2/9)*(2/Real.pi^2*p^2+2/Real.pi^2*x^2) := by unfold r; ring
    rw [hr]
    linarith only [h₁,h₂,h₃]
  have hPos : 0≤1-r := by linarith only [hBound,sq_nonneg ‖crossoverRankOneAngularFactor p x‖]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hPos (by decide : (2:ℕ)≠0)).mp
    (hBound.trans (by nlinarith only [sq_nonneg r]))

theorem norm_crossoverRankOneAngularFactor_le_exp (p x : ℝ) (hp : |p|≤Real.pi) (hx : |x|≤Real.pi) :
    ‖crossoverRankOneAngularFactor p x‖≤Real.exp (-(2/(9*Real.pi^2))*(p^2+x^2)) := by
  refine (norm_crossoverRankOneAngularFactor_le_one_sub p x hp hx).trans ?_
  simpa only [neg_mul,sub_eq_add_neg,add_comm] using
    Real.add_one_le_exp (-((2/(9*Real.pi^2))*(p^2+x^2)))

/-- With radial size bounded below as a fraction of (q+R), one
obtains a uniform angular penalty before radial integration. -/
theorem norm_crossoverRankOneAngularRadial_pow_le {q R u β : ℝ} (T : ℂ) (n : ℕ)
    (hq : 0≤q) (hR : 0≤R) (hu : 0≤u) (hr : β*(q+R)≤R)
    (hT : ‖T‖≤1-u) :
    ‖(q:ℂ)+T*(R:ℂ)‖^n≤(q+R)^n*Real.exp (-((n:ℝ)*β*u)) := by
  have h₁ : ‖(q:ℂ)+T*(R:ℂ)‖≤(q+R)*(1-β*u) := by
    calc
      _ ≤ q+‖T‖*R := by
        simpa only [Complex.norm_real,Real.norm_of_nonneg hq,Real.norm_of_nonneg hR,norm_mul] using
          norm_add_le (q:ℂ) (T*(R:ℂ))
      _ ≤ q+(1-u)*R := add_le_add_right (mul_le_mul_of_nonneg_right hT hR) _
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right hr hu
        nlinarith only [h]
  have h₂ : ‖(q:ℂ)+T*(R:ℂ)‖≤(q+R)*Real.exp (-(β*u)) := h₁.trans
    (mul_le_mul_of_nonneg_left (by simpa only [sub_eq_add_neg,add_comm] using Real.add_one_le_exp (-(β*u)))
      (add_nonneg hq hR))
  have h := pow_le_pow_left₀ (norm_nonneg _) h₂ n
  rwa [mul_pow,← Real.exp_nat_mul,show (n:ℝ)*(-(β*u))=-((n:ℝ)*β*u) by ring] at h

theorem norm_crossoverRankOneAngularRadial_pow_le_regular
    {q R δ p x : ℝ} (n : ℕ) (hδ : 0<δ) (hq : 0≤q) (hBulk : q≤1-δ) (hR : δ/2≤R)
    (hp : |p|≤Real.pi) (hx : |x|≤Real.pi) :
    ‖(q:ℂ)+crossoverRankOneAngularFactor p x*(R:ℂ)‖^n≤
      (q+R)^n*Real.exp (-(n:ℝ)*(δ/(18*Real.pi^2))*(p^2+x^2)) := by
  have hR₀ : 0≤R := (half_pos hδ).le.trans hR
  have hδ₁ : δ≤1 := by linarith only [hq,hBulk]
  have hR₁ : δ/4*(q+R)≤R := by
    have h₁ := mul_le_mul_of_nonneg_left hBulk (by positivity : 0≤δ/4)
    have h₂ := mul_le_mul_of_nonneg_right hδ₁ hR₀
    nlinarith only [h₁,h₂,hR,sq_nonneg δ]
  have h := norm_crossoverRankOneAngularRadial_pow_le (β:=δ/4)
    (crossoverRankOneAngularFactor p x) n hq hR₀ (by positivity) hR₁
    (norm_crossoverRankOneAngularFactor_le_one_sub p x hp hx)
  convert h using 3 <;> ring

end NHBandPoisson
