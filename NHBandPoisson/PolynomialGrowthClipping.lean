module

public import NHBandPoisson.GaussianLipschitzExponentialMoment

/-! A continuous test of polynomial growth can be clipped by projecting
its argument onto a bounded interval, with a higher-moment error. -/

@[expose] public noncomputable section

open MeasureTheory

namespace NHBandPoisson

def symmetricRealClip (R x : ℝ) : ℝ := max (-R) (min x R)

theorem continuous_symmetricRealClip (R : ℝ) : Continuous (symmetricRealClip R) :=
  continuous_const.max (continuous_id.min continuous_const)

theorem abs_symmetricRealClip_le {R : ℝ} (hR : 0 ≤ R) (x : ℝ) :
    |symmetricRealClip R x| ≤ R := by
  unfold symmetricRealClip
  exact abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_right _ _)⟩

theorem symmetricRealClip_eq_of_abs_le {R x : ℝ} (h : |x| ≤ R) :
    symmetricRealClip R x = x := by
  unfold symmetricRealClip
  rw [min_eq_left (abs_le.mp h).2,max_eq_right (abs_le.mp h).1]

theorem abs_sub_comp_symmetricRealClip_le {g : ℝ → ℝ} {B R : ℝ} (hB : 0 ≤ B)
    (p : ℕ) (hR : 1 ≤ R) (hg : ∀ x, |g x| ≤ B*(1+|x|^p)) (x : ℝ) :
    |g x-g (symmetricRealClip R x)| ≤ (4*B/R)*|x|^(p+1) := by
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  by_cases hx : |x| ≤ R
  · rw [symmetricRealClip_eq_of_abs_le hx,sub_self,abs_zero]
    positivity
  have hx₁ : 1 ≤ |x| := hR.trans (le_of_not_ge hx)
  have hX := pow_le_pow_left₀ (abs_nonneg _) ((abs_symmetricRealClip_le hR₀.le x).trans
    (le_of_not_ge hx)) p
  have hclip := (hg (symmetricRealClip R x)).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hX) hB)
  have h₁ : (1:ℝ) ≤ |x|^p := one_le_pow₀ hx₁
  calc
    _ ≤ |g x|+|g (symmetricRealClip R x)| := abs_sub _ _
    _ ≤ 2*(B*(1+|x|^p)) := (add_le_add (hg x) hclip).trans_eq (by ring)
    _ ≤ 4*B*|x|^p := by
      have h := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2*B by positivity)
      linarith only [h]
    _ ≤ (4*B/R)*|x|^(p+1) := by
      rw [div_mul_eq_mul_div,pow_succ]
      apply (le_div_iff₀ hR₀).mpr
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_of_not_ge hx) (by positivity)

def clippedPolynomialGrowthTest {g : ℝ → ℝ} (hg : Continuous g) {B : ℝ} (hB : 0 ≤ B)
    (p : ℕ) (hBound : ∀ x, |g x| ≤ B*(1+|x|^p)) {R : ℝ} (hR : 0 ≤ R) :
    BoundedContinuousFunction ℝ ℝ :=
  ⟨⟨fun x ↦ g (symmetricRealClip R x),hg.comp (continuous_symmetricRealClip R)⟩,
    ⟨2*(B*(1+R^p)),fun x y ↦ by
      have hA (u : ℝ) : |g (symmetricRealClip R u)| ≤ B*(1+R^p) :=
        (hBound _).trans (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (pow_le_pow_left₀ (abs_nonneg _) (abs_symmetricRealClip_le hR u) p)) hB)
      rw [Real.dist_eq]
      exact (abs_sub _ _).trans ((add_le_add (hA x) (hA y)).trans_eq (by ring))⟩⟩

end NHBandPoisson
