module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-! A convex quartic envelope with quadratic growth above the cutoff. -/

@[expose] public noncomputable section

open Set

namespace NHBandPoisson

def ginibreQuarticConvexEnvelope (T x : ℝ) : ℝ :=
  let a := min (x^2) (T^2)
  2*a*x^2-a^2

theorem continuous_ginibreQuarticConvexEnvelope (T : ℝ) :
    Continuous (ginibreQuarticConvexEnvelope T) := by
  unfold ginibreQuarticConvexEnvelope
  fun_prop

private theorem quadratic_le_ginibreQuarticConvexEnvelope (T x a : ℝ) (ha : a≤T^2) :
    2*a*x^2-a^2≤ginibreQuarticConvexEnvelope T x := by
  unfold ginibreQuarticConvexEnvelope
  dsimp only
  rcases le_or_gt (x^2) (T^2) with h | h
  · rw [min_eq_left h]
    nlinarith [sq_nonneg (x^2-a)]
  · rw [min_eq_right h.le]
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (show 0≤2*x^2-T^2-a by linarith)]

theorem ginibreQuarticConvexEnvelope_nonneg (T x : ℝ) :
    0≤ginibreQuarticConvexEnvelope T x :=
  (show (0:ℝ)=2*0*x^2-0^2 by ring).le.trans
    (quadratic_le_ginibreQuarticConvexEnvelope T x 0 (sq_nonneg T))

theorem ginibreQuarticConvexEnvelope_le_quartic (T x : ℝ) :
    ginibreQuarticConvexEnvelope T x≤x^4 := by
  let a := min (x^2) (T^2)
  change 2*a*x^2-a^2≤x^4
  nlinarith [sq_nonneg (x^2-a)]

theorem ginibreQuarticConvexEnvelope_le_quadratic (T x : ℝ) :
    ginibreQuarticConvexEnvelope T x≤2*T^2*x^2 := by
  let a := min (x^2) (T^2)
  have ha : a≤T^2 := min_le_right _ _
  change 2*a*x^2-a^2≤2*T^2*x^2
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg x),sq_nonneg a]

theorem min_quartic_quadratic_le_ginibreQuarticConvexEnvelope (T x : ℝ) :
    min (x^4) (T^2*x^2) ≤ ginibreQuarticConvexEnvelope T x := by
  let a := min (x^2) (T^2)
  have ha : 0≤a := le_min (sq_nonneg _) (sq_nonneg _)
  have hb : a≤x^2 := min_le_left _ _
  have h : min (x^4) (T^2*x^2) = a*x^2 := by
    rcases le_or_gt (x^2) (T^2) with h | h
    · unfold a
      rw [min_eq_left h,show x^4=x^2*x^2 by ring,
        min_eq_left (mul_le_mul_of_nonneg_right h (sq_nonneg x))]
    · unfold a
      rw [min_eq_right h.le,show x^4=x^2*x^2 by ring,
        min_eq_right (mul_le_mul_of_nonneg_right h.le (sq_nonneg x))]
  rw [h]
  change a*x^2≤2*a*x^2-a^2
  nlinarith [mul_nonneg ha (sub_nonneg.mpr hb)]

theorem convexOn_ginibreQuarticConvexEnvelope (T : ℝ) :
    ConvexOn ℝ univ (ginibreQuarticConvexEnvelope T) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ u v hu hv hUV
  simp only [smul_eq_mul]
  let z := u*x+v*y
  let a := min (z^2) (T^2)
  have ha : 0≤a := le_min (sq_nonneg _) (sq_nonneg _)
  have hT : a≤T^2 := min_le_right _ _
  have hSq : z^2≤u*x^2+v*y^2 := by
    have hId : u*x^2+v*y^2-z^2=u*v*(x-y)^2 := by
      unfold z
      linear_combination -(u*x^2+v*y^2)*hUV
    rw [← sub_nonneg,hId]
    positivity
  calc
    ginibreQuarticConvexEnvelope T z = 2*a*z^2-a^2 := rfl
    _ ≤ 2*a*(u*x^2+v*y^2)-a^2 :=
      sub_le_sub_right (mul_le_mul_of_nonneg_left hSq (by positivity)) _
    _ = u*(2*a*x^2-a^2)+v*(2*a*y^2-a^2) := by
      linear_combination a^2*hUV
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (quadratic_le_ginibreQuarticConvexEnvelope T x a hT) hu)
      (mul_le_mul_of_nonneg_left (quadratic_le_ginibreQuarticConvexEnvelope T y a hT) hv)

end NHBandPoisson
