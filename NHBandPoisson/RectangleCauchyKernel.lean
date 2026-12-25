module

public import NHBandPoisson.PlanarRectangleLayer
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! The Cauchy kernel integral of a rectangle. For an interior pole,
four logarithm branches on the sides account for one full turn. -/

@[expose] public section

open MeasureTheory Set

namespace NHBandPoisson

def planarRectangleBoundary (a b c d : ℝ) : Set ℂ :=
  planarClosedRectangle a b c d \ planarRectangle a b c d

noncomputable def horizontalRectSide (y x : ℝ) : ℂ := x+y*Complex.I
noncomputable def verticalRectSide (x y : ℝ) : ℂ := x+y*Complex.I

theorem continuous_horizontalRectSide (y : ℝ) : Continuous (horizontalRectSide y) :=
  Complex.continuous_ofReal.add_const _

theorem continuous_verticalRectSide (x : ℝ) : Continuous (verticalRectSide x) :=
  continuous_const.add (Complex.continuous_ofReal.mul continuous_const)

theorem horizontalRectSide_mem_boundary {a b c d x : ℝ} (hcd : c≤d)
    (hx : x∈Icc a b) (y : ℝ) (hy : y=c ∨ y=d) :
    horizontalRectSide y x∈planarRectangleBoundary a b c d := by
  rcases hy with h | h <;> subst y
  · exact ⟨by simpa [horizontalRectSide] using And.intro hx (show c≤c ∧ c≤d from ⟨le_rfl,hcd⟩),
      by simp [horizontalRectSide]⟩
  · exact ⟨by simpa [horizontalRectSide] using And.intro hx (show c≤d ∧ d≤d from ⟨hcd,le_rfl⟩),
      by simp [horizontalRectSide]⟩

theorem verticalRectSide_mem_boundary {a b c d y : ℝ} (hab : a≤b)
    (hy : y∈Icc c d) (x : ℝ) (hx : x=a ∨ x=b) :
    verticalRectSide x y∈planarRectangleBoundary a b c d := by
  rcases hx with h | h <;> subst x
  · exact ⟨by simpa [verticalRectSide] using And.intro (show a≤a ∧ a≤b from ⟨le_rfl,hab⟩) hy,
      by simp [verticalRectSide]⟩
  · exact ⟨by simpa [verticalRectSide] using And.intro (show a≤b ∧ b≤b from ⟨hab,le_rfl⟩) hy,
      by simp [verticalRectSide]⟩

noncomputable def rectangularBoundaryIntegral (f : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  (∫ x in a..b, f (horizontalRectSide c x)) -
    (∫ x in a..b, f (horizontalRectSide d x)) +
    Complex.I*(∫ y in c..d, f (verticalRectSide b y)) -
    Complex.I*(∫ y in c..d, f (verticalRectSide a y))

private theorem log_mul_I_of_re_pos {z : ℂ} (hz : 0<z.re) :
    Complex.log (Complex.I*z)=Complex.log Complex.I+Complex.log z := by
  have hne : z≠0 := fun h ↦ by simp [h] at hz
  apply Complex.log_mul Complex.I_ne_zero hne
  rw [Complex.arg_I]
  have hu := Complex.arg_le_pi_div_two_iff.mpr (Or.inl hz.le)
  have hl := Complex.neg_pi_lt_arg z
  exact ⟨by linarith [Real.pi_pos],by linarith⟩

private theorem intervalIntegral_affine_inverse {a b : ℝ} (u v k : ℂ)
    (hk : k≠0) (h : ∀ x∈uIcc a b, 0<(k*(u+(x:ℂ)*v)).re) :
    (∫ x in a..b, (u+(x:ℂ)*v)⁻¹*v)=
      Complex.log (k*(u+(b:ℂ)*v))-Complex.log (k*(u+(a:ℂ)*v)) := by
  have hn (x : ℝ) (hx : x∈uIcc a b) : u+(x:ℂ)*v≠0 := fun he ↦ by
    have hp := h x hx
    simp [he] at hp
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x hx
    have hs : k*(u+(x:ℂ)*v)∈Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl (h x hx))
    have ha : HasDerivAt (fun t : ℂ ↦ k*(u+t*v)) (k*v) (x:ℂ) := by
      simpa only [id_eq,one_mul] using
        (((hasDerivAt_id (x:ℂ)).mul_const v).const_add u).const_mul k
    have hd : (k*(u+(x:ℂ)*v))⁻¹*(k*v)=(u+(x:ℂ)*v)⁻¹*v := by
      rw [mul_inv_rev, mul_assoc, ← mul_assoc k⁻¹, inv_mul_cancel₀ hk, one_mul]
    simpa only [Function.comp_apply,hd] using
      ((Complex.hasDerivAt_log hs).comp (x:ℂ) ha).comp_ofReal
  · have hc : ContinuousOn (fun x : ℝ ↦ u+(x:ℂ)*v) (uIcc a b) :=
      (continuous_const.add (Complex.continuous_ofReal.mul_const _)).continuousOn
    exact ((hc.inv₀ hn).mul_const v).intervalIntegrable

private theorem rectangularBoundaryIntegral_inv_sub_of_mem {a b c d : ℝ}
    {w : ℂ} (hw : w∈planarRectangle a b c d) :
    rectangularBoundaryIntegral (fun z ↦ (z-w)⁻¹) a b c d=2*(Real.pi:ℂ)*Complex.I := by
  obtain ⟨⟨ha,hb⟩,⟨hc,hd⟩⟩ := mem_planarRectangle.mp hw
  let P (x y : ℝ) : ℂ := (x:ℂ)+(y:ℂ)*Complex.I-w
  have hBottom (x : ℝ) : 0<(Complex.I*P x c).re := by
    simp [P,Complex.mul_re,Complex.mul_im]
    linarith
  have hTop (x : ℝ) : 0<(-Complex.I*P x d).re := by
    simp [P,Complex.mul_re,Complex.mul_im]
    linarith
  have hRight (y : ℝ) : 0<(P b y).re := by simpa [P,Complex.mul_re] using sub_pos.mpr hb
  have hLeft (y : ℝ) : 0<(-P a y).re := by
    simp [P,Complex.mul_re]
    linarith
  have hH (x y : ℝ) : (y:ℂ)*Complex.I-w+(x:ℂ)*1=P x y := by unfold P; ring
  have hV (x y : ℝ) : (x:ℂ)-w+(y:ℂ)*Complex.I=P x y := by unfold P; ring
  have h₁ := intervalIntegral_affine_inverse (a := a) (b := b) ((c:ℂ)*Complex.I-w) 1
    Complex.I Complex.I_ne_zero (fun x _ ↦ by rw [hH]; exact hBottom x)
  have h₂ := intervalIntegral_affine_inverse (a := a) (b := b) ((d:ℂ)*Complex.I-w) 1
    (-Complex.I) (neg_ne_zero.mpr Complex.I_ne_zero) (fun x _ ↦ by rw [hH]; exact hTop x)
  have h₃ := intervalIntegral_affine_inverse (a := c) (b := d) ((b:ℂ)-w) Complex.I
    1 one_ne_zero (fun y _ ↦ by rw [hV,one_mul]; exact hRight y)
  have h₄ := intervalIntegral_affine_inverse (a := c) (b := d) ((a:ℂ)-w) Complex.I
    (-1) (neg_ne_zero.mpr one_ne_zero) (fun y _ ↦ by rw [hV,neg_one_mul]; exact hLeft y)
  simp only [hH,hV] at h₁ h₂ h₃ h₄
  simp only [mul_one,one_mul,neg_one_mul] at h₁ h₂ h₃ h₄
  have v (x : ℝ) :
      (∫ y in c..d, (P x y)⁻¹*Complex.I)=Complex.I*(∫ y in c..d, (P x y)⁻¹) :=
    by rw [intervalIntegral.integral_mul_const, mul_comm]
  rw [v] at h₃ h₄
  unfold rectangularBoundaryIntegral horizontalRectSide verticalRectSide
  change (∫ x in a..b, (P x c)⁻¹)-(∫ x in a..b, (P x d)⁻¹)+
    Complex.I*(∫ y in c..d, (P b y)⁻¹)-Complex.I*(∫ y in c..d, (P a y)⁻¹)=_
  rw [h₁,h₂,h₃,h₄]
  have hq := log_mul_I_of_re_pos (hRight c)
  have hr := log_mul_I_of_re_pos (hTop b)
  have hs := log_mul_I_of_re_pos (hLeft d)
  have hp := log_mul_I_of_re_pos (hBottom a)
  rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg,one_mul] at hr
  rw [mul_neg,← neg_mul] at hs
  rw [← mul_assoc,Complex.I_mul_I,neg_one_mul] at hp
  rw [Complex.log_I] at hq hr hs hp
  linear_combination hq + hr + hs + hp

theorem rectangularBoundaryIntegral_cauchyKernel {a b c d : ℝ}
    (hab : a≤b) (hcd : c≤d) {w : ℂ} (hw : w∉planarRectangleBoundary a b c d) :
    rectangularBoundaryIntegral (fun z ↦ (z-w)⁻¹) a b c d=
      (planarRectangle a b c d).indicator (fun _ ↦ 2*(Real.pi:ℂ)*Complex.I) w := by
  by_cases h : w∈planarRectangle a b c d
  · rw [Set.indicator_of_mem h,rectangularBoundaryIntegral_inv_sub_of_mem h]
  · have hOut : w∉planarClosedRectangle a b c d := fun hc ↦ hw ⟨hc,h⟩
    have hDeriv : DifferentiableOn ℂ (fun z : ℂ ↦ (z-w)⁻¹) (planarClosedRectangle a b c d) :=
      (differentiable_id.sub_const w).differentiableOn.inv (fun z hz ↦ sub_ne_zero.mpr (fun he ↦ hOut (he ▸ hz)))
    have h' := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
      (fun z ↦ (z-w)⁻¹) ⟨a,c⟩ ⟨b,d⟩ (by
        simp only [uIcc_of_le hab,uIcc_of_le hcd]
        exact hDeriv)
    rw [Set.indicator_of_notMem h]
    simpa [rectangularBoundaryIntegral,horizontalRectSide,verticalRectSide,smul_eq_mul] using h'

end NHBandPoisson
