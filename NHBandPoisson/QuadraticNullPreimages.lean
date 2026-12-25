module

public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-! A real quadratic with nonzero quadratic coefficient and zero
linear coefficient pulls back Lebesgue-null sets to null sets. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

theorem volume_preimage_affine_square_eq_zero {A : Set ℝ}
    (hA : MeasurableSet A) (hNull : volume A = 0) {a b : ℝ} (ha : a ≠ 0) :
    volume ((fun y : ℝ ↦ a*y^2+b) ⁻¹' A) = 0 := by
  let f (y : ℝ) := a*y^2+b
  let B := f ⁻¹' A
  have hB : MeasurableSet B := (show Measurable f by dsimp [f]; fun_prop) hA
  have hF (y : ℝ) : HasDerivAt f (a*(2*y)) y := by
    have h : HasDerivAt (fun x : ℝ ↦ x^2) (2*y) y := by
      simpa using hasDerivAt_pow 2 y
    exact (h.const_mul a).add_const b
  have hInjective {x y : ℝ} (hxy : f x = f y) : x = y ∨ x = -y :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (mul_left_cancel₀ ha (add_right_cancel hxy))
  have hAway (S : Set ℝ) (hS : MeasurableSet S) (hNe : ∀ y ∈ S, y ≠ 0)
      (hInj : InjOn f S) : volume (B ∩ S) = 0 := by
    let C := B ∩ S
    have hC : MeasurableSet C := hB.inter hS
    have hImage : volume (f '' C) = 0 := by
      apply measure_mono_null _ hNull
      rintro _ ⟨y,hy,rfl⟩
      exact hy.1
    have hJac := lintegral_image_eq_lintegral_abs_deriv_mul hC
      (fun y _ ↦ (hF y).hasDerivWithinAt) (hInj.mono inter_subset_right) (fun _ ↦ 1)
    simp only [lintegral_one,mul_one,Measure.restrict_apply_univ,hImage] at hJac
    have hMeas : Measurable (fun y : ℝ ↦ ENNReal.ofReal |a*(2*y)|) := by fun_prop
    have hZero := (lintegral_eq_zero_iff hMeas).mp hJac.symm
    have hFalse : ∀ᵐ y ∂(volume : Measure ℝ).restrict C, False := by
      filter_upwards [ae_restrict_mem hC,hZero] with y hy h
      have hPos : 0 < ENNReal.ofReal |a*(2*y)| :=
        ENNReal.ofReal_pos.mpr (abs_pos.mpr (mul_ne_zero ha (mul_ne_zero (by norm_num) (hNe y hy.2))))
      exact hPos.ne' h
    rw [ae_iff,show {y : ℝ | ¬False} = univ by simp,Measure.restrict_apply_univ] at hFalse
    exact hFalse
  have hPos : volume (B ∩ Ioi 0) = 0 := by
    apply hAway _ measurableSet_Ioi (fun y h ↦ (show 0 < y from h).ne')
    intro x hx y hy hxy
    rcases hInjective hxy with he | he
    · exact he
    · have hx' : 0 < x := hx
      have hy' : 0 < y := hy
      linarith
  have hNeg : volume (B ∩ Iio 0) = 0 := by
    apply hAway _ measurableSet_Iio (fun y h ↦ (show y < 0 from h).ne)
    intro x hx y hy hxy
    rcases hInjective hxy with he | he
    · exact he
    · have hx' : x < 0 := hx
      have hy' : y < 0 := hy
      linarith
  apply measure_mono_null (t := (B ∩ Ioi 0) ∪ (B ∩ Iio 0) ∪ {0}) _
    (measure_union_null (measure_union_null hPos hNeg) (measure_singleton 0))
  intro y hy
  rcases lt_trichotomy y 0 with h | rfl | h
  · exact Or.inl (Or.inr ⟨hy,h⟩)
  · exact Or.inr rfl
  · exact Or.inl (Or.inl ⟨hy,h⟩)

end NHBandPoisson
