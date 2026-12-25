module

public import NHBandPoisson.RevisedCoreCenteredMoments
public import NHBandPoisson.RevisedCoreProjectiveBounds

/-! The centered side of the endpoint comparison in (6.8). A ratio
of projected lengths is invariant under scalar multiplication. Testing
it on a Gaussian vector and applying Young's inequality costs a universal
constant even if the denominator matrix has rank one. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

variable {m : ℕ} {I J : Type*} [Fintype I] [Fintype J]

private theorem revisedCore_ratio_mul {a b x y : ℝ} (ha : 0<a) (hb : 0<b) (hx : 0≤x) (hy : 0≤y) :
    Real.sqrt x / Real.sqrt y = Real.sqrt a / Real.sqrt b *
      (Real.sqrt (x/a) / Real.sqrt (y/b)) := by
  rw [Real.sqrt_div hx,Real.sqrt_div hy]
  simp only [div_eq_mul_inv,mul_inv,inv_inv]
  have ha' := (Real.sqrt_pos.mpr ha).ne'
  have hb' := (Real.sqrt_pos.mpr hb).ne'
  field_simp

private theorem revisedCore_direction_nonneg {D : Type*} [Fintype D] (v : D → ℂ) :
    0 ≤ directionTotal v := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private theorem revisedCore_image_measurable {D : Type*} [Fintype D] (T : Matrix D (Fin m) ℂ) :
    Measurable (fun v ↦ directionTotal (T *ᵥ v)) := by
  unfold directionTotal
  exact Finset.measurable_fun_sum _ fun i _ ↦
    ((continuous_apply i).comp (continuous_const.matrix_mulVec continuous_id)).measurable.norm.pow_const 2

theorem revisedCore_centered_ratio (p : Fin m)
    (A : Matrix I (Fin m) ℂ) (B : Matrix J (Fin m) ℂ) (hB : 0 < matrixSquareMass B) :
    (∫⁻ Z, ENNReal.ofReal (Real.sqrt (directionTotal (A *ᵥ directionNull Z)) /
      Real.sqrt (directionTotal (B *ᵥ directionNull Z))) ∂directionArrayLaw p) ≤
    ENNReal.ofReal (6 * (Real.sqrt (matrixSquareMass A) / Real.sqrt (matrixSquareMass B))) := by
  by_cases hA : 0 < matrixSquareMass A
  · let X (v : Fin m → ℂ) := directionTotal (A *ᵥ v) / matrixSquareMass A
    let Y (v : Fin m → ℂ) := directionTotal (B *ᵥ v) / matrixSquareMass B
    let L := Real.sqrt (matrixSquareMass A) / Real.sqrt (matrixSquareMass B)
    let F (v : Fin m → ℂ) :=
      ENNReal.ofReal (Real.sqrt (directionTotal (A *ᵥ v)) / Real.sqrt (directionTotal (B *ᵥ v)))
    have hX (v) : 0 ≤ X v := div_nonneg (revisedCore_direction_nonneg _) hA.le
    have hY (v) : 0 ≤ Y v := div_nonneg (revisedCore_direction_nonneg _) hB.le
    have hL : 0 ≤ L := by unfold L; positivity
    have hF : Measurable F := ((revisedCore_image_measurable A).sqrt.div
      (revisedCore_image_measurable B).sqrt).ennreal_ofReal
    have hScale (z : ℂ) (hz : z ≠ 0) (v : Fin m → ℂ) : F (z • v) = F v := by
      unfold F
      simp only [Matrix.mulVec_smul,revisedCore_total_complex,
        Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _),
        mul_div_mul_left _ _ (norm_ne_zero_iff.mpr hz)]
    change (∫⁻ Z, F (directionNull Z) ∂directionArrayLaw p) ≤ ENNReal.ofReal (6*L)
    rw [revisedCore_centered_law p hF hScale]
    have hFourth : Measurable (fun v ↦ ENNReal.ofReal ((X v)^2)) :=
      (((revisedCore_image_measurable A).div_const _).pow_const 2).ennreal_ofReal
    calc
      _ ≤ ∫⁻ v, ENNReal.ofReal L * (ENNReal.ofReal ((X v)^2) +
          ENNReal.ofReal ((Y v)^(-(2/3:ℝ)))) ∂directionGaussian (Fin m) := by
        apply lintegral_mono
        intro v
        dsimp only
        unfold F
        rw [revisedCore_ratio_mul hA hB (revisedCore_direction_nonneg _)
          (revisedCore_direction_nonneg _),
          ← ENNReal.ofReal_add (sq_nonneg _) (Real.rpow_nonneg (hY v) _),
          ← ENNReal.ofReal_mul hL]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (revisedCore_sqrt_ratio_young (hX v) (hY v)) hL)
      _ ≤ ENNReal.ofReal L * (ENNReal.ofReal 2 + ENNReal.ofReal 4) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_left hFourth]
        exact mul_le_mul_right (add_le_add (revisedCore_centered_fourth A hA)
          (revisedCore_centered_inverse B hB)) _
      _ = _ := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),← ENNReal.ofReal_mul hL]
        congr 1
        ring
  · have ha : A = 0 := by
      ext i j
      apply norm_eq_zero.mp
      nlinarith only [norm_sq_le_matrixSquareMass A i j,hA,norm_nonneg (A i j)]
    simp [ha,directionTotal]

end NHBandPoisson
