module

public import NHBandPoisson.KernelSphereLaw

/-! The distinguished and transverse coefficients in the projected
Gaussian cofactor density of Appendix D. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

namespace NHBandPoisson

/-- The sphere coordinates perpendicular to the distinguished coordinate
have equal weighted squared moduli for every weight depending on the
distinguished squared modulus. -/
theorem kernelSphere_transverseMoment_eq {n : ℕ}
    (g : ℝ → ℝ≥0∞) (hg : Measurable g) (j k : Fin n) :
    (∫⁻ o, g (‖o 0‖^2) * ENNReal.ofReal (‖o j.succ‖^2) ∂kernelSphereLaw (Fin (n+1))) =
      ∫⁻ o, g (‖o 0‖^2) * ENNReal.ofReal (‖o k.succ‖^2) ∂kernelSphereLaw (Fin (n+1)) := by
  let e := Equiv.swap j.succ k.succ
  have he₀ : e 0 = 0 := Equiv.swap_apply_of_ne_of_ne (Ne.symm (Fin.succ_ne_zero j))
    (Ne.symm (Fin.succ_ne_zero k))
  have heJ : e j.succ = k.succ := Equiv.swap_apply_left _ _
  let F (o : Fin (n+1) → ℂ) := g (‖o 0‖^2) * ENNReal.ofReal (‖o j.succ‖^2)
  have hF : Measurable F := (hg.comp (by fun_prop)).mul (by fun_prop)
  have h := (kernelSphereLaw_measurePreserving_permute e).lintegral_comp hF
  change (∫⁻ o, g (‖o (e 0)‖^2) * ENNReal.ofReal (‖o (e j.succ)‖^2)
    ∂kernelSphereLaw (Fin (n+1))) = _ at h
  rw [he₀,heJ] at h
  exact h.symm

theorem kernelSphere_transverseMoment {n : ℕ}
    (g : ℝ → ℝ≥0∞) (hg : Measurable g) (j : Fin n) :
    (∫⁻ o, g (‖o 0‖^2) * ENNReal.ofReal (‖o j.succ‖^2) ∂kernelSphereLaw (Fin (n+1))) =
      (n : ℝ≥0∞)⁻¹ * ∫⁻ o, g (‖o 0‖^2) * ENNReal.ofReal (1 - ‖o 0‖^2)
        ∂kernelSphereLaw (Fin (n+1)) := by
  let ν := kernelSphereLaw (Fin (n+1))
  let F (o : Fin (n+1) → ℂ) (k : Fin n) := g (‖o 0‖^2) * ENNReal.ofReal (‖o k.succ‖^2)
  have hM (k : Fin n) : Measurable (fun o ↦ F o k) :=
    (hg.comp (by fun_prop)).mul (by fun_prop)
  have hpoint : ∀ᵐ o ∂ν, (∑ k, F o k) = g (‖o 0‖^2) * ENNReal.ofReal (1-‖o 0‖^2) := by
    filter_upwards [ae_kernelSphereLaw_length_eq_one (I := Fin (n+1))] with o ho
    have hR := Fin.sum_univ_succ (fun i : Fin (n+1) ↦ ‖o i‖^2)
    unfold directionLengthSq at ho
    have hEq : (∑ k : Fin n, ‖o k.succ‖^2) = 1-‖o 0‖^2 := by linarith only [hR,ho]
    change (∑ k : Fin n, g (‖o 0‖^2) * ENNReal.ofReal (‖o k.succ‖^2)) = _
    rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg (fun (k : Fin n) _ ↦ sq_nonneg ‖o k.succ‖), hEq]
  have hsum : (∫⁻ o, g (‖o 0‖^2) * ENNReal.ofReal (1-‖o 0‖^2) ∂ν) =
      n * ∫⁻ o, F o j ∂ν := by
    rw [← lintegral_congr_ae hpoint, lintegral_finsetSum _ (fun k _ ↦ hM k)]
    have he (k : Fin n) : (∫⁻ o, F o k ∂ν) = ∫⁻ o, F o j ∂ν :=
      kernelSphere_transverseMoment_eq g hg k j
    simp_rw [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change (∫⁻ o, F o j ∂ν) = _
  rw [hsum, ← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast j.pos.ne') (by simp), one_mul]

/-- The weighted phase average yields the two endpoint branches, with
the transverse branch divided equally among the other coordinates. -/
theorem lintegral_kernelSphere_cofactorAverage {n : ℕ}
    (g : ℝ → ℝ≥0∞) (hg : Measurable g) (a : Fin (n+1) → ℂ) :
    (∫⁻ o, g (‖o 0‖^2) * ENNReal.ofReal (‖∑ i, conj (o i) * a i‖^2)
      ∂kernelSphereLaw (Fin (n+1))) =
      ENNReal.ofReal (‖a 0‖^2) * (∫⁻ o, g (‖o 0‖^2) * ENNReal.ofReal (‖o 0‖^2)
        ∂kernelSphereLaw (Fin (n+1))) +
      (ENNReal.ofReal (∑ j : Fin n, ‖a j.succ‖^2) * (n : ℝ≥0∞)⁻¹) *
        ∫⁻ o, g (‖o 0‖^2) * ENNReal.ofReal (1-‖o 0‖^2) ∂kernelSphereLaw (Fin (n+1)) := by
  let ν := kernelSphereLaw (Fin (n+1))
  let W (o : Fin (n+1) → ℂ) := g (‖o 0‖^2)
  let F (i : Fin (n+1)) (o : Fin (n+1) → ℂ) := W o * ENNReal.ofReal (‖o i‖^2)
  have hW : Measurable W := hg.comp (by fun_prop)
  have hF (i : Fin (n+1)) : Measurable (F i) := hW.mul (by fun_prop)
  rw [lintegral_omittedDirection_norm_sq ν kernelSphereLaw_measurePreserving_signChange
    W hW (fun s o ↦ by simp [W]) a]
  have he (o : Fin (n+1) → ℂ) : W o * ENNReal.ofReal (∑ i, ‖o i‖^2 * ‖a i‖^2) =
      ∑ i, ENNReal.ofReal (‖a i‖^2) * F i o := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [ENNReal.ofReal_mul (sq_nonneg ‖o i‖)]
    unfold F
    ring
  simp_rw [he]
  have hMF (i : Fin (n+1)) : Measurable (fun o ↦ ENNReal.ofReal (‖a i‖^2) * F i o) :=
    measurable_const.mul (hF i)
  rw [lintegral_finsetSum _ (fun i _ ↦ hMF i), Fin.sum_univ_succ]
  have hC (i : Fin (n+1)) : (∫⁻ o, ENNReal.ofReal (‖a i‖^2) * F i o ∂ν) =
      ENNReal.ofReal (‖a i‖^2) * ∫⁻ o, F i o ∂ν := lintegral_const_mul _ (hF i)
  simp_rw [hC]
  change _ + (∑ j : Fin n, ENNReal.ofReal (‖a j.succ‖^2) * ∫⁻ o, F j.succ o ∂ν) = _
  have hM (j : Fin n) : (∫⁻ o, F j.succ o ∂ν) =
      (n : ℝ≥0∞)⁻¹ * ∫⁻ o, W o * ENNReal.ofReal (1-‖o 0‖^2) ∂ν :=
    kernelSphere_transverseMoment g hg j
  simp_rw [hM]
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ sq_nonneg ‖a j.succ‖),
    ← mul_assoc]

end NHBandPoisson
