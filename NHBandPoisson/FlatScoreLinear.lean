module

public import NHBandPoisson.GibbsScore
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! The linearization of the scores at the flat ring profile. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

/-- The constant-coefficient Hessian on the ring at zero increments. -/
noncomputable def flatScoreLinear (q : ℝ) (ℓ : ℕ) : (Fin ℓ → ℝ) →ₗ[ℝ] (Fin ℓ → ℝ) where
  toFun v i := 2 * (1 - q) / 3 * v i + (2 * q - 1) / 9 *
    ((v i - v ((finRotate ℓ).symm i)) + (v i - v (finRotate ℓ i)))
  map_add' u v := by
    funext i
    simp only [Pi.add_apply]
    ring
  map_smul' c v := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem flatScoreLinear_apply (q : ℝ) {ℓ : ℕ} (v : Fin ℓ → ℝ) (i : Fin ℓ) :
    flatScoreLinear q ℓ v i =
      2 * (1 - q) / 3 * v i + (2 * q - 1) / 9 *
        ((v i - v ((finRotate ℓ).symm i)) + (v i - v (finRotate ℓ i))) := rfl

theorem sum_flatScoreLinear (q : ℝ) {ℓ : ℕ} (v : Fin ℓ → ℝ) :
    (∑ i, flatScoreLinear q ℓ v i) = 2 * (1 - q) / 3 * ∑ i, v i := by
  have hprev : (∑ i, v ((finRotate ℓ).symm i)) = ∑ i, v i := Equiv.sum_comp (finRotate ℓ).symm v
  have hnext : (∑ i, v (finRotate ℓ i)) = ∑ i, v i := Equiv.sum_comp (finRotate ℓ) v
  simp only [flatScoreLinear_apply, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
  simp only [hprev, hnext, sub_self, add_zero, mul_zero]

theorem flatScoreLinear_dot (q : ℝ) {ℓ : ℕ} (u v : Fin ℓ → ℝ) :
    (∑ i, u i * flatScoreLinear q ℓ v i) =
      2 * (1 - q) / 3 * (∑ i, u i * v i) + (2 * q - 1) / 9 *
        ∑ i, (u i - u ((finRotate ℓ).symm i)) * (v i - v ((finRotate ℓ).symm i)) := by
  let e := finRotate ℓ
  let a := 2 * (1 - q) / 3
  let b := (2 * q - 1) / 9
  have heq (i : Fin ℓ) : u i * flatScoreLinear q ℓ v i =
      a * (u i * v i) + b * (u i * v i + u i * v i - (u i * v (e.symm i) + u i * v (e i))) := by
    rw [flatScoreLinear_apply]
    unfold a b e
    ring
  have hleft :
      (∑ i, u (e.symm i) * v i) = ∑ i, u i * v (e i) := by
    simpa only [Equiv.apply_symm_apply] using e.symm.sum_comp (fun i ↦ u i * v (e i))
  have hboth :
      (∑ i, u (e.symm i) * v (e.symm i)) = ∑ i, u i * v i :=
    e.symm.sum_comp (fun i ↦ u i * v i)
  simp_rw [heq]
  change _ = a * (∑ i, u i * v i) + b * ∑ i, (u i - u (e.symm i)) * (v i - v (e.symm i))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, mul_sub, sub_mul, Finset.sum_sub_distrib,
    hleft, hboth]
  ring

theorem flatScoreLinear_symmetric (q : ℝ) {ℓ : ℕ} (u v : Fin ℓ → ℝ) :
    (∑ i, u i * flatScoreLinear q ℓ v i) = ∑ i, v i * flatScoreLinear q ℓ u i := by
  rw [flatScoreLinear_dot, flatScoreLinear_dot]
  simp only [mul_comm]

theorem flatScoreLinear_dot_self (q : ℝ) {ℓ : ℕ} (v : Fin ℓ → ℝ) :
    (∑ i, v i * flatScoreLinear q ℓ v i) = periodicEnergyCurvature q 0 v := by
  rw [flatScoreLinear_dot, periodicEnergyCurvature_at_flat]
  simp_rw [pow_two]

theorem flatScoreLinear_coercive {q δ : ℝ} (hq : 0 ≤ q) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hbulk : q ≤ 1 - δ) {ℓ : ℕ} (v : Fin ℓ → ℝ) :
    (2 * δ / 9) * (∑ i, v i ^ 2) ≤ ∑ i, v i * flatScoreLinear q ℓ v i := by
  rw [flatScoreLinear_dot_self]
  exact periodicEnergyCurvature_at_flat_lower hq hδ hδ₁ hbulk v

/-- Restriction of the flat Hessian to zero-sum increment directions. -/
noncomputable def flatScoreOnRing (q : ℝ) (ℓ : ℕ) : RingIncrements ℓ →ₗ[ℝ] RingIncrements ℓ where
  toFun v := ⟨flatScoreLinear q ℓ v.val, by
    change (∑ i, flatScoreLinear q ℓ v.val i) = 0
    rw [sum_flatScoreLinear, show (∑ i, v.val i) = 0 from v.property, mul_zero]⟩
  map_add' u v := Subtype.ext (map_add (flatScoreLinear q ℓ) u.val v.val)
  map_smul' c v := Subtype.ext (map_smul (flatScoreLinear q ℓ) c v.val)

theorem flatScoreOnRing_surjective {q δ : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hbulk : q ≤ 1 - δ) (ℓ : ℕ) : Function.Surjective (flatScoreOnRing q ℓ) := by
  apply LinearMap.injective_iff_surjective.1
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro v hv
  have hh := congrArg Subtype.val hv
  change flatScoreLinear q ℓ v.val = (0 : Fin ℓ → ℝ) at hh
  have hc := flatScoreLinear_coercive hq hδ.le hδ₁ hbulk v.val
  rw [hh] at hc
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at hc
  have hle : (∑ i, v.val i ^ 2) ≤ 0 :=
    nonpos_of_mul_nonpos_right hc (by positivity : 0 < 2 * δ / 9)
  apply Subtype.ext
  funext i
  have hi := Finset.single_le_sum (f := fun j ↦ v.val j ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  change v.val i = 0
  nlinarith only [hi.trans hle]

end NHBandPoisson
