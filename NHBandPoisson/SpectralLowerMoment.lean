module

public import NHBandPoisson.SpectralColumnMoment
public import NHBandPoisson.DeterminantReindex
public import Mathlib.Logic.Equiv.Fin.Basic

/-! The positive rank-one extraction in the spectral column. -/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder

namespace NHBandPoisson

/-- A row supported in the spectral column contributes its weight times the
row-and-column minor. -/
theorem determinantMoment_update_spectral {n : ℕ}
    (M : Fin (n + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (r c : Fin (n + 1)) (w : ℂ) :
    determinantMoment (Function.update M r (coordinateMoment c w)) =
      w * determinantMoment (minorRowMoments M r c) := by
  let e : Equiv.Perm (Fin (n + 1)) := (finSuccEquiv' r).trans (finSuccEquiv' c).symm
  have hr : e r = c := by simp [e]
  have he (i : Fin n) : e (r.succAbove i) = c.succAbove i := by simp [e]
  let M' := fun i ↦ (M i).submatrix e e
  have hU : (fun i ↦ ((Function.update M r (coordinateMoment c w)) i).submatrix e e) =
      Function.update M' r (coordinateMoment r w) := by
    funext i
    by_cases hi : i = r
    · subst i
      ext j k
      simp only [Function.update_self, coordinateMoment, Matrix.submatrix_apply, Matrix.of_apply]
      have hf (a : Fin (n + 1)) : e a = c ↔ a = r := by rw [← hr, e.injective.eq_iff]
      simp only [hf]
    · simp only [Function.update_of_ne hi, M']
  rw [← determinantMoment_permute_cols _ e, hU, determinantMoment_update_coordinate]
  congr 1
  let T : {i : Fin (n + 1) // i ≠ r} → Matrix {i : Fin (n + 1) // i ≠ r}
      {i : Fin (n + 1) // i ≠ r} ℂ := fun i ↦ (M' i.val).submatrix Subtype.val Subtype.val
  change determinantMoment T = _
  rw [← determinantMoment_reindex T (finSuccAboveEquiv r)]
  congr 1
  funext i
  ext j k
  simp only [T, M', finSuccAboveEquiv_apply, Matrix.submatrix_apply, minorRowMoments, he]

/-- A common positive spectral part can be extracted from the distinct
rows, with no change to the minor row moments. -/
theorem determinantMoment_spectral_sum_le {n : ℕ}
    (M : Fin (n + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (c : Fin (n + 1)) (γ : Fin (n + 1) → ℝ)
    (hM : ∀ i, (M i - coordinateMoment c (γ i : ℂ)).PosSemidef) :
    (∑ r, γ r * (determinantMoment (minorRowMoments M r c)).re) ≤
      (determinantMoment M).re := by
  let M₀ (i : Fin (n + 1)) := M i - coordinateMoment c (γ i : ℂ)
  let v : Fin (n + 1) → ℂ := Pi.single c 1
  have hv (w : ℂ) : w • Matrix.vecMulVec v v = coordinateMoment c w := by
    ext j k
    by_cases hj : j = c <;> by_cases hk : k = c <;>
      simp [v, hj, hk, coordinateMoment, Matrix.vecMulVec_apply]
  have hrepr : spreadRows M₀ Finset.univ (Matrix.vecMulVec v v) (fun i ↦ (γ i : ℂ)) = M := by
    funext i
    simp [spreadRows, M₀, hv]
  have hminor (r : Fin (n + 1)) : minorRowMoments M₀ r c = minorRowMoments M r c := by
    funext i
    ext j k
    simp [minorRowMoments, M₀, coordinateMoment, Fin.succAbove_ne]
  calc
    _ ≤ (determinantMoment (spreadRows M₀ Finset.univ (Matrix.vecMulVec v v)
        (fun i ↦ (γ i : ℂ)))).re := by
      rw [determinantMoment_spreadRows, Complex.add_re, Complex.re_sum]
      simp only [show Matrix.vecMulVec v v = coordinateMoment c 1 by simpa only [one_smul] using hv 1,
        determinantMoment_update_spectral, one_mul, hminor, Complex.re_ofReal_mul]
      exact le_add_of_nonneg_left (determinantMoment_nonneg M₀ hM)
    _ = _ := by rw [hrepr]

end NHBandPoisson
