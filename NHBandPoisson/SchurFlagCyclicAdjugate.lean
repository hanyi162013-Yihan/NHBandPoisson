module

public import NHBandPoisson.SchurFlagCyclicWitness
public import NHBandPoisson.SchurFlagRankPolynomial
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-! At a cyclic shift, a fixed adjugate column gives a nonzero multiple
of the power eigenvector at every characteristic root. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix

namespace NHBandPoisson

variable {n : ℕ}

private theorem adjugate_eq_det_smul_nonsing_inv
    (V : Matrix (Fin n) (Fin n) ℂ) (hv : V.det ≠ 0) :
    V.adjugate = V.det • V⁻¹ := by
  rw [Matrix.inv_def,Ring.inverse_eq_inv,smul_smul,mul_inv_cancel₀ hv,one_smul]

private theorem adjugate_similarity
    (V T : Matrix (Fin n) (Fin n) ℂ) (hv : V.det ≠ 0) :
    (V * T * V⁻¹).adjugate = V * T.adjugate * V⁻¹ := by
  rw [Matrix.adjugate_mul_distrib,Matrix.adjugate_mul_distrib,
    adjugate_eq_det_smul_nonsing_inv V hv,
    adjugate_eq_det_smul_nonsing_inv V⁻¹
      (by rw [Matrix.det_nonsing_inv,Ring.inverse_eq_inv]; exact inv_ne_zero hv),
    Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hv),
    Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_smul,smul_smul,Matrix.mul_assoc,
    Matrix.det_nonsing_inv,Ring.inverse_eq_inv,inv_mul_cancel₀ hv,one_smul]

theorem schurCyclicPowerFrame_det_ne_zero (z : Fin (n+1) → ℂ)
    (hi : Function.Injective z) : (schurCyclicPowerFrame n z).det ≠ 0 := by
  have h : schurCyclicPowerFrame n z = (Matrix.vandermonde z)ᵀ := rfl
  rw [h,Matrix.det_transpose]
  exact Matrix.det_vandermonde_ne_zero_iff.mpr hi

private theorem schurCyclicPowerFrame_inv_last_ne_zero
    (z : Fin (n+1) → ℂ) (hi : Function.Injective z) (j : Fin (n+1)) :
    (schurCyclicPowerFrame n z)⁻¹ j (Fin.last n) ≠ 0 := by
  let V := schurCyclicPowerFrame n z
  have hV : V.det ≠ 0 := schurCyclicPowerFrame_det_ne_zero z hi
  have hMinor : V.submatrix (Fin.last n).succAbove j.succAbove =
      (Matrix.vandermonde (z ∘ j.succAbove))ᵀ := by
    ext a b
    change z (j.succAbove b) ^ ((Fin.last n).succAbove a).val = z (j.succAbove b) ^ a.val
    rw [Fin.succAbove_last]
    rfl
  change V⁻¹ j (Fin.last n) ≠ 0
  rw [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul,
    Matrix.adjugate_fin_succ_eq_det_submatrix,hMinor,Matrix.det_transpose]
  exact mul_ne_zero (inv_ne_zero hV)
    (mul_ne_zero (pow_ne_zero _ (by norm_num)) (Matrix.det_vandermonde_ne_zero_iff.mpr
      (hi.comp Fin.succAbove_right_injective)))

theorem schurCyclicShift_charpoly_eq
    (z : Fin (n+1) → ℂ) (hz : ∀ i, z i ^ (n+1) = 1) (hi : Function.Injective z) :
    (schurCyclicShift n).charpoly = (Matrix.diagonal z).charpoly := by
  let V := schurCyclicPowerFrame n z
  have hV : IsUnit V.det := isUnit_iff_ne_zero.mpr (schurCyclicPowerFrame_det_ne_zero z hi)
  have hs : schurCyclicShift n = V * Matrix.diagonal z * V⁻¹ := by
    have he := schurCyclicShift_mul_powerFrame z hz
    change schurCyclicShift n * V = V * Matrix.diagonal z at he
    have h := congrArg (fun X : Matrix (Fin (n+1)) (Fin (n+1)) ℂ ↦ X * V⁻¹) he
    rwa [Matrix.mul_nonsing_inv_cancel_right _ _ hV] at h
  rw [hs,Matrix.charpoly_mul_comm,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hV,Matrix.one_mul]

theorem schurCyclicShift_roots_eq
    (z : Fin (n+1) → ℂ) (hz : ∀ i, z i ^ (n+1) = 1) (hi : Function.Injective z) :
    (schurCyclicShift n).charpoly.roots = Finset.univ.val.map z := by
  rw [schurCyclicShift_charpoly_eq z hz hi, Matrix.charpoly_diagonal,Finset.prod]
  change (Finset.univ.val.map ((fun a : ℂ ↦ Polynomial.X - Polynomial.C a) ∘ z)).prod.roots = _
  rw [← Multiset.map_map, Polynomial.roots_multiset_prod_X_sub_C]

/-- The last coordinate column of the adjugate is a nonzero multiple
of the cyclic power vector at each simple root. -/
theorem schurCyclicShift_adjugate_last_column
    (z : Fin (n+1) → ℂ) (hz : ∀ i, z i ^ (n+1) = 1) (hi : Function.Injective z)
    (j : Fin (n+1)) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ r : Fin (n+1),
      (z j • 1 - schurCyclicShift n).adjugate r (Fin.last n) = z j ^ r.val * c := by
  let V := schurCyclicPowerFrame n z
  have hV := schurCyclicPowerFrame_det_ne_zero z hi
  have hu := isUnit_iff_ne_zero.mpr hV
  let T := Matrix.diagonal (fun i ↦ z j - z i)
  have ht : z j • 1 - schurCyclicShift n = V * T * V⁻¹ := by
    have he := schurCyclicShift_mul_powerFrame z hz
    change schurCyclicShift n * V = V * Matrix.diagonal z at he
    have hD : T = z j • 1 - Matrix.diagonal z := by
      ext a b
      by_cases h : a = b <;> simp [T,h,Matrix.sub_apply]
    rw [hD,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,Matrix.sub_mul,
      Matrix.smul_mul,Matrix.mul_nonsing_inv _ hu,← he,
      Matrix.mul_nonsing_inv_cancel_right _ _ hu]
  let c := ∏ i ∈ Finset.univ.erase j, (z j - z i)
  have hc : c ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i hi' ↦
    sub_ne_zero.mpr fun he ↦ (Finset.mem_erase.mp hi').1 (hi he).symm)
  have hAdj : T.adjugate = Matrix.diagonal (Pi.single j c) := by
    change (Matrix.diagonal (fun i ↦ z j - z i)).adjugate = _
    rw [Matrix.adjugate_diagonal]
    congr 1
    funext i
    by_cases h : i = j
    · subst i
      simp [c]
    · rw [Pi.single_eq_of_ne h]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm h,Finset.mem_univ _⟩) (sub_self _)
  refine ⟨c * V⁻¹ j (Fin.last n),mul_ne_zero hc (schurCyclicPowerFrame_inv_last_ne_zero z hi j),?_⟩
  intro r
  rw [ht,adjugate_similarity V T hV,hAdj,Matrix.mul_apply,Finset.sum_eq_single j]
  · rw [Matrix.mul_diagonal,Pi.single_eq_same,mul_assoc]
    rfl
  · intro i _ h
    rw [Matrix.mul_diagonal,Pi.single_eq_of_ne h,mul_zero,zero_mul]
  · simp

def schurCyclicRoot (n : ℕ) (j : Fin (n+1)) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (n+1 : ℕ)) ^ j.val

private theorem schurCyclicRoot_primitive (n : ℕ) :
    IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (n+1 : ℕ))) (n+1) :=
  Complex.isPrimitiveRoot_exp _ (Nat.succ_ne_zero _)

theorem schurCyclicRoot_pow (n : ℕ) (j : Fin (n+1)) : schurCyclicRoot n j ^ (n+1) = 1 := by
  rw [schurCyclicRoot,← pow_mul,Nat.mul_comm j.val,pow_mul,(schurCyclicRoot_primitive n).pow_eq_one,one_pow]

theorem schurCyclicRoot_injective (n : ℕ) : Function.Injective (schurCyclicRoot n) :=
  fun i j h ↦ Fin.ext ((schurCyclicRoot_primitive n).pow_inj i.isLt j.isLt h)

end NHBandPoisson
