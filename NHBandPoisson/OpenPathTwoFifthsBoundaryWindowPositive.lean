module

public import NHBandPoisson.OpenPathTwoFifthsBoundaryWindowLimit
public import NHBandPoisson.OpenPathHomogeneousEnergyPerturbation
public import NHBandPoisson.QuadraticFormInverseLower

/-! The half-line window covariance is uniformly positive definite
because the open precision has a dimension-independent upper bound. -/

@[expose] public noncomputable section

open Filter Set
open scoped BigOperators Matrix Topology

namespace NHBandPoisson

theorem injective_openPathBoundaryWindowIndex {m d : ℕ} (h : 2 * d ≤ m) :
    Function.Injective (openPathBoundaryWindowIndex (d := d) m) := by
  have hL (i : Fin d) : (openPathBoundaryWindowIndex m ((0 : Fin 2), i) : ℕ) = (i : ℕ) := by
    change min (i : ℕ) m = (i : ℕ)
    exact min_eq_left (by have hi := i.isLt; omega)
  have hR (i : Fin d) : (openPathBoundaryWindowIndex m ((1 : Fin 2), i) : ℕ) = m - (i : ℕ) := by
    have hi := i.isLt
    change (m + 1) - (min (i : ℕ) m + 1) = m - (i : ℕ)
    rw [min_eq_left (by omega : (i : ℕ) ≤ m)]
    omega
  rintro ⟨s, i⟩ ⟨t, j⟩ hEq
  have hv := congrArg Fin.val hEq
  have hi := i.isLt
  have hj := j.isLt
  fin_cases s <;> fin_cases t
  · change (openPathBoundaryWindowIndex m ((0 : Fin 2), i) : ℕ) =
      (openPathBoundaryWindowIndex m ((0 : Fin 2), j) : ℕ) at hv
    rw [hL, hL] at hv
    exact congrArg (fun k : Fin d ↦ ((0 : Fin 2), k)) (Fin.ext hv)
  · change (openPathBoundaryWindowIndex m ((0 : Fin 2), i) : ℕ) =
      (openPathBoundaryWindowIndex m ((1 : Fin 2), j) : ℕ) at hv
    rw [hL, hR] at hv
    omega
  · change (openPathBoundaryWindowIndex m ((1 : Fin 2), i) : ℕ) =
      (openPathBoundaryWindowIndex m ((0 : Fin 2), j) : ℕ) at hv
    rw [hR, hL] at hv
    omega
  · change (openPathBoundaryWindowIndex m ((1 : Fin 2), i) : ℕ) =
      (openPathBoundaryWindowIndex m ((1 : Fin 2), j) : ℕ) at hv
    rw [hR, hR] at hv
    exact congrArg (fun k : Fin d ↦ ((1 : Fin 2), k)) (Fin.ext (by omega))

theorem openPathTwoFifthsBoundaryWindowCovariance_quadratic_ge {d : ℕ} (x : (Fin 2 × Fin d) → ℝ) :
    (1 / 2) * (∑ i, x i ^ 2) ≤ x ⬝ᵥ (openPathTwoFifthsBoundaryWindowCovariance d *ᵥ x) := by
  let r : ℝ := 2 / 5
  let e (n : ℕ) := openPathBoundaryWindowIndex (d := d) n
  let A (n : ℕ) := (openPathFlatPrecision r n)⁻¹
  let B (n : ℕ) := (A n).submatrix (e n) (e n)
  let B₀ := openPathTwoFifthsBoundaryWindowCovariance d
  have hA (n : ℕ) (v : Fin (n + 1) → ℝ) : (1 / 2) * (∑ i, v i ^ 2) ≤ v ⬝ᵥ (A n *ᵥ v) := by
    have h := inverse_quadratic_ge_of_quadratic_le
      (posDef_openPathFlatPrecision (by norm_num [r]) (by norm_num [r]) n)
      (by norm_num : (0 : ℝ) < 2)
      (fun z ↦ (le_abs_self _).trans (abs_openPathFlatPrecision_quadratic_le
        (by norm_num [r] : r ∈ Icc (0 : ℝ) 1) z)) v
    exact (by ring : (1 / 2) * (∑ i, v i ^ 2) = (∑ i, v i ^ 2) / 2).le.trans h
  have hT (i j : Fin 2 × Fin d) : Tendsto (fun n ↦ B n i j) atTop (𝓝 (B₀ i j)) :=
    tendsto_openPathTwoFifthsBoundaryWindowCovariance_of_length id tendsto_id i j
  have hQ : Tendsto (fun n ↦ x ⬝ᵥ (B n *ᵥ x)) atTop (𝓝 (x ⬝ᵥ (B₀ *ᵥ x))) := by
    simp only [dotProduct, Matrix.mulVec]
    exact tendsto_finsetSum _ fun i _ ↦ (tendsto_finsetSum _ fun j _ ↦ (hT i j).mul_const (x j)).const_mul (x i)
  apply ge_of_tendsto hQ
  filter_upwards [eventually_ge_atTop (2 * d)] with n hn
  exact submatrix_quadratic_ge_of_quadratic_ge (hA n) (injective_openPathBoundaryWindowIndex hn) x

theorem posDef_openPathTwoFifthsBoundaryWindowCovariance (d : ℕ) :
    (openPathTwoFifthsBoundaryWindowCovariance d).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨(posSemidef_openPathTwoFifthsBoundaryWindowCovariance d).isHermitian, fun x hx ↦ ?_⟩
  simp only [star_trivial]
  refine (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) ?_).trans_le
    (openPathTwoFifthsBoundaryWindowCovariance_quadratic_ge x)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact (sq_pos_of_ne_zero hi).trans_le (Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i))

end NHBandPoisson
