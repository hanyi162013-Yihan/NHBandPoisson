module

public import NHBandPoisson.GaussianCoordinateRegression
public import NHBandPoisson.OpenPathTwoFifthsBoundaryPairLimit

/-! The regression onto the two endpoint increments has uniformly
bounded absolute column sums along a growing open path. -/

@[expose] public noncomputable section

open Filter
open scoped Matrix BigOperators Topology

namespace NHBandPoisson

theorem exists_openPathTwoFifths_coordinateRegression_sum_abs_le {I : Type*} [Fintype I] [DecidableEq I]
    (m : ℕ → ℕ) (e : (n : ℕ) → I → Fin (m n + 1)) (B₀ : Matrix I I ℝ) (hB₀ : B₀.PosDef)
    (hB : Tendsto (fun n ↦ ((openPathFlatPrecision (2 / 5) (m n))⁻¹).submatrix (e n) (e n))
      atTop (𝓝 B₀)) :
    ∃ C > (0 : ℝ), ∀ᶠ n in atTop,
      let A := (openPathFlatPrecision (2 / 5) (m n))⁻¹
      IsUnit (A.submatrix (e n) (e n)).det ∧ ∀ y : I → ℝ,
        (∑ i, |(gaussianCoordinateRegression A (e n) *ᵥ y) i|) ≤ C * ∑ j, |y j| := by
  let q : ℝ := 2 / 5
  let A (n : ℕ) := (openPathFlatPrecision q (m n))⁻¹
  let B (n : ℕ) := (A n).submatrix (e n) (e n)
  have hDet₀ : B₀.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hB₀.isUnit).ne_zero
  have hDet : ∀ᶠ n in atTop, IsUnit (B n).det := by
    have h := (continuous_id.matrix_det.continuousAt.tendsto.comp hB).eventually
      (isOpen_ne.mem_nhds hDet₀)
    exact h.mono fun _ hn ↦ IsUnit.mk0 _ hn
  have hInv : Tendsto (fun n ↦ (B n)⁻¹) atTop (𝓝 B₀⁻¹) := by
    have h : ContinuousAt Ring.inverse B₀.det := by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ hDet₀
    exact (continuousAt_matrix_inv B₀ h).tendsto.comp hB
  let D := (∑ j : I, ∑ i : I, |B₀⁻¹ i j|) + 1
  have hD : 0 < D := by unfold D; positivity
  have hBound : ∀ᶠ n in atTop, ∀ j : I, (∑ i, |(B n)⁻¹ i j|) ≤ D := by
    have h (i j : I) : Tendsto (fun n ↦ |(B n)⁻¹ i j|) atTop (𝓝 |B₀⁻¹ i j|) :=
      (continuous_abs.tendsto _).comp ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hInv) i)) j)
    have hSum := tendsto_finsetSum (s := (Finset.univ : Finset (I))) fun j _ ↦
      tendsto_finsetSum (s := (Finset.univ : Finset (I))) fun i _ ↦ h i j
    filter_upwards [hSum.eventually (Iio_mem_nhds (lt_add_one _))] with n hn j
    exact (Finset.single_le_sum (fun k _ ↦ Finset.sum_nonneg fun i _ ↦ abs_nonneg ((B n)⁻¹ i k))
      (Finset.mem_univ j)).trans hn.le
  obtain ⟨K, hK, hK'⟩ := exists_sum_abs_openPathFlatPrecision_inv_mulVec_le
    (by norm_num [q] : 1 / 4 ≤ q) (by norm_num [q] : q ≤ 1 / 2)
  refine ⟨K * D, mul_pos hK hD, ?_⟩
  filter_upwards [hDet, hBound] with n hn hInvn
  refine ⟨hn, ?_⟩
  intro y
  have hA (j : I) : (∑ i, |((A n).submatrix id (e n)) i j|) ≤ K := by
    let u : Fin (m n + 1) → ℝ := Pi.single (e n j) 1
    have hu : (∑ i, |u i|) = 1 := by
      rw [Finset.sum_eq_single (e n j)]
      · simp [u]
      · intro i _ hi
        simp [u, Pi.single_eq_of_ne hi]
      · simp
    have h := hK' (m n) u
    rw [hu, mul_one] at h
    change (∑ i, |(A n *ᵥ u) i|) ≤ K at h
    unfold u at h
    rw [Matrix.mulVec_single_one] at h
    simpa only [Matrix.submatrix_apply, id_eq, Matrix.col_apply] using h
  let y' := (B n)⁻¹ *ᵥ y
  change (∑ i, |((((A n).submatrix id (e n)) * (B n)⁻¹) *ᵥ y) i|) ≤ _
  rw [← Matrix.mulVec_mulVec]
  refine (sum_abs_matrix_mulVec_le_of_columnBound hA y').trans ?_
  exact (mul_le_mul_of_nonneg_left (sum_abs_matrix_mulVec_le_of_columnBound hInvn y) hK.le).trans_eq (by ring)

theorem exists_openPathTwoFifths_boundaryRegression_sum_abs_le
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop) :
    ∃ C > (0 : ℝ), ∀ᶠ n in atTop,
      let A := (openPathFlatPrecision (2 / 5) (m n))⁻¹
      let e := openPathBoundaryIndex (m n)
      IsUnit (A.submatrix e e).det ∧ ∀ y : Fin 2 → ℝ,
        (∑ i, |(gaussianCoordinateRegression A e *ᵥ y) i|) ≤ C * ∑ j, |y j| :=
  exists_openPathTwoFifths_coordinateRegression_sum_abs_le m (fun n ↦ openPathBoundaryIndex (m n))
    openPathTwoFifthsBoundaryPairCovariance (Matrix.PosDef.one.smul openPathTwoFifthsBoundaryVariance_pos)
    (tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦
      tendsto_openPathTwoFifthsBoundaryCovariance_of_length m hm i j)

end NHBandPoisson
