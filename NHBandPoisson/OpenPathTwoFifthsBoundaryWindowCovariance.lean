module

public import NHBandPoisson.OpenPathTwoFifthsHalfLineInverse

/-! Finite windows viewed from the two ends converge to copies of the
half-line Green function. The covariance between the two ends vanishes. -/

@[expose] public noncomputable section

open Filter
open scoped BigOperators Matrix Topology

namespace NHBandPoisson

def openPathBoundaryWindowLeftIndex (m j : ℕ) : Fin (m + 1) :=
  ⟨min j m, Nat.lt_succ_of_le (min_le_right _ _)⟩

def openPathBoundaryWindowIndex (m : ℕ) {d : ℕ} (i : Fin 2 × Fin d) : Fin (m + 1) :=
  let j := openPathBoundaryWindowLeftIndex m (i.2 : ℕ)
  if i.1 = 0 then j else j.rev

def openPathTwoFifthsBoundaryWindowCovariance (d : ℕ) : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ :=
  fun i j ↦ if i.1 = j.1 then openPathTwoFifthsHalfLineGreen (i.2 : ℕ) (j.2 : ℕ) else 0

theorem openPathFlatPrecision_inv_twoFifths_rev (n : ℕ) (i j : Fin (n + 2)) :
    (openPathFlatPrecision (2 / 5) (n + 1))⁻¹ i.rev j.rev =
      (openPathFlatPrecision (2 / 5) (n + 1))⁻¹ i j := by
  let H := openPathFlatPrecision (2 / 5) (n + 1)
  let e : Fin (n + 2) → ℝ := Pi.single j 1
  let f : Fin (n + 2) → ℝ := Pi.single j.rev 1
  let u := H⁻¹ *ᵥ e
  let v (i : Fin (n + 2)) := u i.rev
  have hDet : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det _).mp
    (posDef_openPathFlatPrecision (by norm_num) (by norm_num) (n + 1)).isUnit
  have hu : H *ᵥ u = e := by
    unfold u
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hDet, Matrix.one_mulVec]
  have hv : H *ᵥ v = f := by
    funext k
    change (H *ᵥ (fun p ↦ u p.rev)) k = f k
    rw [openPathFlatPrecision_twoFifths_mulVec_rev, hu]
    unfold f e
    simp only [Pi.single_apply, Fin.rev_eq_iff]
  have h : H⁻¹ *ᵥ f = v := by
    rw [← hv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hDet, Matrix.one_mulVec]
  unfold f v u e at h
  rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one] at h
  have he := congrFun h i.rev
  simpa only [Matrix.col_apply, Fin.rev_rev] using he

theorem exists_abs_openPathFlatPrecision_inv_twoFifths_le :
    ∃ B > (0 : ℝ), ∀ m (i j : Fin (m + 1)), |(openPathFlatPrecision (2 / 5) m)⁻¹ i j| ≤ B := by
  obtain ⟨B, hB, hBound⟩ := exists_sum_abs_openPathFlatPrecision_inv_mulVec_le
    (by norm_num : (1 / 4 : ℝ) ≤ 2 / 5) (by norm_num : (2 / 5 : ℝ) ≤ 1 / 2)
  refine ⟨B, hB, fun m i j ↦ ?_⟩
  let A := (openPathFlatPrecision (2 / 5) m)⁻¹
  let v : Fin (m + 1) → ℝ := Pi.single j 1
  have hv : (∑ k, |v k|) = 1 := by
    rw [Finset.sum_eq_single j]
    · simp [v]
    · intro k _ hk
      simp [v, Pi.single_eq_of_ne hk]
    · simp
  have h := hBound m v
  rw [hv, mul_one] at h
  have hI := Finset.single_le_sum (s := Finset.univ) (fun k _ ↦ abs_nonneg ((A *ᵥ v) k)) (Finset.mem_univ i)
  have he : (A *ᵥ v) i = A i j := by
    unfold v
    rw [Matrix.mulVec_single_one, Matrix.col_apply]
  rw [he] at hI
  exact hI.trans h

theorem tendsto_openPathFlatPrecision_inv_twoFifths_sub_halfLineGreen
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop) (i : (n : ℕ) → Fin (m n + 1)) (j : ℕ) :
    Tendsto (fun n ↦ (openPathFlatPrecision (2 / 5) (m n))⁻¹ (i n)
      (openPathBoundaryWindowLeftIndex (m n) j) - openPathTwoFifthsHalfLineGreen (i n : ℕ) j) atTop (𝓝 0) := by
  let N (n : ℕ) := m n - 1
  have hN : Tendsto N atTop atTop := tendsto_atTop.mpr fun k ↦ by
    filter_upwards [hm.eventually_ge_atTop (k + 1)] with n hn
    change k ≤ m n - 1
    omega
  obtain ⟨B, hB, hBound⟩ := exists_abs_openPathFlatPrecision_inv_twoFifths_le
  have h := ((continuous_abs.tendsto 0).comp ((tendsto_openPathTwoFifthsHalfLineResidual_zero j).comp hN)).mul_const B
  simp only [abs_zero, zero_mul, Function.comp_def] at h
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ h
  filter_upwards [hm.eventually_ge_atTop (j + 1)] with n hn
  have hAligned (a b : ℕ) (h : a + 1 = b) (i : Fin (b + 1)) (k : Fin (a + 1)) :
      |(openPathFlatPrecision (2 / 5) b)⁻¹ i (k.castSucc.cast (congrArg (· + 1) h)) -
        openPathTwoFifthsHalfLineGreen (i : ℕ) (k : ℕ)| ≤
        |openPathTwoFifthsHalfLineResidual a (k : ℕ)| * B := by
    subst b
    rw [Fin.cast_eq_self, openPathFlatPrecision_inv_twoFifthsHalfLineGreen_eq]
    rw [show ∀ x y : ℝ, x - y - x = -y by intro x y; ring, abs_neg, abs_mul]
    exact mul_le_mul_of_nonneg_left (hBound _ _ _) (abs_nonneg _)
  have he : N n + 1 = m n := by unfold N; omega
  have hj : j < N n + 1 := by omega
  let j' : Fin (N n + 1) := ⟨j, hj⟩
  have hJ : j'.castSucc.cast (congrArg (· + 1) he) = openPathBoundaryWindowLeftIndex (m n) j := by
    apply Fin.ext
    change j = min j (m n)
    rw [min_eq_left (by omega : j ≤ m n)]
  rw [← hJ]
  exact hAligned (N n) (m n) he (i n) j'

theorem openPathFlatPrecision_inv_twoFifths_rev_all (m : ℕ) (i j : Fin (m + 1)) :
    (openPathFlatPrecision (2 / 5) m)⁻¹ i.rev j.rev =
      (openPathFlatPrecision (2 / 5) m)⁻¹ i j := by
  cases m with
  | zero =>
      rw [show i.rev = i from (Fin.eq_zero i.rev).trans (Fin.eq_zero i).symm,
        show j.rev = j from (Fin.eq_zero j.rev).trans (Fin.eq_zero j).symm]
  | succ n => exact openPathFlatPrecision_inv_twoFifths_rev n i j

theorem openPathFlatPrecision_inv_twoFifths_symm (m : ℕ) (i j : Fin (m + 1)) :
    (openPathFlatPrecision (2 / 5) m)⁻¹ i j = (openPathFlatPrecision (2 / 5) m)⁻¹ j i := by
  have h := (posDef_openPathFlatPrecision (by norm_num : (0 : ℝ) ≤ 2 / 5) (by norm_num) m).inv.isHermitian
  have he := congrFun (congrFun h j) i
  simpa only [Matrix.conjTranspose_apply, star_trivial] using he

theorem tendsto_openPathFlatPrecision_inv_twoFifths_left_window (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (i j : ℕ) :
    Tendsto (fun n ↦ (openPathFlatPrecision (2 / 5) (m n))⁻¹
      (openPathBoundaryWindowLeftIndex (m n) i) (openPathBoundaryWindowLeftIndex (m n) j)) atTop
      (𝓝 (openPathTwoFifthsHalfLineGreen i j)) := by
  let a (n : ℕ) := openPathBoundaryWindowLeftIndex (m n) i
  have h := tendsto_openPathFlatPrecision_inv_twoFifths_sub_halfLineGreen m hm a j
  have hG : Tendsto (fun n ↦ openPathTwoFifthsHalfLineGreen (a n : ℕ) j) atTop
      (𝓝 (openPathTwoFifthsHalfLineGreen i j)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hm.eventually_ge_atTop i] with n hn
    change openPathTwoFifthsHalfLineGreen i j = openPathTwoFifthsHalfLineGreen (min i (m n)) j
    rw [min_eq_left hn]
  have hv := h.add hG
  rw [zero_add] at hv
  exact hv.congr fun n ↦ sub_add_cancel _ _

theorem tendsto_openPathFlatPrecision_inv_twoFifths_cross_window (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (i j : ℕ) :
    Tendsto (fun n ↦ (openPathFlatPrecision (2 / 5) (m n))⁻¹
      (openPathBoundaryWindowLeftIndex (m n) i).rev (openPathBoundaryWindowLeftIndex (m n) j)) atTop (𝓝 0) := by
  let a (n : ℕ) := (openPathBoundaryWindowLeftIndex (m n) i).rev
  have h := tendsto_openPathFlatPrecision_inv_twoFifths_sub_halfLineGreen m hm a j
  have hV : Tendsto (fun n ↦ (a n : ℕ)) atTop atTop := by
    refine tendsto_atTop.2 fun b ↦ ?_
    filter_upwards [hm.eventually_ge_atTop (b + i)] with n hn
    change b ≤ (m n + 1) - (min i (m n) + 1)
    have hh := min_le_left i (m n)
    omega
  have hv := h.add ((tendsto_openPathTwoFifthsHalfLineGreen_zero j).comp hV)
  rw [zero_add] at hv
  exact hv.congr fun n ↦ sub_add_cancel _ _

theorem tendsto_openPathTwoFifthsBoundaryWindowCovariance_of_length
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop) {d : ℕ} (i j : Fin 2 × Fin d) :
    Tendsto (fun n ↦ (((openPathFlatPrecision (2 / 5) (m n))⁻¹).submatrix
        (openPathBoundaryWindowIndex (m n)) (openPathBoundaryWindowIndex (m n))) i j) atTop
      (𝓝 (openPathTwoFifthsBoundaryWindowCovariance d i j)) := by
  rcases i with ⟨s, i⟩
  rcases j with ⟨t, j⟩
  fin_cases s <;> fin_cases t
  · simpa [openPathBoundaryWindowIndex, openPathTwoFifthsBoundaryWindowCovariance] using
      tendsto_openPathFlatPrecision_inv_twoFifths_left_window m hm (i : ℕ) (j : ℕ)
  · have h := tendsto_openPathFlatPrecision_inv_twoFifths_cross_window m hm (j : ℕ) (i : ℕ)
    refine h.congr fun n ↦ ?_
    simpa [openPathBoundaryWindowIndex, openPathTwoFifthsBoundaryWindowCovariance] using
      openPathFlatPrecision_inv_twoFifths_symm (m n)
        (openPathBoundaryWindowLeftIndex (m n) (j : ℕ)).rev (openPathBoundaryWindowLeftIndex (m n) (i : ℕ))
  · simpa [openPathBoundaryWindowIndex, openPathTwoFifthsBoundaryWindowCovariance] using
      tendsto_openPathFlatPrecision_inv_twoFifths_cross_window m hm (i : ℕ) (j : ℕ)
  · have h := tendsto_openPathFlatPrecision_inv_twoFifths_left_window m hm (i : ℕ) (j : ℕ)
    refine h.congr fun n ↦ ?_
    simpa [openPathBoundaryWindowIndex, openPathTwoFifthsBoundaryWindowCovariance] using
      (openPathFlatPrecision_inv_twoFifths_rev_all (m n)
        (openPathBoundaryWindowLeftIndex (m n) (i : ℕ)) (openPathBoundaryWindowLeftIndex (m n) (j : ℕ))).symm

end NHBandPoisson
