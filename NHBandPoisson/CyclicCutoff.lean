module

public import NHBandPoisson.CyclicBlockGeometry
public import NHBandPoisson.ProfileMassSplitting
public import Mathlib.Algebra.Order.Group.MinMax

/-! Cyclic cutoffs with an explicit Dirichlet bound. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

variable {ℓ : ℕ} [NeZero ℓ]

/-- A piecewise linear cutoff equal to one on the middle distance band. -/
noncomputable def profileCutoffShape (r s : ℝ) : ℝ :=
  max 0 (min 1 (min ((s - r) / r) ((12 * r - s) / r)))

private theorem profileCutoffShape_zero_left {r s : ℝ} (hr : 0 < r) (hs : s ≤ r) :
    profileCutoffShape r s = 0 := by
  unfold profileCutoffShape
  exact max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) hr.le)))

private theorem profileCutoffShape_zero_right {r s : ℝ} (hr : 0 < r) (hs : 12 * r ≤ s) :
    profileCutoffShape r s = 0 := by
  unfold profileCutoffShape
  exact max_eq_left ((min_le_right _ _).trans ((min_le_right _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) hr.le)))

private theorem profileCutoffShape_one {r s : ℝ} (hr : 0 < r) (hs₁ : 2 * r ≤ s) (hs₂ : s ≤ 11 * r) :
    profileCutoffShape r s = 1 := by
  unfold profileCutoffShape
  rw [min_eq_left (le_min ((le_div_iff₀ hr).mpr (by linarith only [hs₁]))
    ((le_div_iff₀ hr).mpr (by linarith only [hs₂]))), max_eq_right zero_le_one]

private theorem abs_profileCutoffShape_sub_le {r : ℝ} (hr : 0 < r) (s t : ℝ) :
    |profileCutoffShape r s - profileCutoffShape r t| ≤ |s - t| / r := by
  let u (s : ℝ) := (s - r) / r
  let v (s : ℝ) := (12 * r - s) / r
  let D := |s - t| / r
  have hp : 0 ≤ D := div_nonneg (abs_nonneg _) hr.le
  have hu : |u s - u t| ≤ D := by
    unfold u D
    rw [← sub_div, abs_div, abs_of_pos hr]
    rw [show s - r - (t - r) = s - t by ring]
  have hv : |v s - v t| ≤ D := by
    unfold v D
    rw [← sub_div, abs_div, abs_of_pos hr]
    rw [show 12 * r - s - (12 * r - t) = t - s by ring, abs_sub_comm]
  change |max 0 (min 1 (min (u s) (v s))) - max 0 (min 1 (min (u t) (v t)))| ≤ D
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simpa only [sub_self, abs_zero] using hp) ?_)
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simpa only [sub_self, abs_zero] using hp) ?_)
  exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le hu hv)

/-- The middle band used to cover pairs at distance in `[4r,8r)`. -/
def cyclicCutoffBand (c : Fin ℓ) (r : ℕ) : Finset (Fin ℓ) :=
  Finset.univ.filter (fun j ↦ 3 * r ≤ cyclicBlockDistance c j ∧ cyclicBlockDistance c j ≤ 9 * r)

/-- The profile direction that separates the inner ball from the middle band. -/
noncomputable def cyclicProfileCutoff (c : Fin ℓ) (r : ℕ) (j : Fin ℓ) : ℝ :=
  profileCutoffShape (r : ℝ) (cyclicBlockDistance c j : ℝ)

theorem cyclicProfileCutoff_zero_inner (c : Fin ℓ) {r : ℕ} (hr : 1 ≤ r) :
    ∀ i ∈ cyclicBlockBall c r, cyclicProfileCutoff c r i = 0 := by
  intro i hi
  apply profileCutoffShape_zero_left
  · exact_mod_cast (show 0 < r by omega)
  · exact_mod_cast mem_cyclicBlockBall.mp hi

theorem cyclicProfileCutoff_one_band (c : Fin ℓ) {r : ℕ} (hr : 1 ≤ r) :
    ∀ i ∈ cyclicCutoffBand c r, cyclicProfileCutoff c r i = 1 := by
  intro i hi
  obtain ⟨h₁,h₂⟩ := (Finset.mem_filter.mp hi).2
  apply profileCutoffShape_one
  · exact_mod_cast (show 0 < r by omega)
  · exact_mod_cast (show 2 * r ≤ cyclicBlockDistance c i by omega)
  · exact_mod_cast (show cyclicBlockDistance c i ≤ 11 * r by omega)

theorem cyclicProfileCutoff_zero_outside (c : Fin ℓ) {r : ℕ} (hr : 1 ≤ r) :
    ∀ i ∈ (cyclicBlockBall c (12 * r))ᶜ, cyclicProfileCutoff c r i = 0 := by
  intro i hi
  have he : ¬cyclicBlockDistance c i ≤ 12 * r := fun h ↦ (Finset.mem_compl.mp hi) (mem_cyclicBlockBall.mpr h)
  apply profileCutoffShape_zero_right
  · exact_mod_cast (show 0 < r by omega)
  · exact_mod_cast (show 12 * r ≤ cyclicBlockDistance c i by omega)

theorem cyclicCutoffBand_cover (c i j : Fin ℓ) (r : ℕ)
    (hi : i ∈ cyclicBlockBall c r) (h₁ : 4 * r ≤ cyclicBlockDistance i j) (h₂ : cyclicBlockDistance i j < 8 * r) :
    j ∈ cyclicCutoffBand c r := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  have hc := mem_cyclicBlockBall.mp hi
  have g₁ := cyclicBlockDistance_triangle i c j
  have g₂ := cyclicBlockDistance_triangle c i j
  rw [cyclicBlockDistance_comm i c] at g₁
  exact ⟨by omega, by omega⟩

/-- At most two edges per supported block can have a nonzero cutoff
increment, with magnitude at most the reciprocal radius. -/
theorem cyclicProfileCutoff_energy_le (c : Fin ℓ) {r : ℕ} (hr : 1 ≤ r) :
    (∑ i, (cyclicProfileCutoff c r (finRotate ℓ i) - cyclicProfileCutoff c r i) ^ 2) ≤ 50 / (r : ℝ) := by
  let H := cyclicBlockBall c (12 * r)
  let R := finRotate ℓ
  let U := H ∪ H.map R.symm.toEmbedding
  let d (i : Fin ℓ) := cyclicProfileCutoff c r (R i) - cyclicProfileCutoff c r i
  have hr₀ : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hcard : U.card ≤ 50 * r := by
    have h : U.card ≤ H.card + H.card := by
      simpa only [U, Finset.card_map] using Finset.card_union_le H (H.map R.symm.toEmbedding)
    have g : H.card ≤ 2 * (12 * r) + 1 := card_cyclicBlockBall_le c (12 * r)
    omega
  have hzero (i : Fin ℓ) (hi : i ∉ U) : d i ^ 2 = 0 := by
    have h₁ : i ∉ H := fun h ↦ hi (Finset.mem_union.mpr (Or.inl h))
    have h₂ : R i ∉ H := by
      intro h
      apply hi
      apply Finset.mem_union.mpr
      exact Or.inr (Finset.mem_map.mpr ⟨R i, h, R.symm_apply_apply i⟩)
    simp only [d, R, cyclicProfileCutoff_zero_outside c hr _ (Finset.mem_compl.mpr h₁),
      cyclicProfileCutoff_zero_outside c hr _ (Finset.mem_compl.mpr h₂), sub_zero]
    simp
  have hBound (i : Fin ℓ) : d i ^ 2 ≤ (1 / (r : ℝ)) ^ 2 := by
    rw [← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    exact (abs_profileCutoffShape_sub_le hr₀ _ _).trans
      (div_le_div_of_nonneg_right (abs_cyclicBlockDistance_finRotate_sub_le c i) hr₀.le)
  change (∑ i, d i ^ 2) ≤ _
  calc
    _ = ∑ i ∈ U, d i ^ 2 :=
      (Finset.sum_subset (Finset.subset_univ U) (fun i _ hi ↦ hzero i hi)).symm
    _ ≤ ∑ _i ∈ U, (1 / (r : ℝ)) ^ 2 := Finset.sum_le_sum fun i _ ↦ hBound i
    _ ≤ 50 / (r : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have H : (U.card : ℝ) ≤ 50 * (r : ℝ) := by exact_mod_cast hcard
      calc
        _ ≤ 50 * (r : ℝ) * ((1 / (r : ℝ)) ^ 2) := mul_le_mul_of_nonneg_right H (sq_nonneg _)
        _ = _ := by field_simp

end NHBandPoisson
