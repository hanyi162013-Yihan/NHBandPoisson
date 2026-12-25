module

public import NHBandPoisson.OpenPathCovariantRemainderTranslation
public import NHBandPoisson.OpenPathHomogeneousEnergyPerturbation

/-! The local cubic cancellation at squared radius 2/5 is stable
under a small change in the homogeneous radius. -/

@[expose] public noncomputable section

open Set
open scoped BigOperators Matrix Topology

namespace NHBandPoisson

theorem exists_openPathFlatResponse_uniform_boundary_bound :
    ∃ B > (0 : ℝ), ∀ q ∈ Icc (1 / 4 : ℝ) (1 / 2), ∀ n,
      (∑ i, |openPathFlatResponse q n i - (2 * (1 - q) / 3)⁻¹|) ≤ B := by
  have hC : ContinuousOn openPathFlatDriftResponseBound (Icc (1 / 4 : ℝ) (1 / 2)) := by
    intro q hq
    have hq' : 0 < 1 - q := sub_pos.mpr (hq.2.trans_lt (by norm_num))
    apply ContinuousAt.continuousWithinAt
    unfold openPathFlatDriftResponseBound openFirstBoundaryInverseL1Bound exactBoundaryInverseCoefficientBound
      openBulkInverseL1Bound
    fun_prop (disch := positivity)
  obtain ⟨D, hD⟩ := isCompact_Icc.bddAbove_image hC
  refine ⟨max 1 D, by positivity, ?_⟩
  intro q hq n
  exact (sum_abs_openPathFlatInverseResponse_sub_bulk_le
    ((by norm_num : (0 : ℝ) ≤ 1 / 4).trans hq.1) (hq.2.trans_lt (by norm_num)) n).trans
      ((hD (mem_image_of_mem _ hq)).trans (le_max_right _ _))

theorem openPathCompensatedRemainder_homogeneous_affine {n : ℕ}
    (q : ℝ) (x : Fin (n + 1) → ℝ) :
    openPathCompensatedRemainder q q x =
      (1 - q) * openPathCompensatedRemainder 0 0 x + q * openPathCompensatedRemainder 1 1 x := by
  unfold openPathCompensatedRemainder
  rw [openPathCompensatedEnergy_homogeneous_affine q x]
  simp only [openPathFlatPrecision_dotProduct, quadraticOpenBulkPrecision_dotProduct]
  ring

theorem exists_openPathCompensatedRemainder_varying_covariantShift :
    ∃ A > (0 : ℝ), ∃ K > (0 : ℝ), ∀ q ∈ Icc (1 / 4 : ℝ) (1 / 2),
      ∀ {n : ℕ} (y : Fin (n + 1) → ℝ) (h R : ℝ), R ∈ Icc 0 1 →
        (∀ i, |y i| + |h| * A ≤ R) →
        |openPathCompensatedRemainder q q (y + h • openPathFlatResponse q n) -
          openPathCompensatedRemainder q q y| ≤
          K * (R ^ 2 + ((n + 1 : ℕ) : ℝ) * R ^ 3 +
            |q - 2 / 5| * ((n + 1 : ℕ) : ℝ) * R ^ 2) * |h| := by
  obtain ⟨B, hB, hBoundary⟩ := exists_openPathFlatResponse_uniform_boundary_bound
  obtain ⟨C, hC, hLip⟩ := exists_openPathCompensatedRemainder_lipschitz
  obtain ⟨D, hD, hSlope⟩ := exists_openPathCompensatedRemainder_uniformShift_twoFifths
  let A := 3 + B
  let K := 6 * D + C * B + 2 * C * A
  refine ⟨A, by unfold A; positivity, K, by unfold K; positivity, ?_⟩
  intro q hq n y h R hR hy
  let r : ℝ := 2 / 5
  let b := (2 * (1 - q) / 3)⁻¹
  let v := openPathFlatResponse q n
  let y' := y + h • v
  let y₀ (i : Fin (n + 1)) := y i + h * b
  let M : ℝ := (n + 1 : ℕ)
  let δ := |q - r|
  have hq' : q < 1 := hq.2.trans_lt (by norm_num)
  have hb₀ : 0 ≤ b := by unfold b; positivity [sub_pos.mpr hq']
  have hb : b ≤ 3 := by
    unfold b
    have hA : 0 < 2 * (1 - q) / 3 := div_pos (mul_pos (by norm_num) (sub_pos.mpr hq')) (by norm_num)
    rw [← one_div, div_le_iff₀ hA]
    linarith only [hq.2]
  have hbA : b ≤ A := hb.trans (le_add_of_nonneg_right hB.le)
  have hv (i : Fin (n + 1)) : |v i| ≤ A := by
    have h := (Finset.single_le_sum (fun j _ ↦ abs_nonneg (v j - b)) (Finset.mem_univ i)).trans (hBoundary q hq n)
    calc
      _ = |(v i - b) + b| := by rw [sub_add_cancel]
      _ ≤ B + b := (abs_add_le _ _).trans (by rw [abs_of_nonneg hb₀]; exact add_le_add h le_rfl)
      _ ≤ A := by unfold A; linarith only [hb]
  have hA : 0 ≤ A := by unfold A; positivity
  have hyR (i : Fin (n + 1)) : |y i| ≤ R :=
    (le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) hA)).trans (hy i)
  have hy' (i : Fin (n + 1)) : |y' i| ≤ R := by
    change |y i + h * v i| ≤ R
    exact (abs_add_le _ _).trans (by
      rw [abs_mul]
      exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hv i) (abs_nonneg _))).trans (hy i))
  have hu (u : ℝ) (hu : u ∈ Icc (min 0 (h * b)) (max 0 (h * b))) (i : Fin (n + 1)) :
      |y i + u| ≤ R := by
    have hAb : |h * b| = |h| * b := by rw [abs_mul, abs_of_nonneg hb₀]
    have hA' : |u| ≤ |h * b| := abs_le.mpr
      ⟨(le_min (neg_nonpos.mpr (abs_nonneg _)) (neg_abs_le _)).trans hu.1,
        hu.2.trans (max_le (abs_nonneg _) (le_abs_self _))⟩
    rw [hAb] at hA'
    exact (abs_add_le _ _).trans
      ((add_le_add le_rfl (hA'.trans (mul_le_mul_of_nonneg_left hbA (abs_nonneg _)))).trans (hy i))
  have hy₀ (i : Fin (n + 1)) : |y₀ i| ≤ R :=
    hu (h * b) ⟨min_le_right _ _, le_max_right _ _⟩ i
  have hDiff : (∑ i, |y' i - y₀ i|) ≤ |h| * B := by
    have he (i : Fin (n + 1)) : y' i - y₀ i = h * (v i - b) := by
      change y i + h * v i - (y i + h * b) = _
      ring
    simp_rw [he, abs_mul, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hBoundary q hq n) (abs_nonneg _)
  have hDist : (∑ i, |y' i - y i|) ≤ |h| * A * M := by
    have he (i : Fin (n + 1)) : y' i - y i = h * v i := by
      change y i + h * v i - y i = _
      ring
    calc
      _ ≤ ∑ _i : Fin (n + 1), |h| * A := Finset.sum_le_sum fun i _ ↦ by
        rw [he, abs_mul]
        exact mul_le_mul_of_nonneg_left (hv i) (abs_nonneg _)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, M]; ring
  let E (q : ℝ) := openPathCompensatedRemainder (n := n) q q
  have hRr : r ∈ Icc (0 : ℝ) 1 := by norm_num [r]
  have hTr := hSlope y 0 (h * b) R hR.1 hR.2 hu
  simp only [add_zero, sub_zero, abs_mul, abs_of_nonneg hb₀] at hTr
  have hS : |E r y₀ - E r y| ≤ 3 * D * (2 * R ^ 2 + M * R ^ 3) * |h| := by
    refine hTr.trans ?_
    have hC₀ : 0 ≤ D * (2 * R ^ 2 + M * R ^ 3) := by unfold M; positivity [hR.1]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (abs_nonneg _)) hC₀).trans_eq (by ring)
  have hL : |E r y' - E r y₀| ≤ C * R ^ 2 * (|h| * B) :=
    (hLip r r R hRr hRr hR y' y₀ hy' hy₀).trans (mul_le_mul_of_nonneg_left hDiff (by positivity))
  have hP : |(E q y' - E q y) - (E r y' - E r y)| ≤ 2 * C * δ * R ^ 2 * (|h| * A * M) := by
    have he : (E q y' - E q y) - (E r y' - E r y) =
        (q - r) * ((E 1 y' - E 1 y) - (E 0 y' - E 0 y)) := by
      unfold E
      rw [openPathCompensatedRemainder_homogeneous_affine q y',
        openPathCompensatedRemainder_homogeneous_affine q y,
        openPathCompensatedRemainder_homogeneous_affine r y',
        openPathCompensatedRemainder_homogeneous_affine r y]
      ring
    rw [he, abs_mul]
    have h₀ := hLip 0 0 R (by norm_num) (by norm_num) hR y' y hy' hyR
    have h₁ := hLip 1 1 R (by norm_num) (by norm_num) hR y' y hy' hyR
    have h := (abs_sub (E 1 y' - E 1 y) (E 0 y' - E 0 y)).trans (add_le_add h₁ h₀)
    refine (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans ?_
    change δ * (C * R ^ 2 * ∑ i, |y' i - y i| + C * R ^ 2 * ∑ i, |y' i - y i|) ≤ _
    rw [show δ * (C * R ^ 2 * ∑ i, |y' i - y i| + C * R ^ 2 * ∑ i, |y' i - y i|) =
      (2 * C * δ * R ^ 2) * ∑ i, |y' i - y i| by ring]
    exact mul_le_mul_of_nonneg_left hDist (by unfold δ; positivity)
  change |E q y' - E q y| ≤ _
  rw [show E q y' - E q y =
    ((E q y' - E q y) - (E r y' - E r y)) + ((E r y' - E r y₀) + (E r y₀ - E r y)) by ring]
  refine (abs_add_le _ _).trans (add_le_add hP ((abs_add_le _ _).trans (add_le_add hL hS))) |>.trans ?_
  have h₀ : 6 * D + C * B ≤ K := le_add_of_nonneg_right (by positivity)
  have h₁ : 3 * D ≤ K := by unfold K; linarith only [hD, mul_nonneg hC.le hB.le, mul_nonneg (by positivity : 0 ≤ 2 * C) hA]
  have h₂ : 2 * C * A ≤ K := le_add_of_nonneg_left (by positivity)
  have hsum := add_le_add (add_le_add (mul_le_mul_of_nonneg_right h₀ (sq_nonneg R))
    (mul_le_mul_of_nonneg_right h₁ (by unfold M; positivity [hR.1] : 0 ≤ M * R ^ 3)))
    (mul_le_mul_of_nonneg_right h₂ (by unfold δ M; positivity : 0 ≤ δ * M * R ^ 2))
  refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_right hsum (abs_nonneg h)) |>.trans_eq (by ring)
  ring

end NHBandPoisson
