module

public import NHBandPoisson.OpenPathUniformRemainderTranslation
public import NHBandPoisson.OpenPathFlatTiltShift

/-! The inverse-precision direction realizes a pure endpoint tilt.
Its difference from the uniform direction has bounded absolute sum. -/

@[expose] public noncomputable section

open Set
open scoped Matrix BigOperators

namespace NHBandPoisson

def openPathFlatResponse (q : ℝ) (n : ℕ) : Fin (n + 1) → ℝ :=
  (openPathFlatPrecision q n)⁻¹ *ᵥ (fun _ ↦ 1)

theorem openPathFlatResponse_mulVec {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (n : ℕ) :
    openPathFlatPrecision q n *ᵥ openPathFlatResponse q n = fun _ ↦ 1 := by
  unfold openPathFlatResponse
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (posDef_openPathFlatPrecision hq hq' n).isUnit), Matrix.one_mulVec]

theorem openPathFlatQuadratic_covariantShift_eq {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    {n : ℕ} (x : Fin (n + 1) → ℝ) (s : ℝ) :
    let Q (y : Fin (n + 1) → ℝ) := (y ⬝ᵥ (openPathFlatPrecision q n *ᵥ y)) / 2
    Q (x + s • openPathFlatResponse q n) - Q x =
      s * (∑ i, x i) + s ^ 2 / 2 * ∑ i, openPathFlatResponse q n i := by
  intro Q
  let H := openPathFlatPrecision q n
  let v := openPathFlatResponse q n
  let e : Fin (n + 1) → ℝ := fun _ ↦ 1
  have hv : H *ᵥ v = e := openPathFlatResponse_mulVec hq hq' n
  have hA := (posDef_openPathFlatPrecision hq hq' n).isHermitian
  change Hᴴ = H at hA
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hA
  have he : v ⬝ᵥ (H *ᵥ x) = x ⬝ᵥ e := by
    have h := Matrix.dotProduct_transpose_mulVec H v x
    rwa [hA, hv] at h
  change ((x + s • v) ⬝ᵥ (H *ᵥ (x + s • v))) / 2 - (x ⬝ᵥ (H *ᵥ x)) / 2 = _
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, hv, dotProduct_add, add_dotProduct, add_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_dotProduct, he]
  simp only [dotProduct, e, Pi.smul_apply, smul_eq_mul, mul_one, v]
  rw [← Finset.sum_mul]
  ring

theorem abs_openPathFlatResponse_le {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) {n : ℕ} (i : Fin (n + 1)) :
    |openPathFlatResponse q n i| ≤ (2 * (1 - q) / 3)⁻¹ + openPathFlatDriftResponseBound q := by
  let b := (2 * (1 - q) / 3)⁻¹
  have hb : 0 ≤ b := by unfold b; positivity [sub_pos.mpr hq']
  have h := sum_abs_openPathFlatInverseResponse_sub_bulk_le hq hq' n
  change (∑ j, |openPathFlatResponse q n j - b|) ≤ _ at h
  have h' := (Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) ↦ abs_nonneg (openPathFlatResponse q n j - b))
    (Finset.mem_univ i)).trans h
  calc
    _ = |(openPathFlatResponse q n i - b) + b| := by rw [sub_add_cancel]
    _ ≤ _ := (abs_add_le _ _).trans (by rw [abs_of_nonneg hb, add_comm b]; exact add_le_add_left h' _)

theorem exists_openPathCompensatedRemainder_covariantShift_twoFifths :
    ∃ A > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ {n : ℕ} (x : Fin (n + 1) → ℝ) (s D : ℝ),
      0 ≤ D → D ≤ 1 → (∀ i, |x i| + |s| * A ≤ D) →
      |openPathCompensatedRemainder (2 / 5) (2 / 5) (x + s • openPathFlatResponse (2 / 5) n) -
        openPathCompensatedRemainder (2 / 5) (2 / 5) x| ≤
        C * (D ^ 2 + ((n + 1 : ℕ) : ℝ) * D ^ 3) * |s| := by
  let q : ℝ := 2 / 5
  let b := (2 * (1 - q) / 3)⁻¹
  let B := openPathFlatDriftResponseBound q
  let A := b + B
  have hq : 0 ≤ q := by norm_num [q]
  have hq' : q < 1 := by norm_num [q]
  have hb : 0 < b := by norm_num [b, q]
  have hB : 0 ≤ B :=
    (Finset.sum_nonneg fun i _ ↦ abs_nonneg _).trans (sum_abs_openPathFlatInverseResponse_sub_bulk_le hq hq' 0)
  have hA : 0 < A := add_pos_of_pos_of_nonneg hb hB
  obtain ⟨K, hK, hLocal⟩ := exists_openPathCompensatedRemainder_lipschitz
  obtain ⟨C, hC, hUnif⟩ := exists_openPathCompensatedRemainder_uniformShift_twoFifths
  refine ⟨A, hA, K * B + 2 * C * b, by positivity, ?_⟩
  intro n x s D hD hD₁ hx
  let v := openPathFlatResponse q n
  let y := x + s • v
  let z (i : Fin (n + 1)) := x i + s * b
  let M : ℝ := (n + 1 : ℕ)
  have hAbs (i : Fin (n + 1)) : |v i| ≤ A := abs_openPathFlatResponse_le hq hq' i
  have hy (i : Fin (n + 1)) : |y i| ≤ D := by
    change |x i + s * v i| ≤ D
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hAbs i) (abs_nonneg s))).trans (hx i)
  have hU (u : ℝ) (hu : u ∈ Icc (min 0 (s * b)) (max 0 (s * b))) (i : Fin (n + 1)) :
      |x i + u| ≤ D := by
    have hU' : |u| ≤ |s * b| := by
      apply abs_le.mpr
      exact ⟨(le_min (neg_nonpos.mpr (abs_nonneg _)) (neg_abs_le _)).trans hu.1,
        hu.2.trans (max_le (abs_nonneg _) (le_abs_self _))⟩
    rw [abs_mul, abs_of_pos hb] at hU'
    exact (abs_add_le _ _).trans ((add_le_add le_rfl
      (hU'.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hB) (abs_nonneg s)))).trans (hx i))
  have hz (i : Fin (n + 1)) : |z i| ≤ D :=
    hU (s * b) ⟨min_le_right _ _, le_max_right _ _⟩ i
  have hYZ : (∑ i, |y i - z i|) ≤ |s| * B := by
    have he (i : Fin (n + 1)) : y i - z i = s * (v i - b) := by
      change x i + s * v i - (x i + s * b) = _
      ring
    simp_rw [he, abs_mul, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_abs_openPathFlatInverseResponse_sub_bulk_le hq hq' n) (abs_nonneg s)
  have hCorr := hLocal q q D ⟨hq, hq'.le⟩ ⟨hq, hq'.le⟩ ⟨hD, hD₁⟩ y z hy hz
  have hShift := hUnif x 0 (s * b) D hD hD₁ hU
  simp only [add_zero, sub_zero, abs_mul, abs_of_pos hb] at hShift
  change |openPathCompensatedRemainder q q y - openPathCompensatedRemainder q q x| ≤ _
  refine ((abs_sub_le _ (openPathCompensatedRemainder q q z) _).trans (add_le_add
    (hCorr.trans (mul_le_mul_of_nonneg_left hYZ (by positivity))) hShift)).trans ?_
  have hSq : 0 ≤ D ^ 2 := sq_nonneg _
  have hCub : 0 ≤ M * D ^ 3 := by positivity
  calc
    _ = (K * B * D ^ 2 + C * b * (2 * D ^ 2 + M * D ^ 3)) * |s| := by ring
    _ ≤ (K * B + 2 * C * b) * (D ^ 2 + M * D ^ 3) * |s| := by
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      nlinarith only [mul_nonneg (mul_nonneg hK.le hB) hCub, mul_nonneg (mul_nonneg hC.le hb.le) hCub]

end NHBandPoisson
