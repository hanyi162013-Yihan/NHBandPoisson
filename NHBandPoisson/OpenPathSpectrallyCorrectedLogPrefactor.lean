module

public import NHBandPoisson.OpenPathHomogeneousEnergyLipschitz
public import NHBandPoisson.OpenPathClippedSignedLogError

/-! Clipping the radius-dependent energy correction allows its signed
fluctuations to be centered with the Gaussian log-density error. -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped BigOperators

namespace NHBandPoisson

def openPathSpectrallyCorrectedLogPrefactor {n : ℕ} (q r W R : ℝ)
    (H : (Fin (n + 1) → ℝ) → ℝ) (y : Fin (n + 1) → ℝ) : ℝ :=
  let x i := openPathClipCoordinate R (y i)
  H y - W * (openPathCompensatedEnergy q q x - openPathCompensatedEnergy r r x)

theorem measurable_openPathSpectrallyCorrectedLogPrefactor {n : ℕ} (q r W R : ℝ)
    {H : (Fin (n + 1) → ℝ) → ℝ} (hH : Measurable H) :
    Measurable (openPathSpectrallyCorrectedLogPrefactor q r W R H) := by
  let P (y : Fin (n + 1) → ℝ) (i : Fin (n + 1)) := openPathClipCoordinate R (y i)
  have hP : Measurable P := .of_eval fun i ↦ by unfold P openPathClipCoordinate; fun_prop
  exact hH.sub ((((measurable_openPathCompensatedEnergy q q n).sub
    (measurable_openPathCompensatedEnergy r r n)).comp hP).const_mul W)

theorem openPathSpectrallyCorrectedLogPrefactor_eq_of_cube {n : ℕ} {q r W R : ℝ}
    (H : (Fin (n + 1) → ℝ) → ℝ) {y : Fin (n + 1) → ℝ}
    (hy : ∀ i, |y i| ≤ R) :
    openPathSpectrallyCorrectedLogPrefactor q r W R H y =
      H y - W * (openPathCompensatedEnergy q q y - openPathCompensatedEnergy r r y) := by
  unfold openPathSpectrallyCorrectedLogPrefactor
  simp only [openPathClipCoordinate_eq (hy _)]

theorem openPathSpectrallyCorrectedLogPrefactor_zero {n : ℕ} (q r W : ℝ) {R : ℝ} (hR : 0 ≤ R)
    (H : (Fin (n + 1) → ℝ) → ℝ) :
    openPathSpectrallyCorrectedLogPrefactor q r W R H 0 = H 0 := by
  rw [openPathSpectrallyCorrectedLogPrefactor_eq_of_cube H (by simpa only [Pi.zero_apply, abs_zero] using fun _ ↦ hR)]
  have h (a : ℝ) : openPathCompensatedEnergy a a (0 : Fin (n + 1) → ℝ) = 0 := by
    have he := openPathPotential_sub_zero_eq_compensated_add_boundary a (0 : Fin (n + 1) → ℝ)
    simpa only [sub_self, Pi.zero_apply, mul_zero, add_zero] using he.symm
  rw [h q, h r, sub_self, mul_zero, sub_zero]

theorem exists_abs_openPathSpectrallyCorrectedLogPrefactor_sub_le :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {q r W R L : ℝ}, 0 ≤ W → R ∈ Icc 0 1 →
      ∀ {H : (Fin (n + 1) → ℝ) → ℝ},
      (∀ x y, |H x - H y| ≤ L * ∑ i, |x i - y i|) → ∀ x y,
      |openPathSpectrallyCorrectedLogPrefactor q r W R H x -
        openPathSpectrallyCorrectedLogPrefactor q r W R H y| ≤
          (L + C * W * |q - r| * R) * ∑ i, |x i - y i| := by
  obtain ⟨C, hC, hL⟩ := exists_abs_openPathCompensatedEnergy_homogeneous_sub_lipschitz
  refine ⟨C, hC, ?_⟩
  intro n q r W R L hW hR H hH x y
  let P (z : Fin (n + 1) → ℝ) (i : Fin (n + 1)) := openPathClipCoordinate R (z i)
  let E (z : Fin (n + 1) → ℝ) := openPathCompensatedEnergy q q z - openPathCompensatedEnergy r r z
  have hP (z : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : |P z i| ≤ R := by
    unfold P
    rw [abs_openPathClipCoordinate hR.1]
    exact min_le_right _ _
  have hDist : (∑ i, |P x i - P y i|) ≤ ∑ i, |x i - y i| :=
    Finset.sum_le_sum fun i _ ↦ abs_openPathClipCoordinate_sub_le R (x i) (y i)
  have hE : |E (P x) - E (P y)| ≤ (C * |q - r| * R) * ∑ i, |x i - y i| :=
    (hL q r hR (P x) (P y) (hP x) (hP y)).trans
      (mul_le_mul_of_nonneg_left hDist (by positivity [hR.1]))
  change |H x - W * E (P x) - (H y - W * E (P y))| ≤ _
  rw [show H x - W * E (P x) - (H y - W * E (P y)) =
    (H x - H y) - W * (E (P x) - E (P y)) by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hW]
  exact (add_le_add (hH x y) (mul_le_mul_of_nonneg_left hE hW)).trans_eq (by ring)

end NHBandPoisson
