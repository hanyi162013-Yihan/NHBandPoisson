module

public import NHBandPoisson.OpenPathFlatEnergyHessian
public import NHBandPoisson.OpenPathEnergySupportingLine

/-! Removing the boundary linear term makes the flat profile a strict
global minimizer of the open potential in a bulk range. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

/-- The exact energy change from flat with its first directional derivative removed. -/
def openPathCompensatedEnergy {n : ℕ} (q r : ℝ) (y : Fin (n + 1) → ℝ) : ℝ :=
  openPathFlatLineEnergy q r y 1 - openPathFlatLineEnergy q r y 0 -
    (((2 - 5 * q) / 12) * (y 0 - y (Fin.last n)) + (3 / 4) * (r - q) * y (Fin.last n))

/-- The remainder of one endpoint term after removing its flat tangent. -/
def openPathEndpointCompensatedEnergy (q u : ℝ) : ℝ :=
  openPathEndpointEnergy q u 1 - openPathEndpointEnergy q u 0 - ((2 - 3 * q) / 4) * u

/-- The remainder of one interior term after removing its flat tangent. -/
def openPathLocalCompensatedEnergy (q u v : ℝ) : ℝ :=
  localEnergy q u v - localEnergy q 0 0 - ((1 - q) / 3) * (v - u)

theorem openPathCompensatedEnergy_eq_sum {n : ℕ} (q r : ℝ) (y : Fin (n + 1) → ℝ) :
    openPathCompensatedEnergy q r y =
      openPathEndpointCompensatedEnergy q (y 0) +
        (∑ j : Fin n, openPathLocalCompensatedEnergy q (y j.castSucc) (y j.succ)) +
        openPathEndpointCompensatedEnergy r (-y (Fin.last n)) := by
  let L := openPathEndpointEnergy q (y 0) 1 - openPathEndpointEnergy q (y 0) 0 -
    ((2 - 3 * q) / 4) * y 0
  let R := openPathEndpointEnergy r (-y (Fin.last n)) 1 - openPathEndpointEnergy r (-y (Fin.last n)) 0 -
    ((2 - 3 * r) / 4) * (-y (Fin.last n))
  let I₁ (j : Fin n) := localEnergy q (y j.castSucc) (y j.succ)
  let I₀ (_ : Fin n) := localEnergy q 0 0
  let J (j : Fin n) := I₁ j - I₀ j - ((1 - q) / 3) * (y j.succ - y j.castSucc)
  have hJ : (∑ j, J j) = (∑ j, I₁ j) - (∑ j, I₀ j) - ((1 - q) / 3) * (y (Fin.last n) - y 0) := by
    have hA := Fin.sum_univ_succ y
    have hB := Fin.sum_univ_castSucc y
    have hTel : (∑ j : Fin n, (y j.succ - y j.castSucc)) = y (Fin.last n) - y 0 := by
      rw [Finset.sum_sub_distrib]
      linarith only [hA, hB]
    unfold J
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hTel]
  change openPathCompensatedEnergy q r y = L + (∑ j, J j) + R
  unfold openPathCompensatedEnergy
  rw [openPathFlatLineEnergy_eq, openPathFlatLineEnergy_eq, hJ]
  simp only [openPathInteriorEnergy, one_mul, zero_mul]
  dsimp only [L, R, I₁, I₀]
  ring

theorem openPathCompensatedEnergy_nonneg_strict {q r : ℝ}
    (hq : 0 ≤ q) (hq' : q < 2 / 3) (hr : 0 ≤ r) (hr' : r ≤ 2 / 3)
    {n : ℕ} (y : Fin (n + 1) → ℝ) :
    0 ≤ openPathCompensatedEnergy q r y ∧ (y ≠ 0 → 0 < openPathCompensatedEnergy q r y) := by
  let J (j : Fin n) := openPathLocalCompensatedEnergy q (y j.castSucc) (y j.succ)
  have hL := openPathEndpointEnergy_sub_tangent_nonneg hq hq'.le (y 0)
  have hR := openPathEndpointEnergy_sub_tangent_nonneg hr hr' (-y (Fin.last n))
  have hq₁ : q < 1 := by linarith only [hq']
  have hLoc (j : Fin n) := localEnergy_sub_flat_tangent_nonneg hq hq₁.le (y j.castSucc) (y j.succ)
  have hSum : 0 ≤ ∑ j, J j := Finset.sum_nonneg fun j _ ↦ (hLoc j).1
  rw [openPathCompensatedEnergy_eq_sum]
  refine ⟨add_nonneg (add_nonneg hL.1 hSum) hR.1, ?_⟩
  intro Hy
  obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by
    by_contra! h
    apply Hy
    funext i
    exact h i
  revert hi
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · intro hy
    exact (add_pos_of_pos_of_nonneg (hL.2 hq' hy) hSum).trans_le (le_add_of_nonneg_right hR.1)
  · intro hy
    have hj : 0 < J j := (hLoc j).2 hq₁ (Or.inr hy)
    have hj' : 0 < ∑ j, J j := hj.trans_le
      (Finset.single_le_sum (fun l _ ↦ (hLoc l).1) (Finset.mem_univ j))
    exact (add_pos_of_nonneg_of_pos hL.1 hj').trans_le (le_add_of_nonneg_right hR.1)

theorem openPathCompensatedEnergy_twoFifths_eq {n : ℕ} (y : Fin (n + 1) → ℝ) :
    openPathCompensatedEnergy (2 / 5) (2 / 5) y =
      openPathPotential (fun _ ↦ 2 / 5) y - openPathPotential (fun _ ↦ 2 / 5) (0 : Fin (n + 1) → ℝ) := by
  norm_num [openPathCompensatedEnergy, openPathFlatLineEnergy]
  rfl

/-- At squared spectral radius two fifths the homogeneous open potential
has a unique minimum at the flat log-mass profile. -/
theorem openPathPotential_twoFifths_flat_minimum {n : ℕ} (y : Fin (n + 1) → ℝ) :
    (openPathPotential (fun _ ↦ 2 / 5) (0 : Fin (n + 1) → ℝ) ≤ openPathPotential (fun _ ↦ 2 / 5) y) ∧
      (y ≠ 0 → openPathPotential (fun _ ↦ 2 / 5) (0 : Fin (n + 1) → ℝ) <
        openPathPotential (fun _ ↦ 2 / 5) y) := by
  have h := openPathCompensatedEnergy_nonneg_strict
    (q := 2 / 5) (r := 2 / 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) y
  rw [openPathCompensatedEnergy_twoFifths_eq] at h
  exact ⟨sub_nonneg.mp h.1, fun hy ↦ sub_pos.mp (h.2 hy)⟩

end NHBandPoisson
