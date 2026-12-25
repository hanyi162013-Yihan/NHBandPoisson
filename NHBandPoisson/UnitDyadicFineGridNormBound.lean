module

public import NHBandPoisson.UnitDyadicGrid
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.ContinuousMap.Compact

/-! A fixed grid maximum and bounds on its finer dyadic edges
control the full continuous-path norm. -/

@[expose] public noncomputable section

open Filter Metric Set
open scoped Topology

namespace NHBandPoisson

private theorem dist_apply_unitDyadicLower_succ_le_of_edges
    (f : C(unitInterval, ℝ)) (m : ℕ) (t : unitInterval) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i : Fin (2 ^ (m + 1)), dist (f (unitDyadicGrid (m + 1) i.castSucc))
      (f (unitDyadicGrid (m + 1) i.succ)) ≤ C) :
    dist (f (unitDyadicLower m t)) (f (unitDyadicLower (m + 1) t)) ≤ C := by
  let j := (unitDyadicIndex m t).val
  have hEven {i : Fin (2 ^ (m + 1) + 1)} (hi : i.val = 2 * j) :
      unitDyadicGrid (m + 1) i = unitDyadicLower m t := by
    apply Subtype.ext
    simp only [unitDyadicGrid_val, hi, unitDyadicLower, j, Nat.cast_mul, Nat.cast_ofNat, pow_succ]
    field_simp
  rcases unitDyadicIndex_succ_val m t with hm | hm
  · have he : unitDyadicLower (m + 1) t = unitDyadicLower m t := hEven hm
    rw [he, dist_self]
    exact hC
  · have hi : 2 * j < 2 ^ (m + 1) := by
      have hI := (unitDyadicIndex (m + 1) t).isLt
      change (unitDyadicIndex (m + 1) t).val = 2 * j + 1 at hm
      rw [hm] at hI
      omega
    let i : Fin (2 ^ (m + 1)) := ⟨2 * j, hi⟩
    have he : i.succ = unitDyadicIndex (m + 1) t := Fin.ext hm.symm
    simpa only [hEven (i := i.castSucc) rfl, he, unitDyadicLower] using h i

theorem norm_le_of_unitDyadicFineGrid (f : C(unitInterval, ℝ)) (m : ℕ)
    {a C ρ : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (hρ' : ρ < 1)
    (hGrid : ∀ i : Fin (2 ^ m + 1), |f (unitDyadicGrid m i)| ≤ a)
    (hEdge : ∀ j : ℕ, ∀ i : Fin (2 ^ (m + j + 1)),
      dist (f (unitDyadicGrid (m + j + 1) i.castSucc)) (f (unitDyadicGrid (m + j + 1) i.succ)) ≤
        C * ρ ^ j) :
    ‖f‖ ≤ a + C / (1 - ρ) := by
  apply (ContinuousMap.norm_le _ (add_nonneg ha (div_nonneg hC (sub_pos.mpr hρ').le))).mpr
  intro t
  let F (j : ℕ) := f (unitDyadicLower (m + j) t)
  have hN : Tendsto (fun j : ℕ ↦ m + j) atTop atTop := by
    simpa only [Nat.add_comm] using tendsto_add_atTop_nat m
  have hT : Tendsto F atTop (𝓝 (f t)) :=
    ((f.continuous.tendsto t).comp (tendsto_unitDyadicLower t)).comp hN
  have hStep (j : ℕ) : dist (F j) (F (j + 1)) ≤ C * ρ ^ j := by
    simpa only [F, Nat.add_assoc] using dist_apply_unitDyadicLower_succ_le_of_edges
      f (m + j) t (mul_nonneg hC (pow_nonneg hρ j)) (hEdge j)
  have hDist := dist_le_of_le_geometric_of_tendsto₀ ρ C hρ' hStep hT
  have hGrid₀ : |F 0| ≤ a := by
    simpa only [F, Nat.add_zero, unitDyadicLower] using hGrid (unitDyadicIndex m t)
  rw [Real.norm_eq_abs]
  calc
    |f t| = dist (f t) 0 := by rw [Real.dist_eq, sub_zero]
    _ ≤ dist (f t) (F 0) + dist (F 0) 0 := dist_triangle _ _ _
    _ ≤ C / (1 - ρ) + a := by
      rw [dist_comm (f t), Real.dist_eq (F 0) 0, sub_zero]
      exact add_le_add hDist hGrid₀
    _ = a + C / (1 - ρ) := add_comm _ _

end NHBandPoisson
