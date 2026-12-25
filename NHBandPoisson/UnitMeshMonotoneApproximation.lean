module

public import NHBandPoisson.UnitMeshInterpolation
public import Mathlib.Algebra.BigOperators.Intervals

/-! Interpolation between adjacent integer values approximates a
monotone count uniformly up to the largest unit increment. -/

@[expose] public noncomputable section

open Set
open scoped BigOperators

namespace NHBandPoisson

theorem unitMeshInterpolation_centered_prefix {n : ℕ} {F : ℝ → ℝ}
    (h0 : F 0 = 0) (L : ℝ) {u : ℝ} (hu : 0 ≤ u) (hn : u ≤ n) :
    let j := ⌊u⌋₊
    unitMeshInterpolation n (fun k : ℕ ↦ F ((k+1:ℕ):ℝ)-F (k:ℝ)-L) u =
      F (j:ℝ)+(u-(j:ℝ))*(F ((j+1:ℕ):ℝ)-F (j:ℝ))-L*u := by
  intro j
  rw [unitMeshInterpolation_eq_prefix _ hu hn]
  have hSum : (∑ k ∈ Finset.range j, (F ((k+1:ℕ):ℝ)-F (k:ℝ)-L)) = F (j:ℝ)-(j:ℝ)*L := by
    rw [Finset.sum_sub_distrib,Finset.sum_range_sub (fun k : ℕ ↦ F (k:ℝ))]
    simp [h0,nsmul_eq_mul]
  rw [hSum]
  ring

theorem abs_unitMeshInterpolation_sub_centered_le {n : ℕ} {F : ℝ → ℝ}
    (h0 : F 0 = 0) (hF : MonotoneOn F (Icc 0 (n:ℝ))) (L : ℝ)
    {u : ℝ} (hu : 0 ≤ u) (hn : u < n) :
    let j := ⌊u⌋₊
    |unitMeshInterpolation n (fun k : ℕ ↦ F ((k+1:ℕ):ℝ)-F (k:ℝ)-L) u-(F u-L*u)| ≤
      F ((j+1:ℕ):ℝ)-F (j:ℝ) := by
  intro j
  have hj : (j:ℝ) ≤ u := Nat.floor_le hu
  have hj' : j < n := by exact_mod_cast hj.trans_lt hn
  have hJ : ((j+1:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.succ_le_of_lt hj'
  have hU : u < ((j+1:ℕ):ℝ) := by
    simpa only [Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one u
  have hA := hF ⟨Nat.cast_nonneg _,hj.trans hn.le⟩ ⟨hu,hn.le⟩ hj
  have hB := hF ⟨hu,hn.le⟩ ⟨Nat.cast_nonneg _,hJ⟩ hU.le
  let D := F ((j+1:ℕ):ℝ)-F (j:ℝ)
  let a := (u-(j:ℝ))*D
  let b := F u-F (j:ℝ)
  have hD : 0 ≤ D := sub_nonneg.mpr (hA.trans hB)
  have ha : 0 ≤ a := mul_nonneg (sub_nonneg.mpr hj) hD
  have hb : 0 ≤ b := sub_nonneg.mpr hA
  have hAd : a ≤ D := mul_le_of_le_one_left hD (by linarith [Nat.lt_floor_add_one u])
  have hBd : b ≤ D := by dsimp [b,D]; linarith
  have he := unitMeshInterpolation_centered_prefix (n:=n) h0 L hu hn.le
  change _ = F (j:ℝ)+a-L*u at he
  rw [he,show F (j:ℝ)+a-L*u-(F u-L*u) = a-b by dsimp [b]; ring]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem unitMeshInterpolation_centered_right {n : ℕ} {F : ℝ → ℝ} (h0 : F 0 = 0) (L : ℝ) :
    unitMeshInterpolation n (fun k : ℕ ↦ F ((k+1:ℕ):ℝ)-F (k:ℝ)-L) (n:ℝ) = F (n:ℝ)-L*(n:ℝ) := by
  simpa using (unitMeshInterpolation_centered_prefix h0 L (Nat.cast_nonneg n) le_rfl)

end NHBandPoisson
