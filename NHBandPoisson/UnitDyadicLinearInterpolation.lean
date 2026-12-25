module

public import NHBandPoisson.UnitDyadicGrid
public import NHBandPoisson.UnitMeshInterpolation
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.ContinuousMap.Compact

/-! Continuous linear interpolation on the dyadic grid and control
by the discrepancies at the two adjacent grid points. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped BigOperators

namespace NHBandPoisson

def clampedDyadicGrid (m j : ℕ) : unitInterval :=
  unitDyadicGrid m ⟨min j (2^m),Nat.lt_succ_of_le (min_le_right _ _)⟩

private theorem clampedDyadicGrid_coe_of_le {m j : ℕ} (hj : j ≤ 2^m) :
    (clampedDyadicGrid m j:ℝ) = (j:ℝ)/(2:ℝ)^m := by
  simp [clampedDyadicGrid,min_eq_left hj]

def unitDyadicLinearInterpolant (m : ℕ) (x : unitInterval → ℝ) : C(unitInterval, ℝ) :=
  let X (j : ℕ) := x (clampedDyadicGrid m j)
  ⟨fun t ↦ X 0+unitMeshInterpolation (2^m) (fun j ↦ X (j+1)-X j) ((2:ℝ)^m*(t:ℝ)),
    continuous_const.add ((continuous_unitMeshInterpolation _ _).comp
      (continuous_const.mul continuous_subtype_val))⟩

theorem measurable_unitDyadicLinearInterpolant {Ω : Type*} [MeasurableSpace Ω]
    (m : ℕ) {x : Ω → unitInterval → ℝ} (hx : ∀ t, Measurable (fun p ↦ x p t)) :
    Measurable (fun p ↦ unitDyadicLinearInterpolant m (x p)) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  change Measurable (fun p ↦ x p (clampedDyadicGrid m 0)+
    ∑ j ∈ Finset.range (2^m), unitMeshWeight ((2:ℝ)^m*(t:ℝ)) j*
      (x p (clampedDyadicGrid m (j+1))-x p (clampedDyadicGrid m j)))
  exact (hx _).add (Finset.measurable_fun_sum _ fun j _ ↦ ((hx _).sub (hx _)).const_mul _)

theorem unitDyadicLinearInterpolant_eq (m : ℕ) (x : unitInterval → ℝ) (t : unitInterval) :
    let y := (2:ℝ)^m*(t:ℝ)
    let j := ⌊y⌋₊
    let a := y-(j:ℝ)
    unitDyadicLinearInterpolant m x t = (1-a)*x (clampedDyadicGrid m j)+a*x (clampedDyadicGrid m (j+1)) := by
  intro y j a
  let X (i : ℕ) := x (clampedDyadicGrid m i)
  have hY₀ : 0 ≤ y := mul_nonneg (by positivity) t.2.1
  have hY : y ≤ ((2^m:ℕ):ℝ) := by
    rw [Nat.cast_pow,Nat.cast_ofNat]
    exact mul_le_of_le_one_right (by positivity) t.2.2
  change X 0+unitMeshInterpolation (2^m) (fun i ↦ X (i+1)-X i) y = (1-a)*X j+a*X (j+1)
  rw [unitMeshInterpolation_eq_prefix _ hY₀ hY,Finset.sum_range_sub X]
  change X 0+(X j-X 0+a*(X (j+1)-X j)) = _
  ring

private theorem abs_clampedDyadicGrid_sub_le (m : ℕ) (t : unitInterval) :
    let j := ⌊(2:ℝ)^m*(t:ℝ)⌋₊
    |(clampedDyadicGrid m j:ℝ)-(t:ℝ)| ≤ ((2:ℝ)^m)⁻¹ ∧
    |(clampedDyadicGrid m (j+1):ℝ)-(t:ℝ)| ≤ ((2:ℝ)^m)⁻¹ := by
  intro j
  let a := (2:ℝ)^m
  have ha : 0 < a := by unfold a; positivity
  have ha' : ((2^m:ℕ):ℝ) = a := by simp [a]
  have hJ := Nat.floor_le (show 0 ≤ a*(t:ℝ) from mul_nonneg ha.le t.2.1)
  have hJ' := Nat.lt_floor_add_one (a*(t:ℝ))
  change (j:ℝ) ≤ a*(t:ℝ) at hJ
  change a*(t:ℝ) < (j:ℝ)+1 at hJ'
  have hN : j ≤ 2^m := by
    have h := hJ.trans (mul_le_of_le_one_right ha.le t.2.2)
    rw [← ha'] at h
    exact_mod_cast h
  have hB (x : ℝ) (hx : |x-a*(t:ℝ)| ≤ 1) : |x/a-(t:ℝ)| ≤ a⁻¹ := by
    rw [show x/a-(t:ℝ) = (x-a*(t:ℝ))/a by field_simp [ha.ne'],
      abs_div,abs_of_pos ha,← one_div,div_le_div_iff_of_pos_right ha]
    exact hx
  constructor
  · rw [clampedDyadicGrid_coe_of_le hN]
    exact hB _ (abs_le.mpr ⟨by linarith,by linarith⟩)
  · by_cases h : j+1 ≤ 2^m
    · rw [clampedDyadicGrid_coe_of_le h,Nat.cast_add,Nat.cast_one]
      exact hB _ (abs_le.mpr ⟨by linarith,by linarith⟩)
    · have he : j = 2^m := by omega
      have hTa : a ≤ a*(t:ℝ) := by
        rw [he,ha'] at hJ
        exact hJ
      have hT : (t:ℝ) = 1 := le_antisymm t.2.2 (le_of_mul_le_mul_left (by simpa using hTa) ha)
      have hClamped : clampedDyadicGrid m (j+1) = 1 := by
        rw [← unitDyadicGrid_last m]
        exact congrArg (unitDyadicGrid m) (Fin.ext (min_eq_right (by omega : 2^m ≤ j+1)))
      rw [hClamped,hT,show ((1:unitInterval):ℝ) = 1 from rfl,sub_self,abs_zero]
      positivity

theorem abs_unitDyadicLinearInterpolant_sub_le {m : ℕ} {x : unitInterval → ℝ}
    {f : C(unitInterval, ℝ)} {ε η : ℝ}
    (hX : ∀ u, |x u-f u| ≤ ε)
    (hMod : ∀ u v : unitInterval, |(u:ℝ)-(v:ℝ)| ≤ ((2:ℝ)^m)⁻¹ → |f u-f v| ≤ η)
    (t : unitInterval) :
    |unitDyadicLinearInterpolant m x t-f t| ≤ ε+η := by
  let y := (2:ℝ)^m*(t:ℝ)
  let j := ⌊y⌋₊
  let a := y-(j:ℝ)
  let l := clampedDyadicGrid m j
  let r := clampedDyadicGrid m (j+1)
  have ha : 0 ≤ a := sub_nonneg.mpr (Nat.floor_le (mul_nonneg (by positivity) t.2.1))
  have ha' : 0 ≤ 1-a := by
    have h := Nat.lt_floor_add_one y
    change y < (j:ℝ)+1 at h
    unfold a
    linarith
  have hlr := abs_clampedDyadicGrid_sub_le m t
  have hL : |x l-f t| ≤ ε+η := calc
    _ = |(x l-f l)+(f l-f t)| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add (hX l) (hMod l t hlr.1))
  have hR : |x r-f t| ≤ ε+η := calc
    _ = |(x r-f r)+(f r-f t)| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add (hX r) (hMod r t hlr.2))
  rw [unitDyadicLinearInterpolant_eq]
  change |(1-a)*x l+a*x r-f t| ≤ _
  rw [show (1-a)*x l+a*x r-f t = (1-a)*(x l-f t)+a*(x r-f t) by ring]
  calc
    _ ≤ |(1-a)*(x l-f t)|+|a*(x r-f t)| := abs_add_le _ _
    _ ≤ (1-a)*(ε+η)+a*(ε+η) := by
      rw [abs_mul,abs_mul,abs_of_nonneg ha',abs_of_nonneg ha]
      exact add_le_add (mul_le_mul_of_nonneg_left hL ha') (mul_le_mul_of_nonneg_left hR ha)
    _ = _ := by ring

end NHBandPoisson
