module

public import NHBandPoisson.UnitIntervalOddFourier
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! Parseval's identity for the odd extension gives the energy
of a real path as the sum of its squared sine coordinates. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

theorem unitIntervalSineCoordinate_eq_integral (n : ℕ) (f : C(unitInterval, ℝ)) :
    unitIntervalSineCoordinate n f = Real.sqrt 2*
      (∫ t, f (projIcc 0 1 zero_le_one t)*unitIntervalSineWave n t ∂unitIntervalUniformReal) := by
  let P := projIcc 0 1 (show (0:ℝ) ≤ 1 from zero_le_one)
  have hS : ∀ᵐ t ∂unitIntervalUniformReal, t ∈ Icc (0:ℝ) 1 := ae_restrict_mem measurableSet_Icc
  change (∫ t, f (P t)*unitIntervalNormalizedSineMode n (P t) ∂unitIntervalUniformReal) = _
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hS] with t ht
  have he : (P t:ℝ) = t := by
    change max 0 (min 1 t) = t
    rw [min_eq_right ht.2,max_eq_right ht.1]
  rw [unitIntervalNormalizedSineMode_apply,he]
  ring

set_option maxHeartbeats 12000000 in
theorem hasSum_unitIntervalSineCoordinate_sq (f : C(unitInterval, ℝ)) :
    HasSum (fun n : ℕ ↦ (unitIntervalSineCoordinate n f)^2) (unitIntervalPathEnergy f) := by
  let P := projIcc 0 1 (show (0:ℝ) ≤ 1 from zero_le_one)
  let C (j : ℤ) := ‖fourierCoeffOn (by norm_num : (-1:ℝ)<1) (unitIntervalOddExtension f) j‖^2
  let A (j : ℤ) := ∫ t, f (P t)*Real.sin ((j:ℝ)*Real.pi*t) ∂unitIntervalUniformReal
  have hC (j : ℤ) : C j = (A j)^2 := by
    unfold C
    rw [fourierCoeffOn_unitIntervalOddExtension,norm_mul,norm_neg,Complex.norm_I,one_mul,
      Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have hAll : HasSum C (unitIntervalPathEnergy f) := by
    have h := hasSum_sq_fourierCoeffOn (by norm_num : (-1:ℝ)<1) (memLp_unitIntervalOddExtension f)
    rw [integral_norm_sq_unitIntervalOddExtension] at h
    simpa only [C,smul_eq_mul,show (1-(-1):ℝ)⁻¹* (2*unitIntervalPathEnergy f) =
      unitIntervalPathEnergy f by ring] using h
  have hEven : C.Even := by
    intro j
    simp only [hC]
    have he : A (-j) = -A j := by
      unfold A
      simp only [Int.cast_neg,neg_mul,Real.sin_neg,mul_neg,integral_neg]
    simp [he]
  have hZero : C 0 = 0 := by
    rw [hC]
    simp only [A,Int.cast_zero,zero_mul,Real.sin_zero,mul_zero,integral_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
  let e : ℕ ≃ ℕ+ :=
    { toFun := fun n ↦ ⟨n+1,by omega⟩
      invFun := fun n ↦ n.val-1
      left_inv := by intro n; rfl
      right_inv := by intro n; apply Subtype.ext; exact Nat.sub_add_cancel (Nat.one_le_of_lt n.2) }
  have hReindex : (∑' n : ℕ+, C (n:ℕ)) = ∑' n : ℕ, C ((n+1:ℕ):ℤ) :=
    (e.tsum_eq (fun n : ℕ+ ↦ C (n:ℕ))).symm
  have hT := tsum_int_eq_zero_add_two_mul_tsum_pnat hEven hAll.summable
  rw [hAll.tsum_eq,hZero,zero_add,hReindex] at hT
  simp only [nsmul_eq_mul,Nat.cast_ofNat] at hT
  have hMode (n : ℕ) : (unitIntervalSineCoordinate n f)^2 = 2*C ((n+1:ℕ):ℤ) := by
    rw [hC,unitIntervalSineCoordinate_eq_integral,mul_pow,Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ))]
    simp only [A,unitIntervalSineWave,unitIntervalSineFrequency,Int.cast_natCast,Int.cast_add,Int.cast_one,Nat.cast_add,Nat.cast_one]
    rfl
  simp only [hMode]
  have hInj : Injective (fun n : ℕ ↦ ((n+1:ℕ):ℤ)) := by
    intro m n h
    exact Nat.succ_injective (Int.ofNat_inj.mp h)
  have hPos : Summable (fun n : ℕ ↦ C ((n+1:ℕ):ℤ)) := hAll.summable.comp_injective hInj
  have h := hPos.hasSum.mul_left 2
  rw [← hT] at h
  exact h

end NHBandPoisson
