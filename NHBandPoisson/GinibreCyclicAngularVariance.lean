module

public import NHBandPoisson.GinibreCyclicAngularTail
public import NHBandPoisson.GinibreBridgeAngularQuarters

/-! Restoring the omitted geometric lags preserves the order of the
cubic variance. Short rings satisfy the same order by the marginal bound. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal BigOperators Matrix.Norms.Operator

namespace NHBandPoisson

variable {L k : ℕ}
local notation "J" => Fin L
local notation "M" => Matrix (Fin k) (Fin k) ℂ

set_option maxHeartbeats 1700000 in
theorem memLp_and_integral_sq_ginibreCyclicAngularCubic_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (hL : 0 < L)
    (z : J → Ω → M) (hz : ∀ i, MemLp (z i) 6 μ)
    {A v a r : ℝ} (hA : 0 ≤ A) (hv : 0 ≤ v) (hNorm : ∀ i, eLpNorm (z i) 6 μ ≤ ENNReal.ofReal v)
    (ha : |a| ≤ r) (hr : r < 1) :
    let F (N : ℕ) (x : Ω) := ∑ i : J, ginibreCyclicAngularCubic a N (fun j ↦ z j x) i
    let B := 192*(k:ℝ)*(v/(1-r))^3
    (8 ≤ L → MemLp (F (L/4)) 2 μ ∧ (∫ x, (F (L/4) x)^2 ∂μ) ≤ A*(L:ℝ)*B^2) →
    MemLp (F L) 2 μ ∧ (∫ x, (F L x)^2 ∂μ) ≤ (2*A+32*((1-r)⁻¹)^2+8)*(L:ℝ)*B^2 := by
  intro F B hLarge
  have hr₀ : 0 ≤ r := (abs_nonneg _).trans ha
  have hB : 0 ≤ B := by unfold B; positivity
  have hL₀ : 0 ≤ (L:ℝ) := by positivity
  have hL₁ : 1 ≤ (L:ℝ) := by exact_mod_cast hL
  have hI : 0 ≤ (1-r)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hr).le
  by_cases h8 : 8 ≤ L
  · let T := F L-F (L/4)
    have hTail : MemLp T 2 μ ∧ eLpNorm T 2 μ ≤ ENNReal.ofReal ((L:ℝ)*(B*r^(L/4))) :=
      eLpNorm_ginibreCyclicAngularCubic_tail_le z hz hv hNorm ha hr (Nat.div_le_self L 4)
    have hTailBd : eLpNorm T 2 μ ≤ ENNReal.ofReal (4*(1-r)⁻¹*B) := by
      refine hTail.2.trans (ENNReal.ofReal_le_ofReal ?_)
      calc
        _ = ((L:ℝ)*r^(L/4))*B := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (ginibreQuarterGeometricTail_le hr₀ hr L) hB
    have hTailSq := (ginibreMemLp_two_and_integral_sq_le hTail.1.aestronglyMeasurable
      (by positivity) hTailBd).2
    have hTrunc := hLarge h8
    have hEq : F L = F (L/4)+T := by unfold T; abel
    have hFull : MemLp (F L) 2 μ := hEq ▸ hTrunc.1.add hTail.1
    refine ⟨hFull,?_⟩
    have hFs := (memLp_two_iff_integrable_sq hFull.aestronglyMeasurable).mp hFull
    have hTs := (memLp_two_iff_integrable_sq hTail.1.aestronglyMeasurable).mp hTail.1
    have hQs := (memLp_two_iff_integrable_sq hTrunc.1.aestronglyMeasurable).mp hTrunc.1
    calc
      _ ≤ ∫ x, 2*((F (L/4) x)^2+(T x)^2) ∂μ := by
        apply integral_mono hFs ((hQs.add hTs).const_mul _)
        intro x
        change (F L x)^2 ≤ 2*((F (L/4) x)^2+(T x)^2)
        rw [show F L x = F (L/4) x+T x from congrFun hEq x]
        nlinarith only [sq_nonneg (F (L/4) x-T x)]
      _ = 2*((∫ x, (F (L/4) x)^2 ∂μ)+(∫ x, (T x)^2 ∂μ)) := by
        rw [integral_const_mul,integral_add hQs hTs]
      _ ≤ 2*(A*(L:ℝ)*B^2+(4*(1-r)⁻¹*B)^2) :=
        mul_le_mul_of_nonneg_left (add_le_add hTrunc.2 hTailSq) (by norm_num)
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right hL₁ (sq_nonneg (4*(1-r)⁻¹*B))
        have h' : 0 ≤ 8*(L:ℝ)*B^2 := by positivity
        nlinarith only [h,h']
  · have hTail := eLpNorm_ginibreCyclicAngularCubic_tail_le z hz hv hNorm ha hr (Nat.zero_le L)
    have hZero (x : Ω) : F 0 x = 0 := by
      simp [F,ginibreCyclicAngularCubic,ginibreCyclicGeometricSum,ginibreAngularMixedCubic]
    have hFull' : MemLp (F L) 2 μ ∧ eLpNorm (F L) 2 μ ≤ ENNReal.ofReal ((L:ℝ)*B) := by
      change MemLp (fun x ↦ F L x-F 0 x) 2 μ ∧
        eLpNorm (fun x ↦ F L x-F 0 x) 2 μ ≤ ENNReal.ofReal ((L:ℝ)*(B*r^0)) at hTail
      simpa only [hZero,sub_zero,pow_zero,mul_one] using hTail
    refine ⟨hFull'.1,?_⟩
    refine (ginibreMemLp_two_and_integral_sq_le hFull'.1.aestronglyMeasurable (by positivity) hFull'.2).2.trans ?_
    have hL₈ : (L:ℝ) ≤ 8 := by exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge h8))
    calc
      _ ≤ 8*(L:ℝ)*B^2 := by
        have h := mul_le_mul_of_nonneg_right hL₈ (mul_nonneg hL₀ (sq_nonneg B))
        nlinarith only [h]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg B)
        apply mul_le_mul_of_nonneg_right _ hL₀
        nlinarith only [hA,sq_nonneg ((1-r)⁻¹)]

theorem ginibreCubicScaling_sq_le {W v V : ℝ} (hW : 0 < W) (hv : 0 ≤ v)
    (hvV : v ≤ V/Real.sqrt W) :
    W^2*v^6 ≤ V^6/W := by
  have hs := Real.sqrt_pos.mpr hW
  have hS : (Real.sqrt W)^6 = W^3 := by
    rw [show (Real.sqrt W)^6 = ((Real.sqrt W)^2)^3 by ring,Real.sq_sqrt hW.le]
  calc
    _ ≤ W^2*(V/Real.sqrt W)^6 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv hvV _) (sq_nonneg W)
    _ = _ := by rw [div_pow,hS]; field_simp

end NHBandPoisson
