module

public import NHBandPoisson.GinibreUnitaryHeatLocal
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Principal eigenangles minimize the size of their lattice lifts.
The same lifts grow at least linearly in the integer shift. -/

@[expose] public noncomputable section

open Filter Matrix
open scoped BigOperators Topology

namespace NHBandPoisson

theorem ginibrePrincipalLift_abs_bounds (x : ℝ) (n : ℤ) (hx : |x|≤Real.pi) :
    |x|≤|x-2*Real.pi*(n:ℝ)| ∧
    Real.pi*|(n:ℝ)|≤|x-2*Real.pi*(n:ℝ)| ∧
    |x-2*Real.pi*(n:ℝ)|≤2*Real.pi*(1+|(n:ℝ)|) := by
  have h₁ := abs_sub_le (2*Real.pi*(n:ℝ)) x 0
  rw [sub_zero,sub_zero,abs_sub_comm (2*Real.pi*(n:ℝ)) x,abs_mul,
    abs_of_pos (by positivity : 0<2*Real.pi)] at h₁
  have h₂ := abs_sub (x) (2*Real.pi*(n:ℝ))
  rw [abs_mul,abs_of_pos (by positivity : 0<2*Real.pi)] at h₂
  refine ⟨?_, ?_, by linarith [Real.pi_pos]⟩
  · rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have h : (1:ℝ)≤|(n:ℝ)| := by
        rw [← Int.cast_abs, ← Nat.cast_natAbs (α:=ℝ) n]
        exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hn))
      nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr h)]
  · rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have h : (1:ℝ)≤|(n:ℝ)| := by
        rw [← Int.cast_abs, ← Nat.cast_natAbs (α:=ℝ) n]
        exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hn))
      nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr h)]

theorem ginibrePrincipalLift_sum_sq_bounds {k : ℕ} (θ : Fin k → ℝ) (n : Fin k → ℤ)
    (hθ : ∀ i, |θ i|≤Real.pi) :
    (∑ i : Fin k, (θ i)^2) ≤ ∑ i : Fin k, (ginibreWeylHeatAngleLift θ n i)^2 ∧
    Real.pi^2*(∑ i : Fin k, (n i:ℝ)^2) ≤
      ∑ i : Fin k, (ginibreWeylHeatAngleLift θ n i)^2 := by
  constructor
  · apply Finset.sum_le_sum
    intro i _
    simpa only [sq_abs,ginibreWeylHeatAngleLift] using pow_le_pow_left₀ (abs_nonneg (θ i))
      (ginibrePrincipalLift_abs_bounds (θ i) (n i) (hθ i)).1 2
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    simpa only [mul_pow,sq_abs,ginibreWeylHeatAngleLift] using pow_le_pow_left₀ (by positivity)
      (ginibrePrincipalLift_abs_bounds (θ i) (n i) (hθ i)).2.1 2

theorem ginibreHeat_neg_rpow_absorb (m : ℝ) (b : ℝ) (hb : 0<b) :
    ∃ t₀ : ℝ, 0<t₀ ∧ ∀ t : ℝ, 0<t → t≤t₀ →
      t^(-m)*Real.exp (-(2*b)/t) ≤ Real.exp (-b/t) := by
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero m b hb
  obtain ⟨M,hM⟩ := eventually_atTop.mp (h.eventually (eventually_le_nhds (show (0:ℝ)<1 by norm_num)))
  refine ⟨(max M 1)⁻¹, by positivity, fun t ht ht₀ ↦ ?_⟩
  have hB : 0<max M 1 := (show (0:ℝ)<1 by norm_num).trans_le (le_max_right M 1)
  have hT : M≤t⁻¹ := (le_max_left M 1).trans (le_inv_comm₀ hB ht |>.mpr ht₀)
  calc
    _ = ((t⁻¹)^m*Real.exp (-b*t⁻¹))*Real.exp (-b/t) := by
      rw [Real.rpow_neg ht.le, Real.inv_rpow ht.le, mul_assoc,← Real.exp_add]
      congr 2
      ring
    _ ≤ 1*Real.exp (-b/t) := mul_le_mul_of_nonneg_right (hM _ hT) (Real.exp_nonneg _)
    _ = _ := one_mul _

end NHBandPoisson
