module

public import NHBandPoisson.GinibreAngularMixedCubicLp

/-! Eighth moments control all fourth-order errors in the cubic
replacement and in the imaginary logarithm remainder. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal BigOperators

namespace NHBandPoisson

theorem eLpNorm_ginibre_norm_pow_four_two {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} {f : Ω → E} (hf : AEStronglyMeasurable f μ) :
    eLpNorm (fun x ↦ ‖f x‖^(4:ℕ)) 2 μ = (eLpNorm f 8 μ)^4 := by
  have h := eLpNorm_norm_rpow (p:=2) f hf (show (0:ℝ)<4 by norm_num)
  rw [show (2:ℝ≥0∞)*ENNReal.ofReal 4=8 by norm_num] at h
  simpa only [← Real.rpow_natCast,← ENNReal.rpow_natCast,Nat.cast_ofNat] using h

theorem eLpNorm_ginibreAngularQuarticError_le
    {I Ω E : Type*} [Fintype I] [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} (z : I → Ω → E) (hz : ∀ i, MemLp (z i) 8 μ)
    {v B : ℝ} (hv : 0 ≤ v) (hB : 0 ≤ B) (hNorm : ∀ i, eLpNorm (z i) 8 μ ≤ ENNReal.ofReal v)
    {R : Ω → ℝ} (hR : AEStronglyMeasurable R μ)
    (hPoint : ∀ᵐ x ∂μ, |R x| ≤ B*∑ i, ‖z i x‖^4) :
    eLpNorm R 2 μ ≤ ENNReal.ofReal (B*(Fintype.card I:ℝ)*v^4) := by
  let Q (i : I) (x : Ω) := ‖z i x‖^4
  have hQ (i : I) : eLpNorm (Q i) 2 μ ≤ ENNReal.ofReal (v^4) := by
    rw [eLpNorm_ginibre_norm_pow_four_two (hz i).aestronglyMeasurable,ENNReal.ofReal_pow hv]
    exact pow_le_pow_left' (hNorm i) _
  have hS : (fun x ↦ B*∑ i, ‖z i x‖^4) = B • ∑ i, Q i := by
    funext x
    simp only [Pi.smul_apply,smul_eq_mul,Finset.sum_apply,Q]
  have hh := eLpNorm_mono_ae_real (p:=2) hR (show ∀ᵐ x ∂μ, ‖R x‖ ≤ B*∑ i, ‖z i x‖^4 from
    by simpa only [Real.norm_eq_abs] using hPoint)
  rw [hS,eLpNorm_const_smul,← ofReal_norm,Real.norm_of_nonneg hB] at hh
  calc
    _ ≤ ENNReal.ofReal B*eLpNorm (∑ i, Q i) 2 μ := hh
    _ ≤ ENNReal.ofReal B*∑ i : I, ENNReal.ofReal (v^4) := by
      exact mul_le_mul_right ((eLpNorm_sum_le (by norm_num)).trans
        (Finset.sum_le_sum fun i _ ↦ hQ i)) _
    _ = _ := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ pow_nonneg hv _),← ENNReal.ofReal_mul hB]
      congr 1
      simp [nsmul_eq_mul,mul_assoc]

theorem ginibreQuarticScaling_sq_le {W v V : ℝ} (hW : 0 < W) (hv : 0 ≤ v)
    (hvV : v ≤ V/Real.sqrt W) :
    W^2*v^8 ≤ V^8/W^2 := by
  have hS : (Real.sqrt W)^8 = W^4 := by
    rw [show (Real.sqrt W)^8 = ((Real.sqrt W)^2)^4 by ring,Real.sq_sqrt hW.le]
  calc
    _ ≤ W^2*(V/Real.sqrt W)^8 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv hvV _) (sq_nonneg W)
    _ = _ := by rw [div_pow,hS]; field_simp

end NHBandPoisson
