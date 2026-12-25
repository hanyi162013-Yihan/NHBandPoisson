module

public import NHBandPoisson.CrossoverArcWindingClipError

/-! Removing the output cutoff requires only a weighted total second
moment over windings. -/

@[expose] public noncomputable section

open MeasureTheory

namespace NHBandPoisson

set_option maxHeartbeats 2300000 in
theorem norm_crossoverArcWindingClip_error_le_weightedSecondMoment
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {T R : ℝ} (hT : 0<T) (hR : 0<R) (F : ℤ→X→ℂ)
    (hF : ∀ m,MemLp (F m) 2 μ)
    (hMom : Summable (fun m ↦ crossoverGaussianWindingWeight T m*(∫ x,‖F m x‖^2 ∂μ))) :
    ‖(∑' m : ℤ,(crossoverGaussianWindingWeight T m:ℂ)*((-1:ℂ)^m*∫ x,F m x ∂μ))-
      (∑' m : ℤ,(crossoverGaussianWindingWeight T m:ℂ)*((-1:ℂ)^m*
        ∫ x,crossoverArcDeterminantClip R (F m x) ∂μ))‖≤
      (2/R)*(∑' m : ℤ,crossoverGaussianWindingWeight T m*(∫ x,‖F m x‖^2 ∂μ)) := by
  let G := crossoverGaussianWindingWeight T
  let A (m : ℤ) := ∫ x,F m x ∂μ
  let B (m : ℤ) := ∫ x,crossoverArcDeterminantClip R (F m x) ∂μ
  let W (m : ℤ) := (G m:ℂ)*(-1:ℂ)^m
  let E (m : ℤ) := W m*(A m-B m)
  let Q (m : ℤ) := G m*(∫ x,‖F m x‖^2 ∂μ)
  have hG (m : ℤ) : 0≤G m := Real.exp_nonneg _
  have hW (m : ℤ) : ‖W m‖=G m := by
    dsimp only [W]
    rw [norm_mul,norm_zpow,norm_neg,norm_one,one_zpow,mul_one,
      Complex.norm_real,Real.norm_of_nonneg (hG m)]
  have hE (m : ℤ) : ‖E m‖≤(2/R)*Q m := by
    dsimp only [E,Q]
    rw [norm_mul,hW]
    calc
      _ ≤ G m*((2/R)*(∫ x,‖F m x‖^2 ∂μ)) :=
        mul_le_mul_of_nonneg_left
          (norm_integral_sub_crossoverArcDeterminantClip_le (hF m) hR) (Real.exp_nonneg _)
      _ = _ := by ring
  have hQsum : Summable (fun m ↦ (2/R)*Q m) := hMom.mul_left _
  have hNorm : Summable (fun m ↦ ‖E m‖) :=
    hQsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hE
  have hSB : Summable (fun m ↦ W m*B m) := by
    apply ((summable_crossoverGaussianWindingWeight hT).mul_right (R*μ.real Set.univ)).of_norm_bounded
    intro m
    rw [norm_mul,hW]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
    exact norm_integral_le_of_norm_le_const
      (Filter.Eventually.of_forall (fun x ↦ (norm_crossoverArcDeterminantClip_le hR (F m x)).1))
  have hSA : Summable (fun m ↦ W m*A m) := by
    convert hNorm.of_norm.add hSB using 1
    ext m
    dsimp only [E]
    ring
  change ‖(∑' m : ℤ,(G m:ℂ)*((-1:ℂ)^m*A m))-
    (∑' m : ℤ,(G m:ℂ)*((-1:ℂ)^m*B m))‖≤_
  simp_rw [← mul_assoc]
  change ‖(∑' m,W m*A m)-(∑' m,W m*B m)‖≤(2/R)*(∑' m,Q m)
  rw [← hSA.tsum_sub hSB]
  simp_rw [← mul_sub]
  calc
    ‖∑' m,E m‖ ≤ ∑' m,‖E m‖ := norm_tsum_le_tsum_norm hNorm
    _ ≤ ∑' m,(2/R)*Q m := hNorm.tsum_le_tsum hE hQsum
    _ = _ := tsum_mul_left

end NHBandPoisson
