module

public import NHBandPoisson.CrossoverArcUniformClipRemoval
public import NHBandPoisson.CrossoverGaussianWindingSum

/-! The signed winding sum inherits the uniform output truncation
error from the second moment in each winding sector. -/

@[expose] public noncomputable section

open MeasureTheory

namespace NHBandPoisson

theorem crossoverGaussianWindingWeight_mono_time {T U : ℝ} (hT : 0<T) (hTU : T≤U) (m : ℤ) :
    crossoverGaussianWindingWeight T m≤crossoverGaussianWindingWeight U m := by
  unfold crossoverGaussianWindingWeight
  apply Real.exp_le_exp.mpr
  have h := div_le_div_of_nonneg_left (by positivity : 0≤2*Real.pi^2) hT hTU
  simpa only [neg_mul] using neg_le_neg (mul_le_mul_of_nonneg_right h (sq_nonneg (m:ℝ)))

set_option maxHeartbeats 2500000 in
theorem norm_crossoverArcWindingClip_error_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {T : ℝ} (hT : 0<T) {R : ℝ} (hR : 0<R)
    (F : ℤ→X→ℂ) (hF : ∀ m,MemLp (F m) 2 μ) {C : ℝ}
    (hMom : ∀ m,(∫ x,‖F m x‖^2 ∂μ)≤C) :
    ‖(∑' m : ℤ,(crossoverGaussianWindingWeight T m:ℂ)*((-1:ℂ)^m*∫ x,F m x ∂μ))-
      (∑' m : ℤ,(crossoverGaussianWindingWeight T m:ℂ)*((-1:ℂ)^m*
        ∫ x,crossoverArcDeterminantClip R (F m x) ∂μ))‖≤
      (2*C/R)*(∑' m : ℤ,crossoverGaussianWindingWeight T m) := by
  let G := crossoverGaussianWindingWeight T
  let A (m : ℤ) := ∫ x,F m x ∂μ
  let B (m : ℤ) := ∫ x,crossoverArcDeterminantClip R (F m x) ∂μ
  let W (m : ℤ) := (G m:ℂ)*(-1:ℂ)^m
  let s := 2*C/R
  let q := R*μ.real Set.univ
  have hG (m : ℤ) : 0≤G m := Real.exp_nonneg _
  have hW (m : ℤ) : ‖W m‖=G m := by
    dsimp only [W]
    rw [norm_mul,norm_zpow,norm_neg,norm_one,one_zpow,mul_one,
      Complex.norm_real,Real.norm_of_nonneg (hG m)]
  have hAB (m : ℤ) : ‖A m-B m‖≤s := by
    refine (norm_integral_sub_crossoverArcDeterminantClip_le (hF m) hR).trans ?_
    exact (mul_le_mul_of_nonneg_left (hMom m) (by positivity)).trans_eq (by dsimp only [s]; ring)
  have hB (m : ℤ) : ‖B m‖≤q := norm_integral_le_of_norm_le_const
    (Filter.Eventually.of_forall (fun x ↦ (norm_crossoverArcDeterminantClip_le hR (F m x)).1))
  have hA (m : ℤ) : ‖A m‖≤s+q := by
    rw [← sub_add_cancel (A m) (B m)]
    exact (norm_add_le _ _).trans (add_le_add (hAB m) (hB m))
  have hGsum : Summable G := summable_crossoverGaussianWindingWeight hT
  have hSA : Summable (fun m ↦ W m*A m) :=
    (hGsum.mul_right (s+q)).of_norm_bounded fun m ↦ by
      rw [norm_mul,hW]
      exact mul_le_mul_of_nonneg_left (hA m) (hG m)
  have hSB : Summable (fun m ↦ W m*B m) :=
    (hGsum.mul_right q).of_norm_bounded fun m ↦ by
      rw [norm_mul,hW]
      exact mul_le_mul_of_nonneg_left (hB m) (hG m)
  let E (m : ℤ) := W m*A m-W m*B m
  have hE (m : ℤ) : ‖E m‖≤G m*s := by
    dsimp only [E]
    rw [← mul_sub,norm_mul,hW]
    exact mul_le_mul_of_nonneg_left (hAB m) (hG m)
  have hRsum := hGsum.mul_right s
  have hNorm : Summable (fun m ↦ ‖E m‖) :=
    hRsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hE
  change ‖(∑' m : ℤ,(G m:ℂ)*((-1:ℂ)^m*A m))-
    (∑' m : ℤ,(G m:ℂ)*((-1:ℂ)^m*B m))‖≤s*(∑' m,G m)
  simp_rw [← mul_assoc]
  change ‖(∑' m,W m*A m)-(∑' m,W m*B m)‖≤_
  rw [← hSA.tsum_sub hSB]
  calc
    ‖∑' m,E m‖ ≤ ∑' m,‖E m‖ := norm_tsum_le_tsum_norm hNorm
    _ ≤ ∑' m,G m*s := hNorm.tsum_le_tsum hE hRsum
    _ = _ := by rw [tsum_mul_right,mul_comm]

end NHBandPoisson
