module

public import NHBandPoisson.GinibreWrappedGaussianBound
public import NHBandPoisson.GinibreGaussianFourierMoments
public import Mathlib.Analysis.Polynomial.Basic

/-! Hermite factors and the determinant phase contribute only polynomial
and bounded factors to the wrapped Gaussian tails. -/

@[expose] public noncomputable section

open Polynomial
open scoped BigOperators

namespace NHBandPoisson

def ginibreComplexHermite (m : ℕ) : ℂ[X] := (hermite m).map (Int.castRingHom ℂ)

theorem ginibreComplexHermite_eval_real (m : ℕ) (x : ℝ) :
    (ginibreComplexHermite m).eval (x:ℂ) = ((aeval x (hermite m):ℝ):ℂ) := by
  have hComp : Complex.ofRealHom.comp (algebraMap ℤ ℝ) = Int.castRingHom ℂ :=
    Subsingleton.elim _ _
  rw [ginibreComplexHermite,← hComp,← Polynomial.map_map]
  change (((hermite m).map (algebraMap ℤ ℝ)).map Complex.ofRealHom).eval
    (Complex.ofRealHom x) = _
  rw [Polynomial.eval_map_apply]
  simp only [Polynomial.aeval_def,Polynomial.eval₂_eq_eval_map]
  rfl

theorem exists_norm_ginibreComplexHermite_le (m : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ z : ℂ, ‖(ginibreComplexHermite m).eval z‖ ≤ C*(1+‖z‖)^m := by
  let p := ginibreComplexHermite m
  let S := ∑ i ∈ Finset.range (m+1), ‖p.coeff i‖
  have hS : 0≤S := Finset.sum_nonneg (fun _ _ ↦ norm_nonneg _)
  have hm0 : p.natDegree ≤ (hermite m).natDegree := Polynomial.natDegree_map_le ..
  rw [natDegree_hermite] at hm0
  have hm : p.natDegree < m+1 := Nat.lt_succ_of_le hm0
  refine ⟨1+S,by linarith,fun z ↦ ?_⟩
  change ‖p.eval z‖ ≤ _
  rw [eval_eq_sum_range' hm]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ = ∑ i ∈ Finset.range (m+1), ‖p.coeff i‖*‖z‖^i := by simp [norm_pow]
    _ ≤ ∑ i ∈ Finset.range (m+1), ‖p.coeff i‖*(1+‖z‖)^m := by
      apply Finset.sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      have hi' : i≤m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      exact (pow_le_pow_left₀ (norm_nonneg _) (by linarith) i).trans
        (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) hi')
    _ = S*(1+‖z‖)^m := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

def ginibreWrappedHermiteLift (m : ℕ) (t c : ℝ) (n : ℤ) (z : ℂ) : ℂ :=
  let w := ginibreComplexHeatLift z n
  (ginibreComplexHermite m).eval (w/(Real.sqrt t:ℂ)) *
    Complex.exp (Complex.I*(c:ℂ)*w) * ginibreComplexHeatGaussian t w

theorem differentiable_ginibreWrappedHermiteLift (m : ℕ) (t c : ℝ) (n : ℤ) :
    Differentiable ℂ (ginibreWrappedHermiteLift m t c n) := by
  unfold ginibreWrappedHermiteLift ginibreComplexHeatLift ginibreComplexHeatGaussian
  fun_prop

private theorem norm_ginibreWrappedPhase_le (c : ℝ) (n : ℤ) (z : ℂ) (hz : ‖z‖≤1) :
    ‖Complex.exp (Complex.I*(c:ℂ)*ginibreComplexHeatLift z n)‖ ≤ Real.exp |c| := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  simp only [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,one_mul,mul_zero,sub_zero,zero_sub,zero_add,
    ginibreComplexHeatLift,Complex.sub_im]
  calc
    -(c*z.im) ≤ |-(c*z.im)| := le_abs_self _
    _ = |c| * |z.im| := by rw [abs_neg,abs_mul]
    _ ≤ _ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        ((Complex.abs_im_le_norm z).trans hz) (abs_nonneg c)

private theorem ginibreComplexHeatLift_scaled_norm (t : ℝ) (ht : 0<t) (ht1 : t≤1)
    (n : ℤ) (z : ℂ) (hz : ‖z‖≤1) :
    1+‖ginibreComplexHeatLift z n/(Real.sqrt t:ℂ)‖ ≤
      (2+2*Real.pi)*(Real.sqrt t)⁻¹*(1+|(n:ℝ)|) := by
  let r := Real.sqrt t
  have hr : 0<r := Real.sqrt_pos.mpr ht
  have hr1 : r≤1 := Real.sqrt_le_one.mpr ht1
  have hw : ‖ginibreComplexHeatLift z n‖≤1+2*Real.pi*|(n:ℝ)| := by
    unfold ginibreComplexHeatLift
    exact (norm_sub_le _ _).trans (by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0≤2*Real.pi by positivity)]
      gcongr)
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]
  change 1+‖ginibreComplexHeatLift z n‖/r ≤ (2+2*Real.pi)*r⁻¹*(1+|(n:ℝ)|)
  have h : (2+2*Real.pi)*r⁻¹*(1+|(n:ℝ)|) =
      ((2+2*Real.pi)*(1+|(n:ℝ)|))/r := by ring
  have hs : 1+‖ginibreComplexHeatLift z n‖/r =
      (r+‖ginibreComplexHeatLift z n‖)/r := by field_simp
  rw [h,hs,div_le_div_iff_of_pos_right hr]
  nlinarith [Real.pi_pos, abs_nonneg (n:ℝ)]

theorem exists_ginibreWrappedHermiteLift_bounds (m : ℕ) (c : ℝ) :
    ∃ C : ℝ, 0<C ∧
      (∀ (t R : ℝ) (z : ℂ), 0<t → t≤1 → R≤1 → ‖z‖≤R →
        ‖ginibreWrappedHermiteLift m t c 0 z‖ ≤
          C*(Real.sqrt t)⁻¹^m * Real.exp (R^2/(2*t))) ∧
      (∀ (t : ℝ) (z : ℂ) (n : ℤ), 0<t → t≤1 → ‖z‖≤1 → n≠0 →
        ‖ginibreWrappedHermiteLift m t c n z‖ ≤
          C*(Real.sqrt t)⁻¹^m * Real.exp (-2/t) *
            ((1+|(n:ℝ)|)^m * Real.exp (-2*(n:ℝ)^2))) := by
  obtain ⟨C,hC,hPoly⟩ := exists_norm_ginibreComplexHermite_le m
  let K := C*(2+2*Real.pi)^m*Real.exp |c|
  have hCut (t : ℝ) (z : ℂ) (n : ℤ) (ht : 0<t) (ht1 : t≤1) (hz : ‖z‖≤1) :
      ‖ginibreWrappedHermiteLift m t c n z‖ ≤
        K*(Real.sqrt t)⁻¹^m*(1+|(n:ℝ)|)^m *
          ‖ginibreComplexHeatGaussian t (ginibreComplexHeatLift z n)‖ := by
    let w := ginibreComplexHeatLift z n
    have hP : ‖(ginibreComplexHermite m).eval (w/(Real.sqrt t:ℂ))‖ ≤
        C*((2+2*Real.pi)*(Real.sqrt t)⁻¹*(1+|(n:ℝ)|))^m :=
      (hPoly _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (ginibreComplexHeatLift_scaled_norm t ht ht1 n z hz) m) hC.le)
    unfold ginibreWrappedHermiteLift
    rw [norm_mul,norm_mul]
    calc
      _ ≤ (C*((2+2*Real.pi)*(Real.sqrt t)⁻¹*(1+|(n:ℝ)|))^m * Real.exp |c|) *
          ‖ginibreComplexHeatGaussian t w‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hP (norm_ginibreWrappedPhase_le c n z hz) (norm_nonneg _) (by positivity))
          (norm_nonneg _)
      _ = _ := by simp only [mul_pow,K]; ring
  refine ⟨K,by dsimp [K]; positivity,?_,?_⟩
  · intro t R z ht ht1 hR hz
    have h := hCut t z 0 ht ht1 (hz.trans hR)
    simp only [Int.cast_zero,abs_zero,add_zero,one_pow,mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (norm_ginibreComplexHeatGaussian_zeroLift_le t R ht z hz) (by dsimp [K]; positivity))
  · intro t z n ht ht1 hz hn
    refine (hCut t z n ht ht1 hz).trans ?_
    calc
      _ ≤ K*(Real.sqrt t)⁻¹^m*(1+|(n:ℝ)|)^m * (Real.exp (-2/t)*Real.exp (-2*(n:ℝ)^2)) :=
        mul_le_mul_of_nonneg_left (norm_ginibreComplexHeatGaussian_ne_zeroLift_le t ht ht1 z hz n hn)
          (by dsimp [K]; positivity)
      _ = _ := by ring

end NHBandPoisson
