module

public import NHBandPoisson.GinibreHeatPrincipalLifts

/-! The Vandermonde-weighted heat density has a Gaussian majorant
on the whole principal eigenangle cube. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "P" => ginibreTriangularDimension k

def ginibreHeatLiftWeight (k : ℕ) (n : Fin k → ℤ) : ℝ :=
  ∏ i : Fin k, (1+|(n i:ℝ)|)^(ginibreTriangularDimension k) *
    Real.exp (-(Real.pi^2/2)*(n i:ℝ)^2/2)

theorem summable_ginibreHeatLiftWeight (k : ℕ) : Summable (ginibreHeatLiftWeight k) := by
  have h := summable_ginibreShiftedGaussian_mul_pow (ginibreTriangularDimension k) 0
    (Real.pi^2/2) (by positivity)
  unfold ginibreHeatLiftWeight
  simpa only [sub_zero] using summable_ginibreProductOnFin
    h (fun n ↦ by positivity) k

theorem ginibreHeatWrappedTerm_majorant (t : ℝ) (θ : F → ℝ) (n : F → ℤ)
    (ht : 0<t) (ht₁ : t≤1) (hθ : ∀ i, |θ i|≤Real.pi) :
    ‖ginibreWeylHeatWrappedTerm t θ n‖ ≤
      (4*Real.pi/Real.sqrt t)^P *
        Real.exp (-(∑ i : F, (θ i)^2)/(4*t)) * ginibreHeatLiftWeight k n := by
  let y := ginibreWeylHeatAngleLift θ n
  let r := Real.sqrt t
  let B (i : F) := 1+|(n i:ℝ)|
  let N := ∏ i : F, B i
  have hr : 0<r := Real.sqrt_pos.mpr ht
  have hN (i : F) : B i ≤ N := by
    simpa only [Finset.prod_singleton] using
      (Finset.prod_le_prod_of_subset_of_one_le₀
        (Finset.singleton_subset_iff.mpr (Finset.mem_univ i))
        (f:=B) (fun j _ ↦ by dsimp [B]; positivity)
        (fun j _ _ ↦ le_add_of_nonneg_right (abs_nonneg _)))
  have hY (i : F) : |y i| ≤ 2*Real.pi*N :=
    (ginibrePrincipalLift_abs_bounds (θ i) (n i) (hθ i)).2.2.trans
      (mul_le_mul_of_nonneg_left (hN i) (by positivity))
  have hPair (p : FlagLowerEntry k) :
      ‖Complex.I*((y p.2.val/r:ℝ):ℂ)-Complex.I*((y p.1/r:ℝ):ℂ)‖ ≤ 4*Real.pi/r*N := by
    rw [← mul_sub,norm_mul,Complex.norm_I,one_mul,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs,← sub_div,abs_div,abs_of_pos hr]
    apply (div_le_iff₀ hr).mpr
    have h := (abs_sub (y p.2.val) (y p.1)).trans
      (add_le_add (hY p.2.val) (hY p.1))
    convert h using 1
    field_simp
    ring
  have hDet : ‖(Matrix.vandermonde fun i : F ↦ Complex.I*((y i/r:ℝ):ℂ)).det‖ ≤
      (4*Real.pi/r)^P * ∏ i : F, (B i)^P := by
    rw [det_ginibreVandermonde_pairs,norm_prod]
    calc
      _ ≤ ∏ _ : FlagLowerEntry k, (4*Real.pi/r*N) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun p _ ↦ hPair p)
      _ = _ := by
        rw [Finset.prod_const,Finset.card_univ,card_ginibreFlagLowerEntry,mul_pow,Finset.prod_pow]
  have hG : (∏ i : F, Real.exp (-(y i/r)^2/2)) ≤
      Real.exp (-(∑ i : F, (θ i)^2)/(4*t)) *
        ∏ i : F, Real.exp (-(Real.pi^2/2)*(n i:ℝ)^2/2) := by
    rw [← Real.exp_sum,← Real.exp_sum,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hR : r^2=t := Real.sq_sqrt ht.le
    have hE : (∑ i : F, -(y i/r)^2/2) = -(∑ i : F, (y i)^2)/(2*t) := by
      calc
        _ = ∑ i : F, (-(y i)^2)/(2*t) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [div_pow,hR]
          ring
        _ = _ := by rw [← Finset.sum_div,Finset.sum_neg_distrib]
    have hL : (∑ i : F, -(Real.pi^2/2)*(n i:ℝ)^2/2) =
        -(Real.pi^2/2)*(∑ i : F, (n i:ℝ)^2)/2 := by
      rw [← Finset.sum_div,Finset.mul_sum]
    rw [hE,hL,div_le_iff₀ (show 0<2*t by positivity)]
    obtain ⟨h₁,h₂⟩ := ginibrePrincipalLift_sum_sq_bounds θ n hθ
    have hS : 0≤∑ i : F, (n i:ℝ)^2 := Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
    have hw := mul_le_mul_of_nonneg_right ht₁
      (mul_nonneg (sq_nonneg Real.pi) hS)
    field_simp
    nlinarith
  unfold ginibreWeylHeatWrappedTerm
  change ‖(∏ i : F, ginibreGaussianPhase (y i) (ginibreWeylFrequencyCenter k) *
      (Real.exp (-(y i/r)^2/2):ℂ)) *
      (Matrix.vandermonde fun i : F ↦ Complex.I*((y i/r:ℝ):ℂ)).det‖≤_
  simp only [norm_mul,norm_prod,norm_ginibreGaussianPhase,one_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul hG hDet (norm_nonneg _) (by positivity)).trans_eq ?_
  unfold ginibreHeatLiftWeight
  rw [Finset.prod_mul_distrib]
  dsimp [B]
  ac_rfl

end NHBandPoisson
