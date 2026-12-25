module

public import NHBandPoisson.CrossoverRadialInterpolationGrid
public import NHBandPoisson.GinibreRadialPolynomialIntegral

/-! The finite-rank contour error is a sum of weighted evaluations
on a fixed bounded grid, with exponentially small sum of absolute weights. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped BigOperators NNReal Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {k p : ℕ}

local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "E" => Fin k × Fin k
local notation "T" => Fin (p+1)

def crossoverRadialContourGridWeight (w : ℝ) (n : ℕ) (Ξ : M) (t : E→T) : ℂ :=
  ginibreNormalizedRadialTest w n Ξ (crossoverRadialGridBasis t) -
    ∫ A, crossoverRadialGridBasis t (A-Ξ) ∂ginibreScaledWishartLaw w (k+n) k

theorem integrable_crossoverRadialGridBasis_tilted (hk : 0<k) (w : ℝ≥0) (hw : 0<w)
    (n : ℕ) (Ξ : M) (t : E→T) :
    Integrable (fun A : M ↦ (A+Ξ).det^n*crossoverRadialGridBasis t A)
      (ginibreScaledWishartLaw (w:ℝ) k k) := by
  obtain ⟨C,hC,hGrow⟩ := exists_norm_crossoverRadialGridBasis_le (k:=k) (p:=p)
  let K := ((k.factorial:ℝ)*(1+‖Ξ‖)^k)^n
  refine integrable_ginibreScaledWishartLaw_of_norm_le hk le_rfl w hw _
    (((continuous_id.add continuous_const).matrix_det.pow n).mul
      (differentiable_crossoverRadialGridBasis t).continuous).measurable (k*n+k*k*p)
    (show 0≤K*C by unfold K; positivity) ?_
  intro A
  have hBound : ‖A+Ξ‖≤(1+‖Ξ‖)*(1+‖A‖) := by
    nlinarith only [norm_add_le A Ξ,mul_nonneg (norm_nonneg Ξ) (norm_nonneg A)]
  have hDet : ‖(A+Ξ).det‖ ≤ (k.factorial:ℝ)*((1+‖Ξ‖)*(1+‖A‖))^k := by
    simpa only [Fintype.card_fin,Fintype.card_perm] using norm_det_le_of_entries_le (A+Ξ)
      (fun i j ↦ (Matrix.norm_entry_le_entrywise_sup_norm (A+Ξ) (i:=i) (j:=j)).trans hBound)
  rw [norm_mul,norm_pow]
  exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hDet _) (hGrow t A)
    (norm_nonneg _) (by positivity)).trans_eq (by
    unfold K
    rw [pow_add,mul_pow (1+‖Ξ‖),← mul_assoc,mul_pow,mul_pow,← pow_mul]
    ring)

theorem integrable_crossoverRadialGridBasis_shifted (hk : 0<k) (w : ℝ≥0) (hw : 0<w)
    (n : ℕ) (Ξ : M) (t : E→T) :
    Integrable (fun A : M ↦ crossoverRadialGridBasis t (A-Ξ))
      (ginibreScaledWishartLaw (w:ℝ) (k+n) k) := by
  obtain ⟨C,hC,hGrow⟩ := exists_norm_crossoverRadialGridBasis_le (k:=k) (p:=p)
  refine integrable_ginibreScaledWishartLaw_of_norm_le hk (by omega) w hw _
    ((differentiable_crossoverRadialGridBasis t).continuous.comp (continuous_id.sub continuous_const)).measurable
    (k*k*p) (show 0≤C*(1+‖Ξ‖)^(k*k*p) by positivity) ?_
  intro A
  rw [mul_assoc,← mul_pow]
  refine (hGrow t _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) hC.le)
  nlinarith only [norm_sub_le A Ξ,mul_nonneg (norm_nonneg Ξ) (norm_nonneg A)]

set_option maxHeartbeats 4000000 in
theorem ginibreNormalizedRadialTest_monomial_eq_grid (hk : 0<k) (w : ℝ≥0) (hw : 0<w)
    (n : ℕ) (Ξ : M) (a : Fin p→Option E) :
    ginibreNormalizedRadialTest (w:ℝ) n Ξ (ginibreRadialMonomial a) =
      (∫ A,ginibreRadialMonomial a (A-Ξ) ∂ginibreScaledWishartLaw (w:ℝ) (k+n) k) +
      ∑ t : E→T,crossoverRadialContourGridWeight (w:ℝ) n Ξ t *
        ginibreRadialMonomial a (crossoverRadialGridNode t) := by
  let f (t : E→T) := crossoverRadialGridBasis t
  let b (t : E→T) := ginibreRadialMonomial a (crossoverRadialGridNode t)
  have hInterp (A : M) : ginibreRadialMonomial a A = ∑ t,f t A*b t :=
    crossoverRadialGridBasis_interpolates_monomial a A
  have hTilt (A : M) : (A+Ξ).det^n*ginibreRadialMonomial a A =
      ∑ t,(A+Ξ).det^n*f t A*b t := by rw [hInterp,Finset.mul_sum]; simp only [mul_assoc]
  have hI₁ (t : E→T) (_ : t∈Finset.univ) :
      Integrable (fun A : M ↦ (A+Ξ).det^n*f t A*b t) (ginibreScaledWishartLaw (w:ℝ) k k) :=
    (integrable_crossoverRadialGridBasis_tilted hk w hw n Ξ t).mul_const _
  have hI₂ (t : E→T) (_ : t∈Finset.univ) :
      Integrable (fun A : M ↦ f t (A-Ξ)*b t) (ginibreScaledWishartLaw (w:ℝ) (k+n) k) :=
    (integrable_crossoverRadialGridBasis_shifted hk w hw n Ξ t).mul_const _
  have h₁ : ginibreNormalizedRadialTest (w:ℝ) n Ξ (ginibreRadialMonomial a) =
      ∑ t,ginibreNormalizedRadialTest (w:ℝ) n Ξ (f t)*b t := by
    unfold ginibreNormalizedRadialTest
    simp_rw [hTilt,integral_finsetSum _ hI₁,integral_mul_const,Finset.mul_sum,Finset.smul_sum,
      Complex.real_smul,mul_assoc]
  have h₂ : (∫ A,ginibreRadialMonomial a (A-Ξ) ∂ginibreScaledWishartLaw (w:ℝ) (k+n) k) =
      ∑ t,(∫ A,f t (A-Ξ) ∂ginibreScaledWishartLaw (w:ℝ) (k+n) k)*b t := by
    simp_rw [hInterp,integral_finsetSum _ hI₂,integral_mul_const]
  rw [h₁,h₂,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun t _ ↦ by
    change _ = _ + (ginibreNormalizedRadialTest (w:ℝ) n Ξ (f t) -
      (∫ A,f t (A-Ξ) ∂ginibreScaledWishartLaw (w:ℝ) (k+n) k))*b t
    ring

theorem exists_crossoverRadialContourGridWeight_total_le (hk : 0<k) {qMax : ℝ}
    (h₀ : 0≤qMax) (h₁ : qMax<1) :
    ∃ b σ C : ℝ, 0<b ∧ 0<σ ∧ 0<C ∧ ∀ (n : ℕ),4*(k*k*p)≤k+n →
      ∀ q : ℝ,0≤q → q≤qMax → ∀ Ξ : M,‖Ξ-q • (1:M)‖≤b →
      let w : ℝ := ((k+n:ℕ):ℝ)
      (∑ t : E→T,‖crossoverRadialContourGridWeight w n Ξ t‖) ≤ C*Real.exp (-σ*w) := by
  obtain ⟨A,hA,hGrow⟩ := exists_norm_crossoverRadialGridBasis_le (k:=k) (p:=p)
  obtain ⟨b,hb,σ,hσ,D,hD,H⟩ := exists_norm_ginibreRadialTranslation_le_exp hk (k*k*p) hA.le h₀ h₁
  let C := (Fintype.card (E→T):ℝ)*D
  have hC : 0<C := mul_pos (Nat.cast_pos.mpr Fintype.card_pos) hD
  refine ⟨b,σ,C,hb,hσ,hC,?_⟩
  intro n hn q hq hqMax Ξ hΞ w
  have hw : 0<w := Nat.cast_pos.mpr (by omega)
  have h (t : E→T) : ‖crossoverRadialContourGridWeight w n Ξ t‖ ≤ D*Real.exp (-σ*w) := by
    unfold crossoverRadialContourGridWeight
    rw [ginibreNormalizedRadialTest_eq_integral _ hw _ _ _
      (differentiable_crossoverRadialGridBasis t).continuous.measurable]
    exact H n hn _ (differentiable_crossoverRadialGridBasis t) (hGrow t) q hq hqMax Ξ hΞ
  calc
    _ ≤ ∑ _t : E→T,D*Real.exp (-σ*w) := Finset.sum_le_sum fun t _ ↦ h t
    _ = _ := by simp only [C,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc]

end NHBandPoisson
