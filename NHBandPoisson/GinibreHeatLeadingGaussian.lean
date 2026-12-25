module

public import NHBandPoisson.GinibreDividedHeatTail
public import NHBandPoisson.GinibreUnitarySpectralHeatWrapping

/-! The zero lift yields exactly the angular Gaussian after the
Vandermonde is factored out of the Hermite determinant. -/

@[expose] public noncomputable section

open Matrix Polynomial
open scoped BigOperators FourierTransform

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "A" => AddCircle (2*Real.pi)
local notation "M" => Matrix F F ℂ
local notation "κ" => ginibreWeylFrequencyCenter k

theorem ginibreComplexHeatGaussian_ofReal (t x : ℝ) :
    ginibreComplexHeatGaussian t (x:ℂ) = (Real.exp (-x^2/(2*t)):ℂ) := by
  unfold ginibreComplexHeatGaussian
  push_cast
  rfl

private theorem ginibreGaussian_exponent_scale (t x : ℝ) (ht : 0<t) :
    -(x/Real.sqrt t)^2/2 = -x^2/(2*t) := by
  rw [div_pow,Real.sq_sqrt ht.le]
  ring

theorem ginibreWrappedHermiteLift_real (m : ℕ) (t c x : ℝ) (n : ℤ) (ht : 0<t) :
    ginibreWrappedHermiteLift m t c n (x:ℂ) =
      let y := x-2*Real.pi*(n:ℝ)
      ((aeval (y/Real.sqrt t) (hermite m):ℝ):ℂ) *
        ginibreGaussianPhase y c * (Real.exp (-(y/Real.sqrt t)^2/2):ℂ) := by
  let y := x-2*Real.pi*(n:ℝ)
  have hLift : ginibreComplexHeatLift (x:ℂ) n = (y:ℂ) := by
    unfold ginibreComplexHeatLift y
    push_cast
    rfl
  change ginibreWrappedHermiteLift m t c n (x:ℂ) =
    ((aeval (y/Real.sqrt t) (hermite m):ℝ):ℂ) *
      ginibreGaussianPhase y c * (Real.exp (-(y/Real.sqrt t)^2/2):ℂ)
  rw [ginibreWrappedHermiteLift,hLift,← Complex.ofReal_div,ginibreComplexHermite_eval_real,
    ginibreComplexHeatGaussian_ofReal,ginibreGaussian_exponent_scale t y ht]
  have hPhase : Complex.exp (Complex.I*(c:ℂ)*(y:ℂ)) = ginibreGaussianPhase y c := by
    unfold ginibreGaussianPhase
    congr 1
    ring
  rw [hPhase]

def ginibreHeatHermiteRowFactor (t : ℝ) (m : ℕ) : ℂ :=
  ((Real.sqrt (2*Real.pi)/Real.sqrt t:ℝ):ℂ) * Complex.I^m * (((Real.sqrt t:ℂ)^m)⁻¹)^2

private theorem fourier_ginibreShiftedGaussianFourierInput_eq_lift (m : ℕ)
    (t c x : ℝ) (n : ℤ) (ht : 0<t) :
    (𝓕 (ginibreShiftedGaussianFourierInput m t c x)) (n:ℝ) =
      ((Real.sqrt (2*Real.pi)/Real.sqrt t:ℝ):ℂ) * Complex.I^m * ((Real.sqrt t:ℂ)^m)⁻¹ *
        ginibreWrappedHermiteLift m t c n (x:ℂ) := by
  rw [fourier_ginibreShiftedGaussianFourierInput _ _ _ _ _ ht,
    ginibreGaussianFourierMoment_eq_hermite,ginibreWrappedHermiteLift_real _ _ _ _ _ ht]
  rw [Complex.ofReal_inv,inv_pow]
  dsimp only
  ac_rfl

theorem ginibreWeylHeatMomentMatrix_eq_scaledHermiteColumns (t : ℝ) (θ : F → ℝ)
    (ht : 0<t) (ht1 : t≤1) (hθ : ∀ j, |θ j|≤1) :
    ginibreWeylHeatMomentMatrix t (fun j ↦ (θ j:A)) =
      Matrix.diagonal (fun i : F ↦ ginibreHeatHermiteRowFactor t i.val) *
        Matrix.of (fun i j : F ↦ ginibreHeatHolomorphicColumn i.val t κ (θ j:ℂ)) := by
  rw [ginibreWeylHeatMomentMatrix_eq_tsum_fourier t ht θ]
  ext i j
  rw [Matrix.of_apply,Matrix.diagonal_mul,Matrix.of_apply,
    ginibreHeatHolomorphicColumn_eq_scaled]
  have hθ' : ‖(θ j:ℂ)‖≤1 := by simpa only [Complex.norm_real,Real.norm_eq_abs] using hθ j
  simp_rw [fourier_ginibreShiftedGaussianFourierInput_eq_lift _ _ _ _ _ ht,tsum_mul_left]
  rw [← ginibreWrappedHermiteColumn_eq_tsum _ _ _ _ ht ht1 hθ']
  have hs : (Real.sqrt t:ℂ)^i.val ≠ 0 := by
    apply pow_ne_zero
    exact_mod_cast (Real.sqrt_pos.mpr ht).ne'
  unfold ginibreHeatHermiteRowFactor
  field_simp

def ginibreHeatDiagonalGaussian (t : ℝ) (θ : F → ℝ) : ℝ :=
  Real.exp (-(∑ j : F, (θ j)^2)/(2*t))

theorem det_ginibreHeatHolomorphicHead (t : ℝ) (θ : F → ℝ) (ht : 0<t) :
    (Matrix.of fun i j : F ↦ ginibreHeatHolomorphicHead i.val t κ (θ j:ℂ)).det =
      (Matrix.vandermonde fun j : F ↦ (θ j:ℂ)).det *
        (∏ j : F, ginibreGaussianPhase κ (θ j)) * (ginibreHeatDiagonalGaussian t θ:ℂ) := by
  let r := Real.sqrt t
  let P (i : F) : ℂ := (r:ℂ)^i.val
  let Q (j : F) : ℂ := ginibreGaussianPhase κ (θ j)*(Real.exp (-(θ j)^2/(2*t)):ℂ)
  let H : M := Matrix.of fun i j ↦ ((aeval (θ j/r) (hermite i.val):ℝ):ℂ)
  have hr : (r:ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr ht).ne'
  have hM : (Matrix.of fun i j : F ↦ ginibreHeatHolomorphicHead i.val t κ (θ j:ℂ)) =
      Matrix.diagonal P*H*Matrix.diagonal Q := by
    ext i j
    rw [Matrix.of_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,
      ginibreHeatHolomorphicHead,ginibreWrappedHermiteLift_real _ _ _ _ _ ht]
    simp only [Int.cast_zero,mul_zero,sub_zero,ginibreGaussian_exponent_scale _ _ ht]
    change _ = (r:ℂ)^i.val * ((aeval (θ j/r) (hermite i.val):ℝ):ℂ) *
      (ginibreGaussianPhase κ (θ j)*(Real.exp (-(θ j)^2/(2*t)):ℂ))
    have hφ : ginibreGaussianPhase (θ j) κ = ginibreGaussianPhase κ (θ j) := by
      unfold ginibreGaussianPhase
      congr 1
      ring
    rw [hφ]
    ac_rfl
  have hH : H.det =
      (Matrix.vandermonde fun j : F ↦ (θ j:ℂ)).det * (∏ i : F, ((r:ℂ)⁻¹)^i.val) := by
    rw [← Matrix.det_transpose H]
    change (Matrix.of fun j i : F ↦ ((aeval (θ j/r) (hermite i.val):ℝ):ℂ)).det = _
    rw [det_ginibreHermiteEvaluation]
    have h : (fun j : F ↦ ((θ j/r:ℝ):ℂ)) = fun j : F ↦ (r:ℂ)⁻¹*(θ j:ℂ) := by
      funext j
      rw [Complex.ofReal_div,div_eq_mul_inv,mul_comm]
    rw [h,det_ginibreVandermonde_mul_constant]
  have hP : (∏ i : F, P i)*(∏ i : F, ((r:ℂ)⁻¹)^i.val)=1 := by
    rw [← Finset.prod_mul_distrib]
    simp_rw [P,← mul_pow,mul_inv_cancel₀ hr,one_pow]
    simp
  have hQ : (∏ j : F, Q j) = (∏ j : F, ginibreGaussianPhase κ (θ j)) *
      (ginibreHeatDiagonalGaussian t θ:ℂ) := by
    unfold Q ginibreHeatDiagonalGaussian
    rw [Finset.prod_mul_distrib,← Complex.ofReal_prod,← Real.exp_sum]
    congr 2
    rw [← Finset.sum_div,← Finset.sum_neg_distrib]
  rw [hM,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,Matrix.det_diagonal,hH,hQ]
  calc
    _ = ((∏ i : F,P i)*(∏ i : F, ((r:ℂ)⁻¹)^i.val)) *
        ((Matrix.vandermonde fun j : F ↦ (θ j:ℂ)).det *
          (∏ j : F, ginibreGaussianPhase κ (θ j)) * (ginibreHeatDiagonalGaussian t θ:ℂ)) := by ac_rfl
    _ = _ := by rw [hP,one_mul]

end NHBandPoisson
