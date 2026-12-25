module

public import NHBandPoisson.CrossoverSchurPinMarkedSpecial
public import NHBandPoisson.CrossoverSchurPinSymmetricIntegral
public import NHBandPoisson.CrossoverCanonicalPinFloorError
public import NHBandPoisson.CrossoverSchurPinDeterminantTail

/-! At arbitrary marks the centered Gaussian average has quadratic
accuracy in the pin size. This controls the actual complex Wick sum
as well as the Gaussian mean of the squared determinant. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ComplexOrder NNReal ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "F" => Fin 2
local notation "M" => Matrix F F ℂ
local notation "U[" l "]" => (GinibreHermitianComponent 2 → RingIncrements (l+1))

theorem canonicalRankTwo_marked_pin_comparison {l : ℕ} (hL : 3≤l+1) (x : U[l])
    {W η : ℝ} (hW : 0<W) (hη : 0<η) (z : F → ℂ) (A : M) (X : J[l] → M) (Y : J[l] → ComplexUnitary F) :
    let B := ginibreNormalizeSchurMassField (anchoredConeField (ginibreFrameClosedAnchoredReadout x))
    let Q := ginibreGramBlockAmplitude B
    let U := ginibreGramBlockComplement B
    let H : M := !![0,1;0,0]
    let P := ginibreRingPhysicalSchurCost x H
    let C := crossoverSchurPinSpecialMatrix z A Q U X Y
    let D := crossoverSchurPinSpecialPolynomial z A H Q U X Y
    let G := crossoverSchurPinBlockProduct C η*Real.exp (2*η⁻¹^2*crossoverSchurPinDiagonalEnergy C)
    let g := (8/3:ℝ)*η⁻¹^2
    let F₀ (u : ℂ) := ginibreRingSpecialRadialFactor z (A+u • H) Q U X Y
    let K := Real.exp (1/2)+1
    g<W →
    (∀ S : Set ℂ, MeasurableSet S → (∫⁻ u in S, ENNReal.ofReal (‖F₀ u‖^2) ∂crossoverSchurPinGaussian (W*P)) ≤
      ENNReal.ofReal (G*(W/(W-g))) * crossoverSchurPinGaussian ((W-g)*P) S) ∧
    |(∫ u, ‖F₀ u‖^2 ∂crossoverSchurPinGaussian (W*P))-‖C.det‖^2| ≤ G*(2*K)*(g*W/(W-g)^2) ∧
    ‖crossoverSchurPinWickSum (Real.toNNReal ((2*(W*P))⁻¹)) D-C.det‖ ≤ Real.sqrt G*K*(g*W/(W-g)^2) := by
  intro B Q U H P C D G g F₀ K hg
  obtain ⟨_,_,_,hPrec,hPE,_⟩ := exists_rankTwoPhysicalSchurTriangular_gaussian_with_precision x
  have hP : 0<P := hPrec.trans_eq hPE
  have hG : 0≤G := (mul_pos (crossoverSchurPinBlockProduct_pos C hη) (Real.exp_pos _)).le
  obtain ⟨hCov,hCost⟩ := canonicalRankTwoPin_mean_cost hL x
  have hU : Uᴴ*U=1 := (ginibreCanonicalConeFrame_aligned x).1
  have hg₀ : 0≤g := by dsimp [g]; positivity
  have hK : 0≤K := by dsimp [K]; positivity
  have h (u : ℂ) :
      let t := g*P*‖u‖^2
      ‖F₀ u‖^2 ≤ G*Real.exp t ∧
      |(‖F₀ u‖^2+‖F₀ (-u)‖^2)/2-‖C.det‖^2| ≤ G*(2*K*t*Real.exp t) ∧
      ‖(F₀ u+F₀ (-u))/2-C.det‖ ≤ Real.sqrt G*(K*t*Real.exp t) := by
    have hh := normSq_and_symmetric_error_ginibreRingSpecialRadialFactor_marked z A H Q U X Y hU hCov hη u
    dsimp only at hh
    rw [hCost] at hh
    norm_num only [Nat.cast_ofNat] at hh
    simpa only [show (4:ℝ)*2/3=8/3 by norm_num] using hh
  let μ := crossoverSchurPinGaussian (W*P)
  have hval : crossoverSchurPinPolynomialValue D = F₀ :=
    funext (crossoverSchurPinSpecialPolynomial_eval z A H Q U X Y)
  have hi : Integrable F₀ μ := hval ▸ integrable_crossoverSchurPinPolynomialValue _ D
  have hi₂ : Integrable (fun u ↦ ‖F₀ u‖^2) μ := hval ▸ integrable_crossoverSchurPin_norm_sq _ D
  have hInt (c : ℝ) (hc : 0≤c) (e : ℂ → ℝ)
      (he : ∀ u, e u ≤ c*((g*P*‖u‖^2)*Real.exp ((g*P)*‖u‖^2))) :
      (∫⁻ u, ENNReal.ofReal (e u) ∂μ) ≤ ENNReal.ofReal (c*(g*W/(W-g)^2)) := by
    have hh := lintegral_crossoverSchurPinGaussian_le_of_quadraticError (mul_pos hW hP)
      (mul_lt_mul_of_pos_right hg hP) (mul_nonneg hc (mul_nonneg hg₀ hP.le)) e (fun u ↦ (he u).trans_eq (by ring))
    apply hh.trans_eq
    congr 1
    rw [← sub_mul,mul_pow]
    field_simp [(sub_pos.mpr hg).ne']
  refine ⟨?_,?_,?_⟩
  · intro S hS
    have hh := setLIntegral_crossoverSchurPinGaussian_quadraticGrowth (mul_pos hW hP)
      (mul_lt_mul_of_pos_right hg hP) hG (fun u ↦ ‖F₀ u‖^2) (fun u ↦ (h u).1) S hS
    simpa only [← sub_mul,mul_div_mul_right _ _ hP.ne'] using hh
  · have he := hInt (G*(2*K)) (by positivity) _ (fun u ↦ (h u).2.1.trans_eq (by ring))
    have hh := (abs_integral_sub_le_lintegral_even_error _ hi₂ (‖C.det‖^2)).trans he
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hh
  · have he := hInt (Real.sqrt G*K) (by positivity) _ (fun u ↦ (h u).2.2.trans_eq (by ring))
    have hh := (norm_integral_sub_le_lintegral_even_error _ hi C.det).trans he
    have hh' := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hh
    change ‖(∫ u, F₀ u ∂circularGaussian (Real.toNNReal ((2*(W*P))⁻¹)))-C.det‖ ≤ _ at hh'
    rwa [← hval,integral_crossoverSchurPinPolynomialValue] at hh'

end NHBandPoisson
