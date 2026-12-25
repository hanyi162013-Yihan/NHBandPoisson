module

public import NHBandPoisson.CrossoverSchurPinDeterminantTail
public import NHBandPoisson.CrossoverSourcePositiveShiftedEnvelope

/-! The physical bulk translation acts on the two microscopic diagonal
marks simultaneously. At finite width it can move the center of the upper
pin, since the two regression coefficients use different site masses. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped NNReal

namespace NHBandPoisson

local notation "F" => Fin 2
local notation "M" => Matrix F F ℂ
local notation "J[" l "]" => Fin (l+1)
local notation "I[" l "]" => (J[l] × F)
local notation "T[" l "]" => Fin (2*l)

/-- Translation in the physical matrix corresponds to a common
microscopic mark of size sqrt(W L) times the physical center. -/
theorem crossoverSourcePositiveShiftedExponent_rankTwo_eq {l : ℕ} {W : ℝ} (hW : 0 < W)
    (x : GinibreHermitianComponent 2 → RingIncrements (l+1)) (s z w u : ℂ) :
    let t : ℂ := Real.sqrt (W*(l+1:ℝ)) * s
    crossoverSourcePositiveShiftedExponent W s !![z,u;0,w] x =
      W*‖s‖^2*ginibreRingPhysicalSchurCost x 1 -
        crossoverSourcePositiveFiniteCost W !![z+t,u;0,w+t] x := by
  intro t
  let r := Real.sqrt (W*(l+1:ℝ))
  have hr : 0 < r := Real.sqrt_pos.mpr (mul_pos hW (by positivity))
  have hc : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hM : s • (1:M) + ((r⁻¹:ℝ):ℂ) • !![z,u;0,w] =
      ((r⁻¹:ℝ):ℂ) • !![z+t,u;0,w+t] := by
    change _ = ((r⁻¹:ℝ):ℂ) • !![z+(r:ℂ)*s,u;0,w+(r:ℂ)*s]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.smul_apply,smul_eq_mul,mul_add,hc] <;> ring
  unfold crossoverSourcePositiveShiftedExponent crossoverSourcePositiveFiniteCost
  change (-W)*(ginibreRingPhysicalSchurCost x (s • (1:M)+((r⁻¹:ℝ):ℂ) • !![z,u;0,w]) -
    ‖s‖^2*ginibreRingPhysicalSchurCost x 1) = _
  rw [hM]
  dsimp only [r]
  ring

/-- Exact upper-pin precision and center for the full physical translated
exponent. The precision is common to every bulk center and pair of marks. -/
theorem exists_crossoverRankTwo_bulkPin_gaussian {l : ℕ} {W : ℝ} (hW : 0 < W)
    (x : GinibreHermitianComponent 2 → RingIncrements (l+1)) :
    ∃ (p : ℝ) (a b : ℂ), 0 < p ∧ ∀ s z w : ℂ,
      let t : ℂ := Real.sqrt (W*(l+1:ℝ)) * s
      let d := a*w-b*z+(a-b)*t
      let K := fun u : ℂ ↦ crossoverSourcePositiveShiftedExponent W s !![z,u;0,w] x
      (∀ u, K u = K (-d) - p * Complex.normSq (u+d)) ∧
      ∀ f : ℂ → ℂ, (∫ u : ℂ, Real.exp (K u) • f u) =
        ((Real.pi/p)*Real.exp (K (-d))) •
          ∫ v, f (v-d) ∂circularGaussian (Real.toNNReal ((2*p)⁻¹)) := by
  obtain ⟨p,a,b,hp,he⟩ := exists_crossoverSourcePositiveFiniteCost_rankTwo_gaussian hW x
  refine ⟨p,a,b,hp,?_⟩
  intro s z w t d K
  have hd : a*(w+t)-b*(z+t) = d := by dsimp only [d]; ring
  have hK (u : ℂ) : K u = K (-d) - p * Complex.normSq (u+d) := by
    dsimp only [K]
    rw [crossoverSourcePositiveShiftedExponent_rankTwo_eq hW,
      crossoverSourcePositiveShiftedExponent_rankTwo_eq hW]
    have h := (he (z+t) (w+t)).1 u
    dsimp only at h
    rw [hd] at h
    linarith only [h]
  refine ⟨hK,fun f ↦ ?_⟩
  have hNeg (u : ℂ) : -K u = -K (-d) + p*Complex.normSq (u+d) := by linarith only [hK u]
  have h := integral_schurPin_gaussian_of_square hp (-K (-d)) d (fun u ↦ -K u) hNeg f
  have hσ : Real.toNNReal ((2*p)⁻¹) = ⟨(2*p)⁻¹, by positivity⟩ := by
    ext
    exact Real.coe_toNNReal _ (by positivity)
  simpa only [neg_neg,hσ] using h

/-- Full-plane contraction of the true special determinant, including
the mixed physical bulk-source term, at every positive finite width. -/
theorem exists_integral_crossoverRankTwo_bulkPin_specialWick {l : ℕ} {W : ℝ} (hW : 0 < W)
    (x : GinibreHermitianComponent 2 → RingIncrements (l+1)) :
    ∃ (p : ℝ) (a b : ℂ), 0 < p ∧ ∀ s z w : ℂ, ∀ (ξ : F → ℂ) (A H : M)
      (Q : Matrix I[l] F ℂ) (U : Matrix I[l] T[l] ℂ) (X : J[l] → M) (Y : J[l] → ComplexUnitary F),
      let d := a*w-b*z+(a-b)*(Real.sqrt (W*(l+1:ℝ)) * s)
      let K := fun u : ℂ ↦ crossoverSourcePositiveShiftedExponent W s !![z,u;0,w] x
      (∫ u : ℂ, Real.exp (K u) • ginibreRingSpecialRadialFactor ξ (A+u • H) Q U X Y) =
        ((Real.pi/p)*Real.exp (K (-d))) • crossoverSchurPinWickSum (Real.toNNReal ((2*p)⁻¹))
          (crossoverSchurPinSpecialPolynomial ξ (A-d • H) H Q U X Y) := by
  obtain ⟨p,a,b,hp,hG⟩ := exists_crossoverRankTwo_bulkPin_gaussian hW x
  refine ⟨p,a,b,hp,?_⟩
  intro s z w ξ A H Q U X Y d K
  have h := (hG s z w).2 (fun u ↦ ginibreRingSpecialRadialFactor ξ (A+u • H) Q U X Y)
  have hv (v : ℂ) : ginibreRingSpecialRadialFactor ξ (A+(v-d) • H) Q U X Y =
      crossoverSchurPinPolynomialValue (crossoverSchurPinSpecialPolynomial ξ (A-d • H) H Q U X Y) v := by
    rw [crossoverSchurPinSpecialPolynomial_eval,sub_smul]
    congr 1
    abel
  change _ = ((Real.pi/p)*Real.exp (K (-d))) • (∫ v,
    ginibreRingSpecialRadialFactor ξ (A+(v-d) • H) Q U X Y ∂circularGaussian (Real.toNNReal ((2*p)⁻¹))) at h
  simpa only [hv,integral_crossoverSchurPinPolynomialValue] using h

end NHBandPoisson
