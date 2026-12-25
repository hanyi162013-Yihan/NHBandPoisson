module

public import NHBandPoisson.CircularGaussianMonomialMoments
public import NHBandPoisson.CrossoverRankTwoFiniteSchurSource
public import NHBandPoisson.GinibreRingRadialReplacement

/-! Centering a rank-two pin converts the finite special determinant
to a polynomial in a circular Gaussian and its conjugate. Only matching
bidegrees survive the pin integral. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped NNReal ComplexConjugate

namespace NHBandPoisson

local notation "P" => MvPolynomial (Fin 2) ℂ

def crossoverSchurPinPolynomialValue (p : P) (u : ℂ) : ℂ :=
  MvPolynomial.eval ![u,conj u] p

def crossoverSchurPinWickSum (σ : ℝ≥0) (p : P) : ℂ :=
  ∑ d ∈ p.support, if d 0 = d 1 then
    p.coeff d * ((d 0).factorial : ℂ) * (2*(σ:ℝ):ℂ)^(d 0) else 0

private theorem schurPin_value_sum (p : P) (u : ℂ) :
    crossoverSchurPinPolynomialValue p u =
      ∑ d ∈ p.support, p.coeff d * (u^(d 0) * conj (u^(d 1))) := by
  simp [crossoverSchurPinPolynomialValue, MvPolynomial.eval_eq', Fin.prod_univ_two]

theorem integrable_crossoverSchurPinPolynomialValue (σ : ℝ≥0) (p : P) :
    Integrable (crossoverSchurPinPolynomialValue p) (circularGaussian σ) := by
  simp_rw [funext (schurPin_value_sum p)]
  apply integrable_finsetSum
  intro d _
  exact (integrable_circularGaussian_monomial σ (d 0) (d 1)).const_mul (p.coeff d)

theorem integral_crossoverSchurPinPolynomialValue (σ : ℝ≥0) (p : P) :
    (∫ u, crossoverSchurPinPolynomialValue p u ∂circularGaussian σ) = crossoverSchurPinWickSum σ p := by
  simp_rw [schurPin_value_sum]
  rw [integral_finsetSum _ (fun d _ ↦ (integrable_circularGaussian_monomial σ (d 0) (d 1)).const_mul (p.coeff d))]
  apply Finset.sum_congr rfl
  intro d _
  rw [integral_const_mul,integral_circularGaussian_monomial]
  by_cases h : d 0 = d 1 <;> simp [h,mul_assoc]

local notation "F" => Fin 2
local notation "M" => Matrix F F ℂ
local notation "J[" l "]" => Fin (l+1)
local notation "I[" l "]" => (J[l] × F)
local notation "T[" l "]" => Fin (2*l)

/-- A centered polynomial for the actual finite special radial factor.
The input upper matrix may vary along any complex affine line. -/
def crossoverSchurPinSpecialPolynomial {l : ℕ} (z : F → ℂ) (A H : M)
    (Q : Matrix I[l] F ℂ) (U : Matrix I[l] T[l] ℂ) (X : J[l] → M) (Y : J[l] → ComplexUnitary F) : P :=
  let proj := ginibreProjectedFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q U
  let M₀ := ginibreFormalSpecialMatrix (RingHom.id ℂ) (proj A) z
    (fun i ↦ Uᴴ*ginibreRingAmplitudeBlock i*U)
    (fun i ↦ flagComplementCovariance (ginibreRingAmplitudeActive i) Q U)
    (fun i ↦ X i*(Y i).val) (fun i ↦ (Y i).valᴴ)
  let D : Matrix (T[l] × F) (T[l] × F) ℂ := Matrix.blockDiagonal (fun _ ↦ -(proj H))
  let N : Matrix (T[l] × F) (T[l] × F) ℂ := Matrix.blockDiagonal (fun _ ↦ -(proj H)ᴴ)
  let M₁ := Matrix.fromBlocks D 0 0 (0 : Matrix (T[l] × F) (T[l] × F) ℂ)
  let M₂ := Matrix.fromBlocks (0 : Matrix (T[l] × F) (T[l] × F) ℂ) 0 0 N
  (Matrix.of (fun i j ↦ MvPolynomial.C (M₀ i j) +
    MvPolynomial.X (0:F)*MvPolynomial.C (M₁ i j) + MvPolynomial.X (1:F)*MvPolynomial.C (M₂ i j))).det

theorem crossoverSchurPinSpecialPolynomial_eval {l : ℕ} (z : F → ℂ) (A H : M)
    (Q : Matrix I[l] F ℂ) (U : Matrix I[l] T[l] ℂ) (X : J[l] → M) (Y : J[l] → ComplexUnitary F) (u : ℂ) :
    crossoverSchurPinPolynomialValue (crossoverSchurPinSpecialPolynomial z A H Q U X Y) u =
      ginibreRingSpecialRadialFactor z (A + u • H) Q U X Y := by
  let proj := ginibreProjectedFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q U
  have hProj : proj (A+u • H) = proj A + u • proj H := by
    simp only [proj,ginibreProjectedFlagMean,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
      Finset.sum_add_distrib,← Finset.smul_sum]
  unfold crossoverSchurPinPolynomialValue crossoverSchurPinSpecialPolynomial ginibreRingSpecialRadialFactor
  rw [RingHom.map_det]
  congr 1
  change _ = ginibreFormalSpecialMatrix _ (proj (A+u • H)) _ _ _ _ _
  rw [hProj]
  ext i j
  rcases i with ⟨i,a⟩|⟨i,a⟩ <;> rcases j with ⟨j,b⟩|⟨j,b⟩ <;> by_cases hab : a = b <;>
    simp [ginibreFormalSpecialMatrix, Matrix.blockDiagonal, Matrix.conjTranspose_apply,
      Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, hab, proj] <;> ring

/-- Exact contraction of the special radial determinant in the actual
microscopic Schur pin integral, allowing arbitrary radial and angular data. -/
theorem exists_integral_crossoverRankTwoSchurPin_specialWick {l : ℕ} {W : ℝ} (hW : 0 < W)
    (x : GinibreHermitianComponent 2 → RingIncrements (l+1)) :
    ∃ (p : ℝ) (a b : ℂ), 0 < p ∧ ∀ z w : ℂ, ∀ (ξ : F → ℂ) (A H : M)
      (Q : Matrix I[l] F ℂ) (U : Matrix I[l] T[l] ℂ) (X : J[l] → M) (Y : J[l] → ComplexUnitary F),
      let d := a*w-b*z
      let E := fun u : ℂ ↦ crossoverSourcePositiveFiniteCost W !![z,u;0,w] x
      (∫ u : ℂ, Real.exp (-E u) • ginibreRingSpecialRadialFactor ξ (A + u • H) Q U X Y) =
        ((Real.pi/p)*Real.exp (-E (-d))) •
          crossoverSchurPinWickSum (Real.toNNReal ((2*p)⁻¹))
            (crossoverSchurPinSpecialPolynomial ξ (A-d • H) H Q U X Y) := by
  obtain ⟨p,a,b,hp,he⟩ := exists_crossoverSourcePositiveFiniteCost_rankTwo_gaussian hW x
  refine ⟨p,a,b,hp,?_⟩
  intro z w ξ A H Q U X Y d E
  let f (u : ℂ) := ginibreRingSpecialRadialFactor ξ (A + u • H) Q U X Y
  let P₀ := crossoverSchurPinSpecialPolynomial ξ (A - d • H) H Q U X Y
  have hv (v : ℂ) : f (v-d) = crossoverSchurPinPolynomialValue P₀ v := by
    rw [crossoverSchurPinSpecialPolynomial_eval]
    change ginibreRingSpecialRadialFactor ξ _ Q U X Y = _
    rw [sub_smul]
    congr 1
    abel
  calc
    _ = ((Real.pi/p)*Real.exp (-E (-d))) •
        ∫ v, f (v-d) ∂circularGaussian (Real.toNNReal ((2*p)⁻¹)) := (he z w).2 f
    _ = _ := by simp_rw [hv,integral_crossoverSchurPinPolynomialValue]; rfl

end NHBandPoisson
