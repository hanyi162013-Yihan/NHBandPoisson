module

public import NHBandPoisson.CrossoverPathFunctional
public import NHBandPoisson.CrossoverMixedSourceEnergy

/-! In the physical frame gauge the limiting upper causal block and
lower anti-causal block have the two coefficients of the path equation.
The scalar site and edge responses can be symmetrized exactly. -/

@[expose] public noncomputable section

open Matrix
open scoped Kronecker Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "P" => F×F
local notation "A" => Matrix P P ℂ
local notation "U" => ComplexUnitary F

def crossoverPhysicalCausalTopFrame (H : M) : A := Hᴴ ⊗ₖ (1:M)

def crossoverPhysicalCausalBottomFrame (H : M) (y : U) : A := H⁻¹ ⊗ₖ y.val

theorem crossoverPhysicalCausalGauge_top (H₀ H₁ : M) (y₁ : U) (Z : A)
    (hH₀ : IsUnit H₀.det) :
    let P₀ := crossoverPhysicalCausalTopFrame H₀
    let P₁ := crossoverPhysicalCausalTopFrame H₁
    let Q₁ := crossoverPhysicalCausalBottomFrame H₁ y₁
    P₀⁻¹*(P₀*Z*P₁⁻¹)*Q₁=Z*crossoverInverseTensor (H₁*H₁ᴴ) y₁ := by
  intro P₀ P₁ Q₁
  have hStar : IsUnit H₀ᴴ.det := by rw [Matrix.det_conjTranspose]; exact hH₀.star
  have hP₀ : IsUnit P₀.det := by
    rw [show P₀=H₀ᴴ ⊗ₖ (1:M) from rfl]
    exact (Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.IsUnit.kronecker ((Matrix.isUnit_iff_isUnit_det _).mpr hStar) isUnit_one)
  have hQ : P₁⁻¹*Q₁=crossoverInverseTensor (H₁*H₁ᴴ) y₁ := by
    unfold P₁ Q₁ crossoverPhysicalCausalTopFrame crossoverPhysicalCausalBottomFrame crossoverInverseTensor
    rw [Matrix.inv_kronecker,inv_one,← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_inv_rev]
  rw [← Matrix.mul_assoc P₀⁻¹,← Matrix.mul_assoc P₀⁻¹,Matrix.nonsing_inv_mul P₀ hP₀,
    Matrix.one_mul,Matrix.mul_assoc Z,hQ]

theorem crossoverPhysicalCausalGauge_bottom (H₀ H₁ : M) (y₀ y₁ : U) (Z : A)
    (hH₀ : IsUnit H₀.det) :
    let P₀ := crossoverPhysicalCausalTopFrame H₀
    let P₁ := crossoverPhysicalCausalTopFrame H₁
    let Q₀ := crossoverPhysicalCausalBottomFrame H₀ y₀
    Q₀⁻¹*((1:M) ⊗ₖ y₀.val*(-(P₁*Z*P₀⁻¹)ᴴ)*((1:M) ⊗ₖ y₁.valᴴ))*P₁=
      -(Zᴴ*crossoverPositiveTensor (H₁*H₁ᴴ) y₁) := by
  intro P₀ P₁ Q₀
  have hY₀ : IsUnit y₀.val := (Matrix.isUnit_iff_isUnit_det _).mpr
    (Matrix.isUnit_det_of_right_inverse (complexUnitary_mul_conjTranspose y₀))
  have hQ₀ : IsUnit Q₀.det := by
    rw [show Q₀=H₀⁻¹ ⊗ₖ y₀.val from rfl]
    exact (Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.IsUnit.kronecker ((Matrix.isUnit_iff_isUnit_det _).mpr
        (Matrix.isUnit_nonsing_inv_det_iff.mpr hH₀)) hY₀)
  have hQ : ((1:M) ⊗ₖ y₀.val)*(P₀⁻¹)ᴴ=Q₀ := by
    unfold Q₀ P₀ crossoverPhysicalCausalTopFrame crossoverPhysicalCausalBottomFrame
    rw [Matrix.inv_kronecker,inv_one,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
      Matrix.conjTranspose_nonsing_inv,Matrix.conjTranspose_conjTranspose,← Matrix.mul_kronecker_mul,
      Matrix.one_mul,Matrix.mul_one]
  have hP : P₁ᴴ*((1:M) ⊗ₖ y₁.valᴴ)*P₁=crossoverPositiveTensor (H₁*H₁ᴴ) y₁ := by
    unfold P₁ crossoverPhysicalCausalTopFrame crossoverPositiveTensor
    rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul,Matrix.mul_one]
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_neg,Matrix.neg_mul]
  rw [show Q₀⁻¹*(((1:M) ⊗ₖ y₀.val)*((P₀⁻¹)ᴴ*(Zᴴ*P₁ᴴ))*((1:M) ⊗ₖ y₁.valᴴ))*P₁=
      (Q₀⁻¹*(((1:M) ⊗ₖ y₀.val)*(P₀⁻¹)ᴴ))*Zᴴ*(P₁ᴴ*((1:M) ⊗ₖ y₁.valᴴ)*P₁) by
    simp only [Matrix.mul_assoc]]
  rw [hQ,hP,Matrix.nonsing_inv_mul Q₀ hQ₀,Matrix.one_mul]

theorem crossoverPhysicalCausal_scalar_balance {L W r : ℝ} (hL : 0<L) (hW : 0<W) (hr : 0<r) :
    let σ := (Real.sqrt (L*W))⁻¹
    let s := Real.sqrt ((3/2)*r)
    let c := Real.sqrt (crossoverBrownianTime ((L/W)/r))
    L*σ*(r⁻¹*s)=c ∧ L*σ*((3/2)/s)=c := by
  intro σ s c
  have hs₀ : 0<(3/2:ℝ)*r := mul_pos (by norm_num) hr
  have hs : 0<s := Real.sqrt_pos.mpr hs₀
  have hC : 0≤c := Real.sqrt_nonneg _
  have h : L*σ=Real.sqrt (L/W) := crossover_microscopic_scale hL hW
  have h1 : r⁻¹*s=(3/2)/s := by
    apply (eq_div_iff hs.ne').mpr
    rw [mul_assoc,show s*s=(3/2)*r from Real.mul_self_sqrt hs₀.le]
    field_simp
  have h2 : L*σ*(r⁻¹*s)=c := by
    rw [h]
    apply (sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (inv_nonneg.mpr hr.le) hs.le)) hC).mp
    rw [mul_pow,mul_pow,Real.sq_sqrt (div_nonneg hL.le hW.le),
      show s^2=(3/2)*r from Real.sq_sqrt hs₀.le]
    unfold c
    rw [Real.sq_sqrt (by unfold crossoverBrownianTime; positivity)]
    unfold crossoverBrownianTime
    field_simp
  exact ⟨h2,h1 ▸ h2⟩

end NHBandPoisson
