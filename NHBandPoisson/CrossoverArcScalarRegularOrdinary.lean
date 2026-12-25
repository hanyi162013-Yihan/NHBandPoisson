module

public import NHBandPoisson.CrossoverArcScalarGaugeMultiplier
public import NHBandPoisson.CrossoverRankOneSchurOrdinary
public import NHBandPoisson.CrossoverRankOneRegularRadials

/-! On a regular scalar chart the reciprocal ordinary factor is close
to one, and the determinant logarithm is the actual ordinary product ratio. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "K" => Matrix (Fin 1) (Fin 1) ℂ

def crossoverArcScalarRegularCoefficient (r y : J→ℝ) (i : J) : ℂ :=
  (crossoverRankOneAngularFactor (y ((finRotate (l+1)).symm i)) (y i)*(r i:ℂ))⁻¹

theorem crossoverArcScalarRegularCoefficient_bounds (r y : J→ℝ) {ρ θ : ℝ}
    (hr : ∀ i,|r i-1|≤ρ) (hy : ∀ i,|y i|≤θ)
    (hδ : ρ+(1+ρ)*(2*θ/3)≤1/2) (i : J) :
    let a := crossoverRankOneAngularFactor (y ((finRotate (l+1)).symm i)) (y i)*(r i:ℂ)
    a≠0 ∧ ‖crossoverArcScalarRegularCoefficient r y i-1‖≤2*(ρ+(1+ρ)*(2*θ/3)) := by
  intro a
  let T := crossoverRankOneAngularFactor (y ((finRotate (l+1)).symm i)) (y i)
  let D := ρ+(1+ρ)*(2*θ/3)
  have hρ : 0≤ρ := (abs_nonneg _).trans (hr i)
  have hθ : 0≤θ := (abs_nonneg _).trans (hy i)
  have hR : ‖(r i:ℂ)‖≤1+ρ := by
    rw [Complex.norm_real,Real.norm_eq_abs,show r i=(r i-1)+1 by ring]
    have h := (abs_add_le (r i-1) 1).trans (add_le_add_left (hr i) |(1:ℝ)|)
    simpa only [abs_one,add_comm ρ] using h
  have hT : ‖T-1‖≤2*θ/3 := by
    refine (norm_crossoverRankOneAngularFactor_sub_one_le _ _).trans ?_
    linarith [hy ((finRotate (l+1)).symm i),hy i]
  have hA : ‖a-1‖≤D := by
    have hEq : a-1=(T-1)*(r i:ℂ)+((r i:ℂ)-1) := by change T*(r i:ℂ)-1=_; ring
    rw [hEq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,show (r i:ℂ)-1=((r i-1:ℝ):ℂ) by simp]
    simp only [Complex.norm_real,Real.norm_eq_abs]
    have hR' : |r i|≤1+ρ := by simpa only [Complex.norm_real,Real.norm_eq_abs] using hR
    calc
      _ ≤ (2*θ/3)*(1+ρ)+ρ := add_le_add (mul_le_mul hT hR' (abs_nonneg _) (by positivity)) (hr i)
      _ = D := by unfold D; ring
  have hAn : 1/2≤‖a‖ := by
    have h := norm_add_le a (1-a)
    rw [add_sub_cancel, norm_one,norm_sub_rev] at h
    have hD : D≤1/2 := hδ
    linarith
  have ha : a≠0 := norm_ne_zero_iff.mp (by linarith)
  refine ⟨ha,?_⟩
  change ‖a⁻¹-1‖≤2*D
  have hInv : a⁻¹-1=(1-a)/a := by field_simp [ha]
  rw [hInv,norm_div,norm_sub_rev]
  apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num) hAn)).mpr
  have hD : 0≤D := (norm_nonneg _).trans hA
  nlinarith only [hA,mul_nonneg hD (sub_nonneg.mpr hAn)]

theorem norm_crossoverArcScalarOrdinarySource_smul_le
    (κ a : J→ℂ) {t χ B : ℝ} (ht : 0≤t) (hχ : ∀ i,‖κ i-1‖≤χ)
    (hB : ∀ i,‖a i‖≤B) (i : J) :
    ‖(t:ℂ) • crossoverArcScalarOrdinarySource κ a i‖≤t*((1+χ)*B^2) := by
  have hχ₀ : 0≤χ := (norm_nonneg _).trans (hχ i)
  have hκ : ‖κ i‖≤1+χ := by
    have h := (norm_add_le (κ i-1) 1).trans (add_le_add_left (hχ i) ‖(1:ℂ)‖)
    simpa only [sub_add_cancel,norm_one,add_comm χ] using h
  simp only [crossoverArcScalarOrdinarySource,crossoverRankOneScalarMatrix,norm_smul,norm_mul,
    norm_one,mul_one,Complex.norm_real,Real.norm_of_nonneg ht,Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hκ (pow_le_pow_left₀ (norm_nonneg _) (hB i) 2)
    (sq_nonneg _) (by positivity)) ht

theorem prod_crossoverArcScalarOrdinaryRatio_eq_exp (hL : 3≤l+1)
    (n : ℕ) (a : J→ℂ) (ε : ℂ) (r y : J→ℝ)
    (m : ℤ) (hy : (∑ i,y i)=2*Real.pi*(m:ℝ))
    (hr : ∀ i,crossoverRankOneAngularFactor (y ((finRotate (l+1)).symm i)) (y i)*(r i:ℂ)≠0)
    (hQ : ∀ i,‖((‖ε‖^2:ℝ):ℂ) • crossoverArcScalarOrdinarySource
      (crossoverArcScalarRegularCoefficient r y) a i‖≤1/2) :
    let F (u : ℂ) (i : J) := ginibreRingOrdinaryRedistributedFactor (fun _ : Fin 1 ↦ u)
      (fun j ↦ crossoverRankOneScalarMatrix (r j:ℂ)) (crossoverRankOneAngularFrame y) i
    (∏ i : J,(F (ε*a i) i/F 0 i)^n)=
      Complex.exp (crossoverArcScalarOrdinaryLog n (‖ε‖^2) (crossoverArcScalarRegularCoefficient r y) a) := by
  intro F
  rw [exp_crossoverArcScalarOrdinaryLog _ _ _ _ hQ]
  apply Finset.prod_congr rfl
  intro i _
  congr 1
  unfold F crossoverArcScalarRegularCoefficient
  rw [crossoverRankOneOrdinaryRedistributedFactor_eq hL _ r y m hy,
    crossoverRankOneOrdinaryRedistributedFactor_eq hL _ r y m hy]
  simp only [norm_mul,mul_pow,norm_zero,zero_pow (by decide : (2:ℕ)≠0),Complex.ofReal_zero,zero_add,
    Complex.ofReal_mul]
  rw [add_div,div_self (hr i),div_eq_mul_inv]
  ring

end NHBandPoisson
