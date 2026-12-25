module

public import NHBandPoisson.CrossoverCenterFrameCovarianceJet

/-! The quadratic positive covariance transforms under the second
jet of a right-unitary gauge at the three adjacent frames. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

variable {F : Type*} [Fintype F] [DecidableEq F]
local notation "M" => Matrix F F ℂ
local notation "B" => Matrix (F⊕F) (F⊕F) ℂ

def crossoverCenterRelativeGaugeLinear (u p q : M) : M := u+q-p

def crossoverCenterRelativeGaugeQuadratic (u U p q : M) : M :=
  U+u*q-p*u+(1/2:ℂ) • q^2-p*q+(1/2:ℂ) • p^2

def crossoverCenterBlockGaugeQuadratic (c : ℂ) (L p q : M) : M :=
  L*q-p*L+c • ((1/2:ℂ) • q^2-p*q+(1/2:ℂ) • p^2)

omit [Fintype F] [DecidableEq F] in
set_option maxHeartbeats 16000000 in
theorem crossoverCenterPositiveCovarianceLinear_gauge (u v p q r : M)
    (hp : pᴴ= -p) (hq : qᴴ= -q) (hr : rᴴ= -r) :
    crossoverCenterPositiveCovarianceLinear (crossoverCenterRelativeGaugeLinear u p q)
      (crossoverCenterRelativeGaugeLinear v p r) =
      crossoverCenterPositiveCovarianceLinear u v+
      Matrix.fromBlocks (0:M) ((1/9:ℂ) • (p-q)) ((1/9:ℂ) • (q-p)) 0 := by
  unfold crossoverCenterPositiveCovarianceLinear crossoverCenterRelativeGaugeLinear
  dsimp only
  rw [Matrix.fromBlocks_add]
  congr 1 <;> simp only [Matrix.conjTranspose_add,Matrix.conjTranspose_neg,hp,hq,hr,
    smul_add,sub_eq_add_neg,neg_neg]
  all_goals module

set_option maxHeartbeats 25000000 in
theorem crossoverCenterPositiveCovarianceQuadratic_gauge (u U v V p q r : M)
    (hp : pᴴ= -p) (hq : qᴴ= -q) (hr : rᴴ= -r) :
    let L := crossoverCenterPositiveCovarianceLinear u v
    let Q := crossoverCenterPositiveCovarianceQuadratic u U v V
    crossoverCenterPositiveCovarianceQuadratic
      (crossoverCenterRelativeGaugeLinear u p q) (crossoverCenterRelativeGaugeQuadratic u U p q)
      (crossoverCenterRelativeGaugeLinear v p r) (crossoverCenterRelativeGaugeQuadratic v V p r) =
      Q+Matrix.fromBlocks
        (crossoverCenterBlockGaugeQuadratic (2/9) L.toBlocks₁₁ q q)
        (crossoverCenterBlockGaugeQuadratic (1/9) L.toBlocks₁₂ q p)
        (crossoverCenterBlockGaugeQuadratic (1/9) L.toBlocks₂₁ p q)
        (crossoverCenterBlockGaugeQuadratic (2/9) L.toBlocks₂₂ p p) := by
  intro L Q
  have h : star (1/2:ℂ)=1/2 := by
    rw [show (1/2:ℂ)=((1/2:ℝ):ℂ) by norm_num,Complex.star_def,Complex.conj_ofReal]
  simp only [Q,L,crossoverCenterPositiveCovarianceLinear,crossoverCenterPositiveCovarianceQuadratic,
    crossoverCenterRelativeGaugeLinear,crossoverCenterRelativeGaugeQuadratic,crossoverCenterBlockGaugeQuadratic,
    Matrix.toBlocks_fromBlocks₁₁,Matrix.toBlocks_fromBlocks₁₂,Matrix.toBlocks_fromBlocks₂₁,
    Matrix.toBlocks_fromBlocks₂₂,Matrix.fromBlocks_add]
  congr 1
  all_goals
    simp only [pow_two,Matrix.conjTranspose_add,Matrix.conjTranspose_neg,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_smul,h,hp,hq,hr,
      Matrix.add_mul,Matrix.mul_add,Matrix.neg_mul,Matrix.mul_neg,
      Matrix.mul_smul,Matrix.smul_mul,smul_add,smul_smul,
      sub_eq_add_neg,neg_neg]
    module

end NHBandPoisson
