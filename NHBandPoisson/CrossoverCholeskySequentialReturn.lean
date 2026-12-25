module

public import NHBandPoisson.CrossoverConeReturnComparison
public import NHBandPoisson.CrossoverWeightedCholeskyLimit

/-! The Gaussian factors in the sequential zero-endpoint integral
match the Frobenius normalization of the candidate cone heat return.
The remaining factor is the mass of the cyclic Cholesky measure. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators NNReal ENNReal

namespace NHBandPoisson

local notation "R[" k "]" => Matrix (Fin k×Fin 2) (Fin k×Fin 2) ℝ

private theorem gaussianPDFReal_flatCholeskyDiagonal_zero {T : ℝ} (hT : 0<T) :
    gaussianPDFReal 0 (T/4).toNNReal 0=2*(Real.sqrt (2*Real.pi*T))⁻¹ := by
  unfold gaussianPDFReal
  simp only [sub_zero,zero_pow (by decide : (2:ℕ)≠0),neg_zero,zero_div,Real.exp_zero,mul_one,
    Real.coe_toNNReal _ (by positivity : 0≤T/4)]
  rw [show 2*Real.pi*(T/4)=(2*Real.pi*T)*(1/2:ℝ)^2 by ring,
    Real.sqrt_mul (by positivity : 0≤2*Real.pi*T),Real.sqrt_sq (by norm_num : (0:ℝ)≤1/2)]
  field_simp

private theorem crossoverFlatCholeskyShearEndpointDensity_zero {T : ℝ} (hT : 0<T) (k : ℕ) :
    crossoverShearEndpointDensity ((T/2) • (1:R[k])) 0=
      (2*((Real.sqrt (2*Real.pi*T))⁻¹)^2)^k := by
  unfold crossoverShearEndpointDensity
  simp only [WithLp.ofLp_zero,zero_dotProduct,neg_zero,zero_div,Real.exp_zero,mul_one,
    Matrix.det_smul,Matrix.det_one,Fintype.card_prod,Fintype.card_fin]
  rw [pow_mul,Real.sqrt_sq (by positivity : 0≤(T/2)^k),← inv_pow,pow_mul]
  have hpow : (((Real.sqrt (2*Real.pi))⁻¹)^k)^2=(((Real.sqrt (2*Real.pi))⁻¹)^2)^k := by
    rw [← pow_mul,Nat.mul_comm k 2,pow_mul]
  rw [hpow,← mul_pow]
  congr 1
  rw [inv_pow,Real.sq_sqrt (by positivity : 0≤2*Real.pi),
    inv_pow,Real.sq_sqrt (by positivity : 0≤2*Real.pi*T)]
  field_simp

theorem crossoverFlatCholeskyEndpointDensity_zero {T : ℝ} (hT : 0<T) (k : ℕ) :
    ((∏ _ : Fin k,gaussianPDFReal 0 (T/4).toNNReal 0)*
      ∏ i : Fin k,crossoverShearEndpointDensity ((T/2) • (1:R[i.val])) 0) /
        (2:ℝ)^(k+ginibreTriangularDimension k)=
      (Real.sqrt (2*Real.pi*T))⁻¹^(k*k) := by
  let b := ginibreTriangularDimension k
  let a := (Real.sqrt (2*Real.pi*T))⁻¹
  simp only [gaussianPDFReal_flatCholeskyDiagonal_zero hT,
    crossoverFlatCholeskyShearEndpointDensity_zero hT,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  change ((2*a)^k*(∏ i : Fin k,(2*a^2)^i.val))/(2:ℝ)^(k+b)=a^(k*k)
  rw [Finset.prod_pow_eq_pow_sum,show (∑ i : Fin k,i.val)=b from rfl,mul_pow,mul_pow,
    ← pow_mul]
  calc
    (2^k*a^k*(2^b*a^(2*b)))/(2:ℝ)^(k+b)=
        (2^(k+b)*a^(2*b+k))/(2:ℝ)^(k+b) := by rw [pow_add (2:ℝ) k b,pow_add a (2*b) k]; ring
    _=a^(k*k) := by
      rw [mul_div_cancel_left₀ _ (by positivity),show 2*b+k=k*k from two_mul_ginibreTriangularDimension_add k]

def crossoverCholeskySequentialReturn {T : ℝ} (hT : 0<T) (k : ℕ) : ℝ :=
  let r := k+1
  ((∏ i : Fin r,gaussianPDFReal (T*crossoverCholeskyDiagonalWeylDrift r i) (T/4).toNNReal 0)*
    ∏ i : Fin r,crossoverShearEndpointDensity ((T/2) • (1:R[i.val])) 0) /
    (2:ℝ)^(r+ginibreTriangularDimension r) *
      ((crossoverWeightedCholeskyState hT k) Set.univ).toReal

theorem crossoverCholeskySequentialReturn_eq_heatReturn_mul_mass {T : ℝ} (hT : 0<T) (k : ℕ) :
    let r := k+1
    crossoverCholeskySequentialReturn hT k=
      (crossoverConeContinuousRadialHeatKernel T (0 : Fin r → ℝ) 0 / crossoverConeRadialVolumeScale r)*
        ((crossoverWeightedCholeskyState hT k) Set.univ).toReal := by
  intro r
  let A := ∏ i : Fin r,gaussianPDFReal (T*crossoverCholeskyDiagonalWeylDrift r i) (T/4).toNNReal 0
  let B := ∏ _ : Fin r,gaussianPDFReal 0 (T/4).toNNReal 0
  let C := ∏ i : Fin r,crossoverShearEndpointDensity ((T/2) • (1:R[i.val])) 0
  let V := (2:ℝ)^(r+ginibreTriangularDimension r)
  let H := (Real.sqrt (2*Real.pi*T))⁻¹^(r*r)
  let D := Real.exp (-T*ginibreWeylZeroEnergy r/2)
  have hB : B≠0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    rw [gaussianPDFReal_flatCholeskyDiagonal_zero hT]
    positivity
  have hDiag : A=D*B :=
    (div_eq_iff hB).mp (crossoverCholeskyDiagonalWeylDriver_returnDensity_ratio hT r)
  have hFlat : B*C/V=H := crossoverFlatCholeskyEndpointDensity_zero hT r
  have hReturn : crossoverConeContinuousRadialHeatKernel T (0 : Fin r → ℝ) 0 /
      crossoverConeRadialVolumeScale r=H*D :=
    crossoverConeContinuousRadialHeatKernel_zero_frobenius hT
  rw [hReturn]
  unfold crossoverCholeskySequentialReturn
  change A*C/V*((crossoverWeightedCholeskyState hT k) Set.univ).toReal=
    H*D*((crossoverWeightedCholeskyState hT k) Set.univ).toReal
  rw [hDiag, mul_assoc, mul_div_assoc, hFlat, mul_comm D H]

theorem crossoverCholeskySequentialReturn_eq_heatReturn_iff_mass_one {T : ℝ} (hT : 0<T) (k : ℕ) :
    let r := k+1
    crossoverCholeskySequentialReturn hT k=
      crossoverConeContinuousRadialHeatKernel T (0 : Fin r → ℝ) 0 / crossoverConeRadialVolumeScale r ↔
        (crossoverWeightedCholeskyState hT k) Set.univ=1 := by
  intro r
  rw [crossoverCholeskySequentialReturn_eq_heatReturn_mul_mass]
  let H := crossoverConeContinuousRadialHeatKernel T (0 : Fin r → ℝ) 0 / crossoverConeRadialVolumeScale r
  have hH : H≠0 := by
    unfold H
    rw [crossoverConeContinuousRadialHeatKernel_zero_frobenius hT]
    positivity
  let a := (crossoverWeightedCholeskyState hT k) Set.univ
  change H*a.toReal=H ↔ a=1
  constructor
  · intro h
    have hReal : a.toReal=1 := mul_left_cancel₀ hH (h.trans (mul_one H).symm)
    have hFinite : a≠⊤ := by intro ht; simp [ht] at hReal
    rw [← ENNReal.ofReal_toReal hFinite,hReal,ENNReal.ofReal_one]
  · intro ha
    rw [ha,ENNReal.toReal_one,mul_one]

end NHBandPoisson
