module

public import NHBandPoisson.CrossoverConeHeatInverseAlgebra
public import NHBandPoisson.CrossoverConeHeatDensityContinuity

/-! The heat kernel relative to invariant cone volume is symmetric in
its two positive-definite matrix arguments. -/

public noncomputable section

open Function Matrix MeasureTheory Set Unitary
open scoped ENNReal ComplexOrder Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "P[" k "]" => CrossoverPositiveCone k
local notation "V[" k "]" => Fin k → ℝ
local notation "U[" k "]" => ComplexUnitary (Fin k)

set_option maxHeartbeats 1400000 in
theorem crossoverConeIdentityHeatDensity_orbital {T : ℝ} (hT : 0<T) (k : ℕ)
    (x : V[k+1]) (u : U[k+1]) :
    crossoverConeIdentityHeatDensity k T (crossoverConeOrbitalReadout (k+1) (x,u)) =
      (ENNReal.ofReal (crossoverConeRadialVolumeScale (k+1)))⁻¹ *
        ENNReal.ofReal (crossoverConeContinuousRadialHeatKernel T 0 x) := by
  let c := ENNReal.ofReal (crossoverConeRadialVolumeScale (k+1))
  let O (x : V[k+1]) := crossoverConeOrbitalReadout (k+1) (x,u)
  let P (x : V[k+1]) : P[k+1] := ⟨O x,posDef_crossoverConeOrbitalReadout (k+1) (x,u)⟩
  let f (x : V[k+1]) := crossoverConeIdentityHeatDensity k T (O x)
  let K (p : V[k+1] × V[k+1]) := crossoverConeContinuousRadialHeatKernel T p.1 p.2
  let g (x : V[k+1]) := c⁻¹ * ENNReal.ofReal (K (0,x))
  have hO : Continuous O :=
    (continuous_crossoverConeOrbitalReadout (k+1)).comp (continuous_id.prodMk continuous_const)
  have hInd : Topology.IsInducing (Subtype.val : P[k+1] → M[k+1]) := .subtypeVal
  have hP : Continuous P := hInd.continuous_iff.mpr hO
  have hf : Continuous f := by
    change Continuous ((fun P : P[k+1] ↦ crossoverConeIdentityHeatDensity k T P.val) ∘ P)
    exact (continuous_crossoverConeIdentityHeatDensity k T).comp hP
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr (by
    unfold crossoverConeRadialVolumeScale
    exact div_pos (by positivity) (ginibreWeylGaussianMass_pos _))).ne'
  have hK : Continuous K := continuous_crossoverConeContinuousRadialHeatKernel (k:=k+1) T
  have hZ : Continuous (fun x : V[k+1] ↦ ((0:V[k+1]),x)) := continuous_const.prodMk continuous_id
  have hg : Continuous g := by
    change Continuous ((fun a : ℝ≥0∞ ↦ c⁻¹*a) ∘
      ((ENNReal.ofReal ∘ K) ∘ fun x : V[k+1] ↦ ((0:V[k+1]),x)))
    exact (ENNReal.continuous_const_mul (ENNReal.inv_ne_top.mpr hc)).comp
      ((ENNReal.continuous_ofReal.comp hK).comp hZ)
  have hD : {x : V[k+1] | Injective x} ⊆ {x | f x = g x} := by
    intro z hz
    change f z = g z
    unfold f O g K crossoverConeIdentityHeatDensity crossoverConeOrbitalReadout
    rw [crossoverConeSortedLogSpectrum_orbital,crossoverWeylChamberSpectrum_eq_tupleSort hz,
      crossoverConeContinuousRadialHeatKernel_zero_perm hT z hz (Tuple.sort z)]
  exact closure_minimal hD (isClosed_eq hf hg) (dense_ginibreRealInjectiveSpectra (k+1) x)

theorem crossoverConeIdentityHeatDensity_inv {T : ℝ} (hT : 0<T) (k : ℕ) (P : P[k+1]) :
    crossoverConeIdentityHeatDensity k T P.val⁻¹ = crossoverConeIdentityHeatDensity k T P.val := by
  obtain ⟨x,u,hu⟩ := exists_crossoverConeOrbitalReadout_posDef P
  rw [← hu,inv_crossoverConeOrbitalReadout,crossoverConeIdentityHeatDensity_orbital hT k (-x) u,
    crossoverConeIdentityHeatDensity_orbital hT k x u,crossoverConeContinuousRadialHeatKernel_identity_neg]

theorem crossoverConeHeatTransitionDensity_to_identity {T : ℝ} (hT : 0<T) (k : ℕ) (P : P[k+1]) :
    crossoverConeHeatTransitionDensity k T P 1 = crossoverConeIdentityHeatDensity k T P.val := by
  unfold crossoverConeHeatTransitionDensity
  have hS : crossoverConeSortedLogSpectrum
      (crossoverConeFactorCongruence (crossoverPositiveConeCholeskyFactor k P)⁻¹ 1) =
      crossoverConeSortedLogSpectrum P.val⁻¹ := by
    unfold crossoverConeSortedLogSpectrum
    rw [charpoly_crossoverConeInverseFactorCongruence_one k P]
  calc
    _ = crossoverConeIdentityHeatDensity k T P.val⁻¹ := by
      unfold crossoverConeIdentityHeatDensity
      rw [hS]
    _ = _ := crossoverConeIdentityHeatDensity_inv hT k P

set_option maxHeartbeats 1400000 in
theorem crossoverConeHeatTransitionDensity_symm {T : ℝ} (hT : 0<T) (k : ℕ) (P Q : P[k+1]) :
    crossoverConeHeatTransitionDensity k T P Q.val = crossoverConeHeatTransitionDensity k T Q P.val := by
  let A := crossoverPositiveConeCholeskyFactor k P
  let B := crossoverPositiveConeCholeskyFactor k Q
  let C := A⁻¹*B
  let E := B⁻¹*A
  have hA : A*Aᴴ = P.val := crossoverPositiveConeCholeskyFactor_gram k P
  have hB : B*Bᴴ = Q.val := crossoverPositiveConeCholeskyFactor_gram k Q
  have hAu : IsUnit A := isUnit_of_mul_isUnit_left (hA.symm ▸ P.property.isUnit)
  have hBu : IsUnit B := isUnit_of_mul_isUnit_left (hB.symm ▸ Q.property.isUnit)
  have hCd : IsUnit C := (Matrix.isUnit_nonsing_inv_iff.mpr hAu).mul hBu
  have hC : (C*Cᴴ).PosDef := Matrix.PosDef.mul_conjTranspose_self C (Matrix.vecMul_injective_of_isUnit hCd)
  have h₁ : crossoverConeFactorCongruence A⁻¹ Q.val = C*Cᴴ := by
    change (A⁻¹*Q.val)*(A⁻¹)ᴴ=C*Cᴴ
    rw [← hB]
    simp only [C,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  have h₂ : crossoverConeFactorCongruence B⁻¹ P.val = E*Eᴴ := by
    change (B⁻¹*P.val)*(B⁻¹)ᴴ=E*Eᴴ
    rw [← hA]
    simp only [E,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  have hE : E = C⁻¹ := by
    unfold E C
    rw [Matrix.mul_inv_rev,Matrix.nonsing_inv_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det _).mp hAu)]
  have hChar : (C⁻¹*(C⁻¹)ᴴ).charpoly = ((C*Cᴴ)⁻¹).charpoly := by
    rw [Matrix.charpoly_mul_comm,Matrix.conjTranspose_nonsing_inv,Matrix.mul_inv_rev C Cᴴ]
  unfold crossoverConeHeatTransitionDensity
  rw [h₁,h₂,hE]
  calc
    _ = crossoverConeIdentityHeatDensity k T (C*Cᴴ)⁻¹ :=
      (crossoverConeIdentityHeatDensity_inv hT k ⟨_,hC⟩).symm
    _ = _ := by
      unfold crossoverConeIdentityHeatDensity crossoverConeSortedLogSpectrum
      rw [hChar]

end NHBandPoisson
