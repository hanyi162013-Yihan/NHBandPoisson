module

public import NHBandPoisson.CrossoverConeWeylGeneratorComparison
public import NHBandPoisson.CrossoverConeWeylOrbitReconstruction

/-! A unitary-invariant increment measure has the same cone transition
from every factor of a given positive matrix. -/

@[expose] public noncomputable section

open Function Matrix MeasureTheory ProbabilityTheory Unitary
open scoped ComplexOrder Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "U[" k "]" => ComplexUnitary (Fin k)
local notation "P[" k "]" => CrossoverPositiveCone k
local notation "Y[" k "]" => CrossoverWeylChamber k

theorem exists_crossoverRightUnitary_of_gram_eq {k : ℕ} {A B : M[k]}
    (hA : IsUnit A) (h : A*Aᴴ = B*Bᴴ) : ∃ u : U[k], A*u.val = B := by
  obtain ⟨a,rfl⟩ := hA
  let R : M[k] := ((a⁻¹ : M[k]ˣ) : M[k])
  let Q := R * B
  have hQ : Q*Qᴴ = 1 := by
    unfold Q
    rw [Matrix.conjTranspose_mul]
    calc
      _ = (R*(B*Bᴴ))*Rᴴ := by simp only [Matrix.mul_assoc]
      _ = (R*a)*((a:M[k])ᴴ*Rᴴ) := by rw [← h]; simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [← Matrix.conjTranspose_mul]
        have hInv : R*(a:M[k])=1 := a.inv_mul
        rw [hInv,Matrix.conjTranspose_one,Matrix.one_mul]
  exact ⟨⟨Q,Matrix.mem_unitaryGroup_iff.mpr hQ⟩,a.mul_inv_cancel_left B⟩

theorem measurable_crossoverConeFactorCongruence {k : ℕ} (A : M[k]) :
    Measurable (crossoverConeFactorCongruence A) := by
  apply Measurable.of_eval_matrix
  intro i j
  exact ((crossoverConeFactorCongruence A).continuous.matrix_elem i j).measurable

theorem crossoverConeFactorCongruence_comp {k : ℕ} (A B : M[k]) :
    (crossoverConeFactorCongruence A : M[k] → M[k]) ∘ crossoverConeFactorCongruence B =
      crossoverConeFactorCongruence (A*B) := by
  funext Q
  change (A*((B*Q)*Bᴴ))*Aᴴ = (((A*B)*Q)*(A*B)ᴴ)
  simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]

theorem map_crossoverConeFactorCongruence_eq_of_gram_eq {k : ℕ} (μ : Measure M[k])
    (hInv : ∀ u : U[k], μ.map (crossoverConeFactorCongruence u.val) = μ)
    {A B : M[k]} (hA : IsUnit A) (h : A*Aᴴ = B*Bᴴ) :
    μ.map (crossoverConeFactorCongruence A) = μ.map (crossoverConeFactorCongruence B) := by
  obtain ⟨u,hu⟩ := exists_crossoverRightUnitary_of_gram_eq hA h
  rw [← hu,← crossoverConeFactorCongruence_comp,← Measure.map_map
    (measurable_crossoverConeFactorCongruence A) (measurable_crossoverConeFactorCongruence u.val),hInv]

theorem crossoverConeChamberReadout_unitary_congruence {k : ℕ} (Q : M[k]) (u : U[k]) :
    crossoverConeChamberReadout k ((u.val*Q)*u.valᴴ) = crossoverConeChamberReadout k Q := by
  have hC : ((u.val*Q)*u.valᴴ).charpoly = Q.charpoly := by
    rw [Matrix.charpoly_mul_comm,← Matrix.mul_assoc,← Matrix.star_eq_conjTranspose,
      Unitary.coe_star_mul_self,Matrix.one_mul]
  unfold crossoverConeChamberReadout crossoverConeSortedLogSpectrum
  rw [hC]

set_option maxHeartbeats 2200000 in
theorem crossoverFreeWeylConeChamberKernel_eq_diagonal_of_unitary_invariant {T : ℝ}
    (hT : 0 < T) (k : ℕ) (P : P[k+1]) (hSimple : StrictMono (crossoverConeSortedLogSpectrum P.val))
    (hInv : ∀ u : U[k+1], (crossoverFreeWeylConeTerminalLaw hT k : Measure M[k+1]).map
      (crossoverConeFactorCongruence u.val) = (crossoverFreeWeylConeTerminalLaw hT k : Measure M[k+1])) :
    crossoverFreeWeylConeChamberKernel k T P =
      crossoverFreeWeylConeChamberKernel k T
        (crossoverConeDiagonalState (crossoverConeChamberReadout (k+1) P.val).val) := by
  let x := (crossoverConeChamberReadout (k+1) P.val).val
  let P₀ := crossoverConeDiagonalState x
  obtain ⟨u,hu⟩ := exists_crossoverConeOrbitalReadout_chamber P.val P.property hSimple
  let D := crossoverPositiveConeCholeskyFactor k P₀
  let B := crossoverPositiveConeCholeskyFactor k P
  let A := u.val * D
  have hu' : (u.val*P₀.val)*u.valᴴ = P.val := hu
  have hD : D*Dᴴ=P₀.val := crossoverPositiveConeCholeskyFactor_gram k P₀
  have hB : B*Bᴴ=P.val := crossoverPositiveConeCholeskyFactor_gram k P
  have hA : A*Aᴴ=B*Bᴴ := by
    rw [hB,← hu',← hD]
    unfold A
    simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
  have hUnitD : IsUnit D := by
    unfold D
    rw [crossoverPositiveConeCholeskyFactor_diagonalState,Matrix.isUnit_iff_isUnit_det,Matrix.det_diagonal]
    apply isUnit_iff_ne_zero.mpr
    apply Finset.prod_ne_zero_iff.mpr
    exact fun i _ ↦ Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  have hUnitA : IsUnit A := Unitary.isUnit_coe.mul hUnitD
  let μ := (crossoverFreeWeylConeTerminalLaw hT k : Measure M[k+1])
  let R := crossoverConeChamberReadout (k+1)
  have hR : Measurable R := measurable_crossoverConeChamberReadout (k+1)
  change crossoverFreeWeylConeChamberKernel k T P = crossoverFreeWeylConeChamberKernel k T P₀
  rw [crossoverFreeWeylConeChamberKernel_apply,crossoverFreeWeylConeChamberKernel_apply,
    map_val_crossoverFreeWeylConeKernel hT k P,map_val_crossoverFreeWeylConeKernel hT k P₀]
  change (μ.map (crossoverConeFactorCongruence B)).map R = (μ.map (crossoverConeFactorCongruence D)).map R
  rw [← map_crossoverConeFactorCongruence_eq_of_gram_eq μ hInv hUnitA hA]
  unfold A
  rw [← crossoverConeFactorCongruence_comp,← Measure.map_map
    (measurable_crossoverConeFactorCongruence u.val) (measurable_crossoverConeFactorCongruence D),
    Measure.map_map hR (measurable_crossoverConeFactorCongruence u.val)]
  have hRead : R ∘ crossoverConeFactorCongruence u.val = R :=
    funext fun Q ↦ crossoverConeChamberReadout_unitary_congruence Q u
  rw [hRead]

end NHBandPoisson
