module

public import NHBandPoisson.CrossoverConeActualMarkovKernel
public import NHBandPoisson.CrossoverConeWeylChamberKernel
public import NHBandPoisson.CrossoverConeWeylVolume

/-! Strict spectra have full measure for every positive-time
transition of the actual free cone law. -/

@[expose] public noncomputable section

open Function Matrix MeasureTheory ProbabilityTheory Unitary
open scoped ENNReal ComplexOrder Matrix.Norms.Elementwise ProbabilityTheory

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "X[" k "]" => Fin k → ℝ
local notation "U[" k "]" => ComplexUnitary (Fin k)

theorem crossoverConeSortedLogSpectrum_orbital {k : ℕ} (x : X[k]) (u : U[k]) :
    crossoverConeSortedLogSpectrum (ginibreHermitianOrbitalMatrix (fun i ↦ Real.exp (x i)) u) =
      crossoverWeylChamberSpectrum k x := by
  let D := Matrix.diagonal (fun i ↦ (Real.exp (x i) : ℂ))
  let A := u.val
  have hA : Aᴴ * A = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.coe_star_mul_self u
  have hC : (ginibreHermitianOrbitalMatrix (fun i ↦ Real.exp (x i)) u).charpoly = D.charpoly := by
    unfold ginibreHermitianOrbitalMatrix
    rw [Unitary.conjStarAlgAut_apply]
    change ((A*D)*Aᴴ).charpoly = D.charpoly
    rw [Matrix.charpoly_mul_comm,← Matrix.mul_assoc,hA,Matrix.one_mul]
  unfold crossoverWeylChamberSpectrum crossoverConeSortedLogSpectrum
  rw [hC]

theorem ae_crossoverConeInvariantVolume_strictLogSpectrum (k : ℕ) :
    ∀ᵐ q ∂crossoverConeInvariantVolume k, StrictMono (crossoverConeSortedLogSpectrum q) := by
  let A := {q : M[k+1] | ¬StrictMono (crossoverConeSortedLogSpectrum q)}
  have hA : MeasurableSet A := (measurable_crossoverConeSortedLogSpectrum (k+1))
    (measurableSet_crossoverWeylChamber (k+1)).compl
  rw [ae_iff]
  change crossoverConeInvariantVolume k A = 0
  rw [← lintegral_indicator_one hA,lintegral_crossoverConeInvariantVolume_weyl k
    (A.indicator 1) (measurable_const.indicator hA)]
  have hZero (x : X[k+1]) : ENNReal.ofReal (crossoverConeWeylDenominator x ^ 2) *
      (∫⁻ u : U[k+1], A.indicator 1
        (ginibreHermitianOrbitalMatrix (fun i ↦ Real.exp (x i)) u) ∂complexUnitaryHaar (Fin (k+1))) = 0 := by
    by_cases hx : Injective x
    · have hStrict (u : U[k+1]) : StrictMono
          (crossoverConeSortedLogSpectrum (ginibreHermitianOrbitalMatrix (fun i ↦ Real.exp (x i)) u)) := by
        rw [crossoverConeSortedLogSpectrum_orbital,crossoverWeylChamberSpectrum_eq_tupleSort hx]
        exact (Tuple.monotone_sort x).strictMono_of_injective (hx.comp (Tuple.sort x).injective)
      have hPoint (u : U[k+1]) : A.indicator (1 : M[k+1] → ℝ≥0∞)
          (ginibreHermitianOrbitalMatrix (fun i ↦ Real.exp (x i)) u) = 0 :=
        Set.indicator_of_notMem (not_not_intro (hStrict u)) _
      have hInt : (∫⁻ u : U[k+1], A.indicator 1
          (ginibreHermitianOrbitalMatrix (fun i ↦ Real.exp (x i)) u) ∂complexUnitaryHaar (Fin (k+1))) = 0 :=
        lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ hPoint)
      rw [hInt,mul_zero]
    · rw [crossoverConeWeylDenominator_eq_zero_of_not_injective hx,
        zero_pow (by decide : 2 ≠ 0),ENNReal.ofReal_zero,zero_mul]
  simp only [hZero,lintegral_zero,mul_zero]

theorem exists_crossoverFreeWeylConeKernel_volumeDensity {T : ℝ} (hT : 0 < T)
    (k : ℕ) (P : CrossoverPositiveCone (k+1)) :
    ∃ g : M[k+1] → ℝ≥0∞, Measurable g ∧
      (crossoverFreeWeylConeKernel T k P).map Subtype.val =
        (crossoverConeInvariantVolume k).withDensity g := by
  obtain ⟨g,hg,_,hLaw⟩ := exists_crossoverFreeConeCongruenceTransitionDensity hT k
  let p := (crossoverPositiveConeCholeskyChart k).symm P
  let A := crossoverPositiveConeCholeskyFactor k P
  let B (q : M[k+1]) := A⁻¹*q*(A⁻¹)ᴴ
  have hB : Measurable B := ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).measurable
  refine ⟨g ∘ B,hg.comp hB,?_⟩
  rw [map_val_crossoverFreeWeylConeKernel hT k P,crossoverFreeWeylConeTerminalLaw,ProbabilityMeasure.toMeasure_map]
  exact hLaw p

theorem ae_crossoverFreeWeylConeKernel_strictLogSpectrum {T : ℝ} (hT : 0 < T)
    (k : ℕ) (P : CrossoverPositiveCone (k+1)) :
    ∀ᵐ Q ∂crossoverFreeWeylConeKernel T k P, StrictMono (crossoverConeSortedLogSpectrum Q.val) := by
  let A := {q : M[k+1] | ¬StrictMono (crossoverConeSortedLogSpectrum q)}
  have hA : MeasurableSet A := (measurable_crossoverConeSortedLogSpectrum (k+1))
    (measurableSet_crossoverWeylChamber (k+1)).compl
  obtain ⟨g,_,h⟩ := exists_crossoverFreeWeylConeKernel_volumeDensity hT k P
  have hNull : ((crossoverConeInvariantVolume k).withDensity g) A = 0 :=
    withDensity_absolutelyContinuous _ _ (ae_iff.mp (ae_crossoverConeInvariantVolume_strictLogSpectrum k))
  rw [ae_iff]
  change crossoverFreeWeylConeKernel T k P (Subtype.val ⁻¹' A) = 0
  rw [← Measure.map_apply measurable_subtype_coe hA,h,hNull]

end NHBandPoisson
