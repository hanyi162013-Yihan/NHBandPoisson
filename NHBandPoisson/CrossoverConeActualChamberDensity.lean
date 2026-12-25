module

public import NHBandPoisson.CrossoverConeActualChamberSupport

/-! The projection of the actual cone transition to the strict Weyl
chamber has the Weyl volume factor times its Haar-averaged cone density. -/

@[expose] public noncomputable section

open Function Filter Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix.Norms.Elementwise ProbabilityTheory

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "X[" k "]" => Fin k → ℝ
local notation "U[" k "]" => ComplexUnitary (Fin k)
local notation "P[" k "]" => CrossoverPositiveCone k
local notation "Y[" k "]" => CrossoverWeylChamber k

def crossoverConeChamberReadout (k : ℕ) (Q : M[k]) : Y[k] :=
  crossoverWeylChamberSort k (crossoverConeSortedLogSpectrum Q)

theorem measurable_crossoverConeChamberReadout (k : ℕ) :
    Measurable (crossoverConeChamberReadout k) :=
  (measurable_crossoverWeylChamberSort k).comp (measurable_crossoverConeSortedLogSpectrum k)

theorem crossoverConeChamberReadout_val {k : ℕ} {Q : M[k]}
    (hQ : StrictMono (crossoverConeSortedLogSpectrum Q)) :
    (crossoverConeChamberReadout k Q).val = crossoverConeSortedLogSpectrum Q := by
  unfold crossoverConeChamberReadout
  rw [crossoverWeylChamberSort_val hQ.injective]
  symm
  change crossoverConeSortedLogSpectrum Q ∘ Equiv.refl (Fin k) = _
  exact Tuple.comp_sort_eq_comp_iff_monotone.mpr hQ.monotone

theorem crossoverConeChamberReadout_orbital {k : ℕ} {x : X[k]} (hx : Injective x) (u : U[k]) :
    crossoverConeChamberReadout k (ginibreHermitianOrbitalMatrix (fun i ↦ Real.exp (x i)) u) =
      crossoverWeylChamberSort k x := by
  have h := crossoverConeSortedLogSpectrum_orbital x u
  rw [crossoverWeylChamberSpectrum_eq_tupleSort hx] at h
  have hS : StrictMono (crossoverConeSortedLogSpectrum
      (ginibreHermitianOrbitalMatrix (fun i ↦ Real.exp (x i)) u)) := by
    rw [h]
    exact (Tuple.monotone_sort x).strictMono_of_injective (hx.comp (Tuple.sort x).injective)
  apply Subtype.ext
  rw [crossoverConeChamberReadout_val hS,crossoverWeylChamberSort_val hx,h]

def crossoverFreeWeylConeChamberKernel (k : ℕ) (T : ℝ) : Kernel P[k+1] Y[k+1] :=
  (crossoverFreeWeylConeKernel T k).map (fun Q ↦ crossoverConeChamberReadout (k+1) Q.val)

theorem crossoverFreeWeylConeChamberKernel_apply (k : ℕ) (T : ℝ) (P : P[k+1]) :
    crossoverFreeWeylConeChamberKernel k T P =
      ((crossoverFreeWeylConeKernel T k P).map Subtype.val).map (crossoverConeChamberReadout (k+1)) := by
  have hR := measurable_crossoverConeChamberReadout (k+1)
  have hF : Measurable (fun Q : P[k+1] ↦ crossoverConeChamberReadout (k+1) Q.val) :=
    hR.comp measurable_subtype_coe
  rw [crossoverFreeWeylConeChamberKernel,Kernel.map_apply _ hF,
    Measure.map_map hR measurable_subtype_coe]
  rfl

set_option maxHeartbeats 1800000 in
theorem lintegral_crossoverConeInvariantVolume_weyl_chamber_density (k : ℕ)
    (g : M[k+1] → ℝ≥0∞) (hg : Measurable g) (f : Y[k+1] → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ Q, f (crossoverConeChamberReadout (k+1) Q) ∂(crossoverConeInvariantVolume k).withDensity g) =
      ENNReal.ofReal (crossoverConeRadialVolumeScale (k+1)) *
        (∫⁻ x : X[k+1], ENNReal.ofReal (crossoverConeWeylDenominator x ^ 2) *
          ((∫⁻ u : U[k+1], g (ginibreHermitianOrbitalMatrix (fun i ↦ Real.exp (x i)) u)
            ∂complexUnitaryHaar (Fin (k+1))) * f (crossoverWeylChamberSort (k+1) x))) := by
  let F (Q : M[k+1]) := f (crossoverConeChamberReadout (k+1) Q)
  have hF : Measurable F := hf.comp (measurable_crossoverConeChamberReadout (k+1))
  change (∫⁻ Q,F Q ∂(crossoverConeInvariantVolume k).withDensity g) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ hg hF,
    lintegral_crossoverConeInvariantVolume_weyl k (g*F) (hg.mul hF)]
  congr 1
  apply lintegral_congr
  intro x
  by_cases hx : Injective x
  · congr 1
    let C (u : U[k+1]) := ginibreHermitianOrbitalMatrix (fun i ↦ Real.exp (x i)) u
    have hC : Measurable C := by
      let D : M[k+1] := Matrix.diagonal (fun i ↦ (Real.exp (x i):ℂ))
      have hU : Continuous (fun u : U[k+1] ↦ (u.val : M[k+1])) := continuous_subtype_val
      have h : Continuous (fun u : U[k+1] ↦ (u.val * D) * u.valᴴ) :=
        (hU.matrix_mul continuous_const).matrix_mul hU.matrix_conjTranspose
      change Measurable (fun u : U[k+1] ↦ (u.val * D) * u.valᴴ)
      exact h.measurable
    change (∫⁻ u, g (C u) * f (crossoverConeChamberReadout (k+1) (C u))
        ∂complexUnitaryHaar (Fin (k+1))) =
      (∫⁻ u, g (C u) ∂complexUnitaryHaar (Fin (k+1))) * f (crossoverWeylChamberSort (k+1) x)
    have hRead (u : U[k+1]) : crossoverConeChamberReadout (k+1) (C u) = crossoverWeylChamberSort (k+1) x :=
      crossoverConeChamberReadout_orbital hx u
    simp_rw [hRead]
    exact lintegral_mul_const _ (hg.comp hC)
  · simp only [crossoverConeWeylDenominator_eq_zero_of_not_injective hx,
      zero_pow (by decide : 2 ≠ 0),ENNReal.ofReal_zero,zero_mul]

theorem exists_crossoverFreeWeylConeChamberKernel_radial_density {T : ℝ} (hT : 0 < T)
    (k : ℕ) (P : P[k+1]) :
    ∃ g : M[k+1] → ℝ≥0∞, Measurable g ∧
      (crossoverFreeWeylConeKernel T k P).map Subtype.val =
        (crossoverConeInvariantVolume k).withDensity g ∧
      ∀ (f : Y[k+1] → ℝ≥0∞), Measurable f →
        (∫⁻ z, f z ∂crossoverFreeWeylConeChamberKernel k T P) =
          ENNReal.ofReal (crossoverConeRadialVolumeScale (k+1)) *
            (∫⁻ x : X[k+1], ENNReal.ofReal (crossoverConeWeylDenominator x ^ 2) *
              ((∫⁻ u : U[k+1], g (ginibreHermitianOrbitalMatrix (fun i ↦ Real.exp (x i)) u)
                ∂complexUnitaryHaar (Fin (k+1))) * f (crossoverWeylChamberSort (k+1) x))) := by
  obtain ⟨g,hg,h⟩ := exists_crossoverFreeWeylConeKernel_volumeDensity hT k P
  refine ⟨g,hg,h,fun f hf ↦ ?_⟩
  rw [crossoverFreeWeylConeChamberKernel_apply,h,
    lintegral_map hf (measurable_crossoverConeChamberReadout (k+1)),
    lintegral_crossoverConeInvariantVolume_weyl_chamber_density k g hg f hf]

end NHBandPoisson
