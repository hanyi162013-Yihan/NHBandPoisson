module

public import NHBandPoisson.CrossoverSourceCompactFreeMean

/-! A simultaneous unitary-equivariant matrix test of any finite
independent spectral heat window has an exactly scalar mean. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise ENNReal

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "V" => Fin k → Fin k → ℂ
local notation "U" => ComplexUnitary (Fin k)
local notation "H" => complexUnitaryHaar (Fin k)

set_option maxHeartbeats 1800000 in
theorem exists_eq_smul_one_crossoverSourceCompact_equivariantBlockMean
    {N : ℕ} {t : ℝ} (ht : 0 < t) (F : (Fin N → U) → M)
    (hEq : ∀ u x, F (fun i ↦ u * x i * u⁻¹) = u.val * F x * u.valᴴ) :
    let η := (H).withDensity (ginibreSpectralHeatKernel k t)
    let P := Measure.pi (fun _ : Fin N ↦ η)
    Integrable (fun x i b ↦ F x i b) P →
    ∃ a : ℂ, Matrix.of (fun i b ↦
      (⟨∫ x, (F x i b).re ∂P, ∫ x, (F x i b).im ∂P⟩ : ℂ)) = a • (1 : M) := by
  intro η P hVecI
  let : IsProbabilityMeasure η := isProbabilityMeasure_ginibreSpectralHeatStep k t ht
  let F₀ (x : Fin N → U) : V := fun i b ↦ F x i b
  let A : M := ∫ x, F₀ x ∂P
  have hA (u : U) : u.val * A * u.valᴴ = A := by
    let T : V →L[ℂ] V := LinearMap.toContinuousLinearMap
      { toFun := fun D i b ↦ (u.val * Matrix.of D * u.valᴴ) i b
        map_add' := fun B D ↦ by
          change u.val * (Matrix.of B + Matrix.of D) * u.valᴴ =
            u.val * Matrix.of B * u.valᴴ + u.val * Matrix.of D * u.valᴴ
          rw [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun z D ↦ by
          change u.val * (z • Matrix.of D) * u.valᴴ = z • (u.val * Matrix.of D * u.valᴴ)
          rw [Matrix.mul_smul, Matrix.smul_mul] }
    let C (v : U) := u * v * u⁻¹
    have hC : MeasurePreserving (fun x : Fin N → U ↦ C ∘ x) P P :=
      measurePreserving_pi _ _ (fun _ ↦ measurePreserving_crossoverSourceSpectralHeat_conj ht u)
    have hFM : AEStronglyMeasurable F₀ (P.map (fun x : Fin N → U ↦ C ∘ x)) :=
      hC.map_eq.symm ▸ hVecI.aestronglyMeasurable
    have hMap := integral_map hC.aemeasurable hFM
    rw [hC.map_eq] at hMap
    change T (∫ x, F₀ x ∂P) = ∫ x, F₀ x ∂P
    rw [← T.integral_comp_comm (show Integrable F₀ P from hVecI), hMap]
    apply integral_congr_ae
    exact ae_of_all _ fun x ↦ by
      change u.val * F x * u.valᴴ = F (C ∘ x)
      exact (hEq u x).symm
  obtain ⟨a, ha⟩ := exists_eq_smul_one_of_crossover_unitaryConjInvariant A hA
  refine ⟨a, ?_⟩
  rw [← ha]
  apply Matrix.ext
  intro i b
  let E : V →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun B ↦ B i b
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hEI := E.integrable_comp (show Integrable F₀ P from hVecI)
  have hE := E.integral_comp_comm (show Integrable F₀ P from hVecI)
  apply Complex.ext
  · change (∫ x, (E (F₀ x)).re ∂P) = (E (∫ x, F₀ x ∂P)).re
    rw [← hE]
    exact Complex.reCLM.integral_comp_comm hEI
  · change (∫ x, (E (F₀ x)).im ∂P) = (E (∫ x, F₀ x ∂P)).im
    rw [← hE]
    exact Complex.imCLM.integral_comp_comm hEI

end NHBandPoisson
