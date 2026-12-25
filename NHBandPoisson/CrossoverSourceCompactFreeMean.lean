module

public import NHBandPoisson.CrossoverSourceCompactAngularQuadratic
public import NHBandPoisson.CrossoverSourceCompactLogConjugation
public import NHBandPoisson.CrossoverSourceUnitaryInvariantMean

/-! The free two-step inverse-angular quadratic has an exactly scalar
mean for the compact spectral heat step and the invariant logarithm. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise ENNReal

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "V" => Fin k → Fin k → ℂ
local notation "U" => ComplexUnitary (Fin k)
local notation "H" => complexUnitaryHaar (Fin k)

theorem measurePreserving_crossoverSourceSpectralHeat_conj {t : ℝ} (ht : 0 < t) (u : U) :
    let η := (H).withDensity (ginibreSpectralHeatKernel k t)
    MeasurePreserving (fun v : U ↦ u * v * u⁻¹) η η := by
  let C (v : U) := u * v * u⁻¹
  let p := ginibreSpectralHeatKernel k t
  have hp : Measurable p := measurable_ginibreSpectralHeatKernel k t
  have hC : MeasurePreserving C H H :=
    (measurePreserving_mul_right H u⁻¹).comp (measurePreserving_mul_left H u)
  have hc : p ∘ C = p := funext (ginibreSpectralHeatKernel_conj t ht u)
  exact ⟨hC.measurable, by
    change ((H).withDensity p).map C = (H).withDensity p
    calc
      _ = ((H).withDensity (p ∘ C)).map C := by rw [hc]
      _ = (H).withDensity p := map_withDensity_comp_of_measurePreserving hC hp⟩

theorem crossoverSourceAngularInverseQuadratic_conj (u : U) (A B : M) :
    crossoverSourceAngularInverseQuadratic (u.val * A * u.valᴴ) (u.val * B * u.valᴴ) =
      u.val * crossoverSourceAngularInverseQuadratic A B * u.valᴴ := by
  have hU : u.valᴴ * u.val = 1 := Unitary.star_mul_self_of_mem u.property
  have hPow (X : M) :
      (u.val * X * u.valᴴ)^2 = u.val * X^2 * u.valᴴ := by
    rw [pow_two, pow_two]
    calc
      _ = u.val * X * (u.valᴴ * u.val) * X * u.valᴴ := by noncomm_ring
      _ = _ := by rw [hU, Matrix.mul_one]; noncomm_ring
  have hSub : u.val * A * u.valᴴ - u.val * B * u.valᴴ = u.val * (A - B) * u.valᴴ := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [crossoverSourceAngularInverseQuadratic_eq, crossoverSourceAngularInverseQuadratic_eq, hSub,
    hPow, hPow, hPow]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul]

set_option maxHeartbeats 1200000 in
theorem exists_eq_smul_one_crossoverSourceCompactAngular_freeMean {t : ℝ} (ht : 0 < t)
    (Z : U → M) (hZ : Measurable Z)
    (hEq : ∀ u v, Z (u * v * u⁻¹) = u.val * Z v * u.valᴴ)
    (hI : Integrable (fun u ↦ ‖Z u‖^4) ((H).withDensity (ginibreSpectralHeatKernel k t))) :
    let η := (H).withDensity (ginibreSpectralHeatKernel k t)
    let P := Measure.pi (fun _ : Fin 2 ↦ η)
    let F (x : Fin 2 → U) := crossoverSourceAngularInverseQuadratic (Z (x 0)) (Z (x 1))
    ∃ a : ℂ, Matrix.of (fun i b ↦
      (⟨∫ x, (F x i b).re ∂P, ∫ x, (F x i b).im ∂P⟩ : ℂ)) = a • (1 : M) := by
  intro η P F
  let : IsProbabilityMeasure η := isProbabilityMeasure_ginibreSpectralHeatStep k t ht
  have hF : Measurable F := measurable_crossoverSourceAngularInverseQuadratic
    (hZ.comp (measurable_pi_apply 0)) (hZ.comp (measurable_pi_apply 1))
  have hFourth (a : Fin 2) : Integrable (fun x : Fin 2 → U ↦ ‖Z (x a)‖^4) P :=
    (measurePreserving_eval (fun _ : Fin 2 ↦ η) a).integrable_comp_of_integrable hI
  let Q (x : Fin 2 → U) := (k : ℝ) * ((1 + ‖Z (x 0)‖^4) + (1 + ‖Z (x 1)‖^4))
  have hQ : Integrable Q P :=
    (((integrable_const _).add (hFourth 0)).add ((integrable_const _).add (hFourth 1))).const_mul _
  have hVec : Measurable (fun x : Fin 2 → U ↦ (fun i b : Fin k ↦ F x i b)) := hF
  have hVecI : Integrable (fun x : Fin 2 → U ↦ (fun i b : Fin k ↦ F x i b)) P :=
    hQ.mono' hVec.stronglyMeasurable.aestronglyMeasurable (ae_of_all _ fun x ↦ by
      change ‖F x‖ ≤ Q x
      refine (norm_crossoverSourceAngularInverseQuadratic_le _ _).trans
        (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (Nat.cast_nonneg _))
      · nlinarith only [sq_nonneg (‖Z (x 0)‖ ^ 2 - 1), sq_nonneg ‖Z (x 0)‖]
      · nlinarith only [sq_nonneg (‖Z (x 1)‖ ^ 2 - 1), sq_nonneg ‖Z (x 1)‖])
  let F₀ (x : Fin 2 → U) : V := fun i b ↦ F x i b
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
    have hC : MeasurePreserving (fun x : Fin 2 → U ↦ C ∘ x) P P :=
      measurePreserving_pi _ _ (fun _ ↦ measurePreserving_crossoverSourceSpectralHeat_conj ht u)
    have hFM : AEStronglyMeasurable F₀ (P.map (fun x : Fin 2 → U ↦ C ∘ x)) :=
      hC.map_eq.symm ▸ hVecI.aestronglyMeasurable
    have hMap := integral_map hC.aemeasurable hFM
    rw [hC.map_eq] at hMap
    change T (∫ x, F₀ x ∂P) = ∫ x, F₀ x ∂P
    rw [← T.integral_comp_comm (show Integrable F₀ P from hVecI), hMap]
    apply integral_congr_ae
    exact ae_of_all _ fun x ↦ by
      change u.val * F x * u.valᴴ = F (C ∘ x)
      simp only [F, Function.comp_apply, C, hEq, crossoverSourceAngularInverseQuadratic_conj]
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
