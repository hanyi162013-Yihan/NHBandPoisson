module

public import PeriodicBands.PrincipalReplacementRate
public import PeriodicBands.ComplexPrincipalCoupledComparison
public import PeriodicBands.ComplexLogMeanDeficitSquare

/-! # Actual finite-family real-entry principal-square replacement without entropy

The only moment conditions on entry laws are their defining centered unit
second moments. Coupling and Frobenius budgets are stated explicitly. No
square-tail or conditional-center integrability estimate is assumed.
-/

@[expose] public section
noncomputable section
open Matrix MeasureTheory EllipticLaw EllipticLaw.Section4 Filter
open scoped ENNReal Matrix.Norms.Elementwise Topology
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 10000000

theorem finite_family_complex_principal_replacement
    {F : Type*} [Fintype F] [Nonempty F]
    (laws : F → CenteredUnitLaw) {ell U : ℝ} (hell : 0 < ell) (hU : 0 < U) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ w : ℕ in atTop,
      ∀ (m : ℕ), 0 < m → w ≤ m →
      ∀ (tagsX tagsY : Fin w → Fin w → F) (θ : Fin w → Fin w → ℂ),
      (∀ i j, ‖θ i j‖ ∈ Set.Icc ell U) →
      ∀ (Ω Λ : Type*) [MeasurableSpace Ω] [MeasurableSpace Λ],
      ∀ (ρ : Measure Ω) [IsProbabilityMeasure ρ] (μ : Measure Λ) [IsProbabilityMeasure μ],
      ∀ (B : Ω → Matrix (Fin w) (Fin m) ℂ) (C : Ω → Matrix (Fin m) (Fin w) ℂ)
        (E : Ω → Matrix (Fin m) (Fin m) ℂ),
      Measurable B → Measurable C → Measurable E →
      ∀ (o : Λ → Ω) (x y : Λ → Fin w → Fin w → ℂ),
      MeasurePreserving (fun q => (o q, x q)) μ
        (ρ.prod (Measure.pi (fun i => Measure.pi (fun j => (laws (tagsX i j)).law)))) →
      MeasurePreserving (fun q => (o q, y q)) μ
        (ρ.prod (Measure.pi (fun i => Measure.pi (fun j => (laws (tagsY i j)).law)))) →
      ∀ (s : Set ℂ), volume s ≠ ∞ → IntegrableOn (fun z : ℂ => ‖z‖ ^ 2) s →
      ∀ V : ℝ,
      Integrable (fun q => matrixFrobeniusSq
        (Matrix.fromBlocks (complexRectangularNoise θ (x q)) (B (o q)) (C (o q)) (E (o q)))) μ →
      Integrable (fun q => matrixFrobeniusSq
        (Matrix.fromBlocks (complexRectangularNoise θ (y q)) (B (o q)) (C (o q)) (E (o q)))) μ →
      (∫ q, matrixFrobeniusSq
        (Matrix.fromBlocks (complexRectangularNoise θ (x q)) (B (o q)) (C (o q)) (E (o q))) ∂μ) ≤ V * (w + m : ℕ) →
      (∫ q, matrixFrobeniusSq
        (Matrix.fromBlocks (complexRectangularNoise θ (y q)) (B (o q)) (C (o q)) (E (o q))) ∂μ) ≤ V * (w + m : ℕ) →
      (∫ q : Λ × ℂ,
        |normalizedLogDet (Matrix.fromBlocks (complexRectangularNoise θ (x q.1)) (B (o q.1)) (C (o q.1)) (E (o q.1))) q.2 -
         normalizedLogDet (Matrix.fromBlocks (complexRectangularNoise θ (y q.1)) (B (o q.1)) (C (o q.1)) (E (o q.1))) q.2|
        ∂μ.prod (volume.restrict s)) ≤
        principalReplacementEnvelope c s V w (w + m) := by
  obtain ⟨c, hc, hTail⟩ := finite_family_complex_log_mean_deficit_square laws hell hU
  refine ⟨c, hc, ?_⟩
  filter_upwards [hTail, eventually_ge_atTop 1] with w hTail hw1
  intro m hm hWM tagsX tagsY θ hθ Ω Λ mΩ mΛ ρ hρ μ hμ B C E hB hC hE o x y hReadX hReadY
    s hs hz2 V hFX hFY hMeanX hMeanY
  have hO : MeasurePreserving o μ ρ := measurePreserving_fst.comp hReadX
  have hOutside := principal_outside_frobenius_budget ρ μ (fun q => complexRectangularNoise θ (x q))
    B C E hB hC hE o hO hFX hMeanX
  have hk : 0 ≤ c * w := mul_nonneg hc.le (Nat.cast_nonneg _)
  have hLog : 0 ≤ Real.log (w : ℝ) := Real.log_nonneg (by exact_mod_cast hw1)
  have hε : 0 ≤ c * (1 + Real.log w) / w := by
    exact div_nonneg (mul_nonneg hc.le (by linarith)) (Nat.cast_nonneg _)
  have hp : 0 ≤ min 1 (c / Real.sqrt w) := le_min (by norm_num) (div_nonneg hc.le (Real.sqrt_nonneg _))
  have hRaw := complex_principal_coupled_potential_comparison ρ μ (by omega) hm hWM
    (fun i j => laws (tagsX i j)) (fun i j => laws (tagsY i j)) θ hell hU hθ
    B C E hB hC hE hOutside.1 hOutside.2.1 hOutside.2.2.1 o x y hReadX hReadY
    (c * w) (c * (1 + Real.log w) / w) (min 1 (c / Real.sqrt w)) hk hε hp
    (hTail tagsX θ hθ) (hTail tagsY θ hθ) s hs hz2 V hFX hFY hMeanX hMeanY
  let K := fun q => matrixFrobeniusSq (B q) / 2 + matrixFrobeniusSq (C q) / 2 + matrixFrobeniusSq (E q)
  have hK : Integrable K ρ := ((hOutside.1.div_const 2).add (hOutside.2.1.div_const 2)).add hOutside.2.2.1
  let G := volume.real s * (∫ q, K q + (w : ℝ) * Real.log 2 ∂ρ) +
    ((w : ℝ) / 2 + m) * (∫ z in s, ‖z‖ ^ 2) + (m : ℝ) * Real.sqrt (2 * Real.pi * volume.real s)
  have hG : G ≤ (w + m : ℕ) * principalSchurGeometry s V := by
    dsimp only [G]
    rw [integral_add hK (integrable_const _), integral_const, probReal_univ, one_smul]
    exact principal_schur_geometry_linear_bound s V _ w m hOutside.2.2.2
  have hN : (0 : ℝ) < (w + m : ℕ) := by exact_mod_cast (by omega : 0 < w + m)
  have hCost : (volume.real s * (c * w) + (c * (1 + Real.log w) / w) * G) / (w + m : ℕ) ≤
      volume.real s * c * ((w : ℝ) / (w + m : ℕ)) +
        (c * (1 + Real.log w) / w) * principalSchurGeometry s V := by
    apply (div_le_iff₀ hN).mpr
    have hScaled := mul_le_mul_of_nonneg_left hG hε
    calc
      _ ≤ volume.real s * (c * w) + (c * (1 + Real.log w) / w) * ((w + m : ℕ) * principalSchurGeometry s V) := by linarith
      _ = _ := by field_simp
  change (∫ q : Λ × ℂ,
    |normalizedLogDet (Matrix.fromBlocks (complexRectangularNoise θ (x q.1)) (B (o q.1)) (C (o q.1)) (E (o q.1))) q.2 -
     normalizedLogDet (Matrix.fromBlocks (complexRectangularNoise θ (y q.1)) (B (o q.1)) (C (o q.1)) (E (o q.1))) q.2|
    ∂μ.prod (volume.restrict s)) ≤ _ at hRaw
  change (∫ q : Λ × ℂ,
    |normalizedLogDet (Matrix.fromBlocks (complexRectangularNoise θ (x q.1)) (B (o q.1)) (C (o q.1)) (E (o q.1))) q.2 -
     normalizedLogDet (Matrix.fromBlocks (complexRectangularNoise θ (y q.1)) (B (o q.1)) (C (o q.1)) (E (o q.1))) q.2|
    ∂μ.prod (volume.restrict s)) ≤ _
  unfold principalReplacementEnvelope
  dsimp only [G, K] at hCost
  linarith

end PeriodicBands
