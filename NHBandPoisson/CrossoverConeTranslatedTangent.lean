module

public import NHBandPoisson.CrossoverConeSmallTimeTangent
public import NHBandPoisson.CrossoverConeCongruenceMetric

/-! The small-time tangent law from any positive cone point is the
congruence image of the tangent law at the identity. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory Topology Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ

theorem tendsto_crossoverFreeWeylConeTerminalLaw_translated_smallTime (k : ℕ) (J : M[k+1]) :
    Tendsto (fun t : Set.Ioi (0:ℝ) ↦ (crossoverFreeWeylConeTerminalLaw t.2 k).map
      (fun P : M[k+1] ↦ (Real.sqrt (t:ℝ))⁻¹ • (J*P*Jᴴ-J*Jᴴ)))
      (Filter.comap Subtype.val (𝓝 (0:ℝ)))
      (𝓝 ((crossoverCholeskyFlatTerminalTangentLaw k).map
        (fun p ↦ J*(crossoverCholeskyEndpointTangent k p+(crossoverCholeskyEndpointTangent k p)ᴴ)*Jᴴ))) := by
  let F (P : M[k+1]) := J*P*Jᴴ
  let A (p : crossoverCholeskyEndpointSpace k) :=
    crossoverCholeskyEndpointTangent k p+(crossoverCholeskyEndpointTangent k p)ᴴ
  have hF : Continuous F := (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  have hD := continuous_crossoverCholeskyEndpointTangent k
  have hA : Measurable A := (hD.add hD.matrix_conjTranspose).measurable
  have h := (ProbabilityMeasure.continuous_map hF).tendsto _ |>.comp (tendsto_crossoverFreeWeylConeTerminalLaw_smallTime k)
  have hMap {X : Type} [MeasurableSpace X] (μ : ProbabilityMeasure X) (G : X→M[k+1])
      (hG : Measurable G) : (μ.map G).map F=μ.map (F ∘ G) := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    exact Measure.map_map hF.measurable hG
  have hLimit := hMap (crossoverCholeskyFlatTerminalTangentLaw k) A hA
  change Tendsto _ _ (𝓝 (((crossoverCholeskyFlatTerminalTangentLaw k).map A).map F)) at h
  rw [hLimit] at h
  refine h.congr ?_
  intro t
  let G (P : M[k+1]) := (Real.sqrt (t:ℝ))⁻¹ • (P-1)
  have hG' : Continuous (fun p : M[k+1] ↦ p-(1:M[k+1])) := continuous_id.sub continuous_const
  have hG : Measurable G := (hG'.const_smul (Real.sqrt (t:ℝ))⁻¹).measurable
  change ((crossoverFreeWeylConeTerminalLaw t.2 k).map G).map F=_
  rw [hMap _ _ hG]
  congr 1
  funext P
  change J*((Real.sqrt (t:ℝ))⁻¹ • (P-1))*Jᴴ=(Real.sqrt (t:ℝ))⁻¹ • (J*P*Jᴴ-J*Jᴴ)
  rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul]

end NHBandPoisson
