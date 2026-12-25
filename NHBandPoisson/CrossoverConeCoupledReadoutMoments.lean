module

public import NHBandPoisson.CrossoverConeClippedGramLinearization
public import NHBandPoisson.CrossoverConeIsotropicEulerGramLinearization

/-! Quadratic readout errors are controlled in mean square by the
normalized coupling and its fourth moments. -/

public noncomputable section

open Function Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory Matrix.Norms.Frobenius

namespace NHBandPoisson

variable {Ω E F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedAddCommGroup F]

theorem memLp_and_integral_norm_sq_le_of_scaled_bound
    (μ : Measure Ω) (X : Ω → E) (Y : Ω → ℝ) (Z : Ω → F)
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (hZ : AEStronglyMeasurable Z μ)
    {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ p, ‖Z p‖ ≤ Real.sqrt t*‖X p‖ + t*Y p) :
    MemLp Z 2 μ ∧
      (∫ p, ‖Z p‖^2 ∂μ) ≤
        2*t*(∫ p, ‖X p‖^2 ∂μ) + 2*t^2*(∫ p, (Y p)^2 ∂μ) := by
  have hXi : Integrable (fun p ↦ ‖X p‖^2) μ := hX.integrable_norm_pow (by decide)
  have hYi : Integrable (fun p ↦ (Y p)^2) μ :=
    (memLp_two_iff_integrable_sq hY.aestronglyMeasurable).mp hY
  let b (p : Ω) := (2*t)*‖X p‖^2 + (2*t^2)*(Y p)^2
  have hb : Integrable b μ := (hXi.const_mul _).add (hYi.const_mul _)
  have hPt (p : Ω) : ‖Z p‖^2 ≤ b p := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (h p) 2
    have hAux := sq_nonneg (Real.sqrt t*‖X p‖-t*Y p)
    have hs := Real.sq_sqrt ht
    unfold b
    nlinarith only [hsq,hAux,hs]
  have hZi : Integrable (fun p ↦ ‖Z p‖^2) μ :=
    hb.mono' (hZ.norm.pow 2) (ae_of_all _ fun p ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hPt p)
  refine ⟨(memLp_two_iff_integrable_sq_norm hZ).mpr hZi,?_⟩
  refine (integral_mono hZi hb hPt).trans_eq ?_
  unfold b
  rw [integral_add (hXi.const_mul _) (hYi.const_mul _),integral_const_mul,integral_const_mul]

theorem memLp_and_integral_one_add_norm_sq_pair_le {A B : Type*}
    [NormedAddCommGroup A] [NormedAddCommGroup B]
    (μ : Measure Ω) [IsFiniteMeasure μ] (U : Ω → A) (V : Ω → B)
    (hU : MemLp U 4 μ) (hV : MemLp V 4 μ) :
    MemLp (fun p ↦ 1+‖U p‖^2+‖V p‖^2) 2 μ ∧
      (∫ p, (1+‖U p‖^2+‖V p‖^2)^2 ∂μ) ≤
        3*(μ.real Set.univ + (∫ p, ‖U p‖^4 ∂μ)+(∫ p, ‖V p‖^4 ∂μ)) := by
  have hUi : Integrable (fun p ↦ ‖U p‖^4) μ := hU.integrable_norm_pow (by decide)
  have hVi : Integrable (fun p ↦ ‖V p‖^4) μ := hV.integrable_norm_pow (by decide)
  let f (p : Ω) := 1+‖U p‖^2+‖V p‖^2
  let b (p : Ω) := 3*((1:ℝ)+‖U p‖^4+‖V p‖^4)
  have hf : AEStronglyMeasurable f μ :=
    (aestronglyMeasurable_const.add (hU.aestronglyMeasurable.norm.pow 2)).add
      (hV.aestronglyMeasurable.norm.pow 2)
  have hb : Integrable b μ := (((integrable_const (1:ℝ)).add hUi).add hVi).const_mul _
  have hPt (p : Ω) : (f p)^2 ≤ b p := by
    unfold f b
    nlinarith only [sq_nonneg (1-‖U p‖^2),sq_nonneg (1-‖V p‖^2),
      sq_nonneg (‖U p‖^2-‖V p‖^2)]
  have hfi : Integrable (fun p ↦ (f p)^2) μ := hb.mono' (hf.pow 2)
    (ae_of_all _ fun p ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hPt p)
  refine ⟨(memLp_two_iff_integrable_sq hf).mpr hfi,?_⟩
  refine (integral_mono hfi hb hPt).trans_eq ?_
  unfold b
  have hU' : Integrable (fun p ↦ (1:ℝ)+‖U p‖^4) μ := (integrable_const _).add hUi
  rw [integral_const_mul,integral_add hU' hVi,integral_add (integrable_const _) hUi,
    integral_const,smul_eq_mul,mul_one]

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "E[" k "]" => EuclideanSpace ℝ (GinibreHermitianComponent k)

@[expose] def crossoverConeCoupledEulerFactorReadout (k : ℕ) (r : ℝ) {t : ℝ} (ht : 0 < t)
    (q : E[k+1] × E[k+1]) : M[k+1] × M[k+1] :=
  (crossoverConeClippedEulerFactorReadout k r (Real.sqrt t • q.1),
    crossoverConeIsotropicEulerFactorReadout k ht q.2)

theorem measurable_crossoverConeCoupledEulerFactorReadout (k : ℕ) (r : ℝ) {t : ℝ} (ht : 0 < t) :
    Measurable (crossoverConeCoupledEulerFactorReadout k r ht) :=
  ((measurable_crossoverConeClippedEulerFactorReadout k r).comp
    (measurable_fst.const_smul (Real.sqrt t))).prodMk
    ((measurable_crossoverConeIsotropicEulerFactorReadout k ht).comp measurable_snd)

theorem map_crossoverConeCoupledEulerFactorReadout_fst (k : ℕ) (r : ℝ) {t : ℝ} (ht : 0 < t)
    (π : ProbabilityMeasure (E[k+1] × E[k+1]))
    (hπ : π.map Prod.fst = crossoverFreeWeylNormalizedEulerCoordinateLaw t k) :
    (π.map (crossoverConeCoupledEulerFactorReadout k r ht)).map Prod.fst =
      crossoverFreeWeylClippedFactorLaw k t r := by
  let R := crossoverConeClippedEulerFactorReadout k r
  let S (u : E[k+1]) := Real.sqrt t • u
  have hR := measurable_crossoverConeClippedEulerFactorReadout k r
  have hS : Measurable S := measurable_id.const_smul (Real.sqrt t)
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map,crossoverFreeWeylClippedFactorLaw]
  rw [Measure.map_map measurable_fst (measurable_crossoverConeCoupledEulerFactorReadout k r ht)]
  change (π : Measure (E[k+1] × E[k+1])).map (R ∘ S ∘ Prod.fst) =
    (crossoverFreeWeylEulerCoordinateLaw t k : Measure E[k+1]).map R
  rw [← Measure.map_map hR (hS.comp measurable_fst),← Measure.map_map hS measurable_fst]
  have hp : (π : Measure (E[k+1] × E[k+1])).map Prod.fst =
      (crossoverFreeWeylNormalizedEulerCoordinateLaw t k : Measure E[k+1]) := congrArg Subtype.val hπ
  rw [hp,crossoverFreeWeylEulerCoordinateLaw_eq_scaled,ProbabilityMeasure.toMeasure_map]

theorem map_crossoverConeCoupledEulerFactorReadout_snd (k : ℕ) (r : ℝ) {t : ℝ} (ht : 0 < t)
    (π : ProbabilityMeasure (E[k+1] × E[k+1]))
    (hπ : π.map Prod.snd = crossoverConeStandardEulerGaussian (k+1)) :
    (π.map (crossoverConeCoupledEulerFactorReadout k r ht)).map Prod.snd =
      crossoverConeIsotropicGaussianFactorLaw k ht := by
  let F := crossoverConeIsotropicEulerFactorReadout k ht
  have hF := measurable_crossoverConeIsotropicEulerFactorReadout k ht
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map measurable_snd (measurable_crossoverConeCoupledEulerFactorReadout k r ht)]
  change (π : Measure (E[k+1] × E[k+1])).map (F ∘ Prod.snd) = _
  rw [← Measure.map_map hF measurable_snd]
  have hp : (π : Measure (E[k+1] × E[k+1])).map Prod.snd =
      (crossoverConeStandardEulerGaussian (k+1) : Measure E[k+1]) := congrArg Subtype.val hπ
  rw [hp]
  exact congrArg Subtype.val (map_crossoverConeStandardEulerGaussian_isotropicFactor k ht)

end NHBandPoisson
