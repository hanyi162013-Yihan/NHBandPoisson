module

public import NHBandPoisson.CrossoverArcRestrictionRootMomentMeasurable

/-! The absolute first moment of the root trace controls the cutoff
collar without introducing a square-root loss in the expectation. -/

@[expose] public noncomputable section

open MeasureTheory Polynomial Matrix
open scoped ENNReal Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "M" => Matrix I I ℂ

def crossoverArcRestrictionTraceAbsoluteRootSum (U V : Finset I) (A : M) (H η : I→ℂ)
    (ε s σ : ℂ) (f : ℂ→ℂ) : ℝ≥0∞ :=
  ∑' u : crossoverArcSimpleRoots (crossoverArcRestrictionPencilPolynomial U V A H η ε s σ),
    ENNReal.ofReal ‖crossoverArcRestrictionRootWeight U V A H η ε s σ u*f u‖

theorem ofReal_norm_crossoverArcRestrictionTrace_le_absoluteRootSum
    (U V : Finset I) (A : M) (H η : I→ℂ) (ε s σ : ℂ) (f : ℂ→ℂ)
    (hSep : (crossoverArcRestrictionPencilPolynomial U V A H η ε s σ).Separable) :
    ENNReal.ofReal ‖crossoverArcRestrictionTrace U V A H η ε σ f s‖≤
      crossoverArcRestrictionTraceAbsoluteRootSum U V A H η ε s σ f := by
  unfold crossoverArcRestrictionTrace crossoverArcRestrictionTraceAbsoluteRootSum
  rw [crossoverArcSimpleRootSum_eq_finset hSep
    (fun u ↦ ENNReal.ofReal ‖crossoverArcRestrictionRootWeight U V A H η ε s σ u*f u‖)]
  exact (ENNReal.ofReal_le_ofReal (norm_sum_le _ _)).trans_eq
    (ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ norm_nonneg _))

theorem measurable_crossoverArcRestrictionTraceAbsoluteRootSum
    (U V : Finset I) (hVU : V⊆U) (H η : I→ℂ) (ε σ : ℂ) {f : ℂ→ℂ}
    (hf : Measurable f) :
    Measurable (fun x : M × ℂ ↦ crossoverArcRestrictionTraceAbsoluteRootSum U V x.1 H η ε x.2 σ f) := by
  let P := M × ℂ
  let p (x : P) := crossoverArcRestrictionPencilPolynomial U V x.1 H η ε x.2 σ
  let T (z : ℂ × P) : ℂ × (M × (ℂ × ℂ)) := (z.1,(z.2.1,(z.2.2,σ)))
  have hT (z : ℂ × P) : AnalyticAt ℂ T z := by
    let L := ContinuousLinearMap.snd ℂ ℂ P
    exact ((ContinuousLinearMap.fst ℂ ℂ P).analyticAt z).prod
      (((ContinuousLinearMap.fst ℂ M ℂ).comp L).analyticAt z |>.prod
        (((ContinuousLinearMap.snd ℂ M ℂ).comp L).analyticAt z |>.prod analyticAt_const))
  have hp (z : ℂ × P) : AnalyticAt ℂ (fun x : ℂ × P ↦ (p x.2).eval x.1) z :=
    (analyticAt_eval_crossoverArcRestrictionPencil_joint U V hVU H η ε (T z)).comp (hT z)
  have hTm : Measurable T := measurable_fst.prodMk
    ((measurable_fst.comp measurable_snd).prodMk
      ((measurable_snd.comp measurable_snd).prodMk measurable_const))
  have hW := (measurable_crossoverArcRestriction_joint_rootVelocities U V hVU H η ε).1
  have hg : Measurable (fun z : ℂ × P ↦ ENNReal.ofReal
      ‖crossoverArcRestrictionRootWeight U V z.2.1 H η ε z.2.2 σ z.1*f z.1‖) :=
    ((hW.comp hTm).mul (hf.comp measurable_fst)).norm.ennreal_ofReal
  have hBorel : BorelSpace P := inferInstance
  exact @measurable_crossoverArcSimpleRootSum P _ _ _ _ _ _ hBorel p hp _ hg

end NHBandPoisson
