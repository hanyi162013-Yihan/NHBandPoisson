module

public import NHBandPoisson.CrossoverFreeCholeskyState

/-! The joint log diagonal path marginal is assembled from independent
real drivers. The conditional shear laws integrate to one at each row. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace NHBandPoisson

local notation "D[" k "]" => C(unitInterval,Fin k→ℝ)
local notation "B" => C(unitInterval,ℝ)
local notation "X[" k "]" => D[k]×C(unitInterval,Fin k→Fin k→ℂ)

def crossoverFreeCholeskyDiagonalPathMarginal (T : ℝ) (v : ℕ→ℝ) :
    (k : ℕ)→ProbabilityMeasure D[k+1]
  | 0 => (crossoverCholeskyDiagonalFreePathLaw T (v 0)).map crossoverRankOneLogVector
  | k+1 => ((crossoverFreeCholeskyDiagonalPathMarginal T v k).prod
      (crossoverCholeskyDiagonalFreePathLaw T (v (k+1)))).map (crossoverAppendLogPath (k+1))

theorem map_crossoverFreeCholeskyRankStep_logPaths {T : ℝ} (hT : 0<T) (k : ℕ)
    (v : ℝ) (μ : ProbabilityMeasure X[k]) :
    (crossoverFreeCholeskyRankStep k hT v μ).map Prod.fst=
      ((μ.map Prod.fst).prod (crossoverCholeskyDiagonalFreePathLaw T v)).map (crossoverAppendLogPath k) := by
  let ν := crossoverCholeskyDiagonalFreePathLaw T v
  let F := crossoverAppendLogPath k
  have hF : Measurable F := (continuous_crossoverAppendLogPath k).measurable
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod]
  have hProd : ((μ:Measure X[k]).map Prod.fst).prod (ν:Measure B)=
      ((μ:Measure X[k]).prod (ν:Measure B)).map (Prod.map Prod.fst id) := by
    rw [← Measure.map_prod_map _ _ measurable_fst measurable_id,Measure.map_id]
  rw [hProd,Measure.map_map hF (measurable_fst.prodMap measurable_id)]
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf measurable_fst]
  erw [lintegral_crossoverFreeCholeskyRankStep k hT v μ _ (hf.comp measurable_fst),
    lintegral_map hf (hF.comp (measurable_fst.prodMap measurable_id)),← ProbabilityMeasure.toMeasure_prod]
  apply lintegral_congr
  intro x
  change (∫⁻ _,f (F (x.1.1,x.2)) ∂(crossoverFreeCholeskyShearFiber k hT x:
    Measure C(unitInterval,EuclideanSpace ℝ (Fin k×Fin 2))))=f (F (x.1.1,x.2))
  simp [lintegral_const]

theorem map_crossoverFreeCholeskyState_logPaths {T : ℝ} (hT : 0<T) (v : ℕ→ℝ) (k : ℕ) :
    (crossoverFreeCholeskyState hT v k).map Prod.fst=crossoverFreeCholeskyDiagonalPathMarginal T v k := by
  induction k with
  | zero =>
    apply ProbabilityMeasure.toMeasure_injective
    simp only [crossoverFreeCholeskyState,crossoverFreeCholeskyDiagonalPathMarginal,ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map measurable_fst
      (continuous_crossoverRankOneLogVector.prodMk continuous_crossoverRankOnePositivePath).measurable]
    rfl
  | succ k ih =>
    rw [crossoverFreeCholeskyState,crossoverFreeCholeskyDiagonalPathMarginal,
      map_crossoverFreeCholeskyRankStep_logPaths,ih]

end NHBandPoisson
