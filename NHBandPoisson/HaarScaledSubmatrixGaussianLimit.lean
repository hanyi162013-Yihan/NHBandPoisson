module

public import NHBandPoisson.PolarRowFactorConcentration
public import NHBandPoisson.ContinuousObservationSlutsky
public import NHBandPoisson.EntryMarginals

/-! At any finitely many distinct rows and columns, the scaled entries
of a growing Haar unitary converge jointly to independent circular Gaussians. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory TopologicalSpace
open scoped Matrix Matrix.Norms.L2Operator NNReal Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

theorem measurePreserving_circularGaussianRows_select_columns {J : Type*} [Fintype J]
    (σ : ℝ≥0) (d : K ↪ J) :
    MeasurePreserving (fun z : Matrix I J ℂ ↦ z.submatrix id d)
      (circularGaussianRowArrayLaw I J σ) (circularGaussianRowArrayLaw I K σ) :=
  measurePreserving_pi _ _ fun _ ↦ measurePreserving_pi_restrict_embedding d (circularGaussian σ)

def scaledHaarSubmatrix {W : ℕ} (e : I ↪ Fin W) (d : K ↪ Fin W)
    (U : ComplexUnitary (Fin W)) : Matrix I K ℂ :=
  (Real.sqrt (W : ℝ) : ℂ) • U.val.submatrix e d

theorem continuous_scaledHaarSubmatrix {W : ℕ} (e : I ↪ Fin W) (d : K ↪ Fin W) :
    Continuous (scaledHaarSubmatrix e d) := by
  have hS : Continuous (fun U : ComplexUnitary (Fin W) ↦ U.val.submatrix e d) :=
    continuous_pi fun j ↦ continuous_pi fun k ↦
      (continuous_apply (d k)).comp ((continuous_apply (e j)).comp continuous_subtype_val)
  exact (continuous_const (y := (Real.sqrt (W : ℝ) : ℂ))).smul hS

set_option maxHeartbeats 4500000 in
theorem tendsto_scaledHaarSubmatrixLaw (W : ℕ → ℕ) (hW : Tendsto W atTop atTop) (hPos : ∀ n, 0 < W n)
    (e : ∀ n, I ↪ Fin (W n)) (d : ∀ n, K ↪ Fin (W n)) :
    Tendsto (fun n ↦ observationLaw (complexUnitaryHaar (Fin (W n)))
      (continuous_scaledHaarSubmatrix (e n) (d n)).measurable) atTop
      (𝓝 (⟨circularGaussianRowArrayLaw I K (1 / 2), inferInstance⟩ : ProbabilityMeasure (Matrix I K ℂ))) := by
  let Ω n := Matrix I (Fin (W n)) ℂ
  let ν n : Measure (Ω n) := circularGaussianRowArrayLaw I (Fin (W n)) (1 / 2)
  let : ∀ n, IsProbabilityMeasure (ν n) := fun n ↦ inferInstanceAs
    (IsProbabilityMeasure (circularGaussianRowArrayLaw I (Fin (W n)) (1 / 2)))
  let F n (z : Ω n) := Matrix.submatrix z id (d n)
  let A n := inverseSqrtComplexRowGramAverage (I := I) (W := W n)
  let Y := Matrix I K ℂ
  let Z := Matrix I I ℂ
  letI : PseudoMetrizableSpace (Matrix I K ℂ) := inferInstanceAs (PseudoMetrizableSpace (I → K → ℂ))
  letI : PseudoMetrizableSpace (Matrix I I ℂ) := inferInstanceAs (PseudoMetrizableSpace (I → I → ℂ))
  let T (p : Y × Z) : Y := p.2 * p.1
  have hT : Continuous T := continuous_snd.matrix_mul continuous_fst
  have hF n : Measurable (F n) := (measurePreserving_circularGaussianRows_select_columns (I := I) (1 / 2) (d n)).measurable
  have hA n : Measurable (A n) := measurable_inverseSqrtComplexRowGramAverage (W n)
  let Q : ProbabilityMeasure Y := ⟨circularGaussianRowArrayLaw I K (1 / 2), inferInstanceAs
    (IsProbabilityMeasure (circularGaussianRowArrayLaw I K (1 / 2)))⟩
  have hQ n : observationLaw (ν n) (hF n) = Q := ProbabilityMeasure.toMeasure_injective
    (measurePreserving_circularGaussianRows_select_columns (I := I) (1 / 2) (d n)).map_eq
  have hWeak : Tendsto (fun n ↦ observationLaw (ν n) (hF n)) atTop (𝓝 Q) :=
    tendsto_const_nhds.congr fun n ↦ (hQ n).symm
  have hClose (V : Set Z) (hV : V ∈ 𝓝 (1 : Matrix I I ℂ)) :
      Tendsto (fun n ↦ (ν n).real {z | A n z ∉ V}) atTop (𝓝 0) :=
    (tendsto_measureReal_inverseSqrtComplexRowGramAverage_outside_nhds hV).comp hW
  have h := tendsto_continuousObservation_of_concentrating_second (Y := Matrix I K ℂ) (Z := Matrix I I ℂ) ν hF hA (1 : Matrix I I ℂ) hWeak hClose hT
    (fun y ↦ Matrix.one_mul y)
  refine h.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
  let P := F n
  let R (U : ComplexUnitary (Fin (W n))) := (Real.sqrt (W n : ℝ) : ℂ) • unitaryRowFrame (e n) U
  let M (z : Ω n) := A n z * z
  have hP : Measurable P := hF n
  have hR : Measurable R := ((continuous_const (y := (Real.sqrt (W n : ℝ) : ℂ))).smul
    (continuous_unitaryRowFrame (e n))).measurable
  have hMul : Continuous (fun p : Z × Ω n ↦ p.1 * p.2) := continuous_fst.matrix_mul continuous_snd
  have hM : Measurable M := hMul.measurable.comp ((hA n).prodMk measurable_id)
  change (ν n).map (P ∘ M) = (complexUnitaryHaar (Fin (W n))).map (P ∘ R)
  rw [← Measure.map_map hP hM, ← Measure.map_map hP hR]
  exact congrArg (fun m : Measure (Ω n) ↦ m.map P)
    (map_scaled_haarRowFrame_eq_gaussianFactor (hPos n) (e n)).symm

end NHBandPoisson
