module

public import NHBandPoisson.CrossoverCholeskySequentialHaar
public import NHBandPoisson.CrossoverFreeCholeskyTangentCoordinates
public import NHBandPoisson.CrossoverFreeCholeskyTerminalSemigroup

/-! The free process defines a Feller Markov semigroup on the
sequential endpoint coordinates of the positive Hermitian cone. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)
local notation "Y[" k "]" => crossoverCholeskyEndpointSpace k
local notation "Z[" k "]" => X[k+1]×Y[k]

def crossoverFreeCholeskyCoordinateLaw (T : ℝ) (v : ℕ→ℝ) (k : ℕ) : ProbabilityMeasure Y[k] :=
  (crossoverFreeCholeskyTangentCoordinates v k T).map (crossoverCholeskyEndpointScale (Real.sqrt T) k ∘ Prod.snd)

theorem crossoverFreeCholeskyCoordinateLaw_map_matrix {T : ℝ} (hT : 0<T) (v : ℕ→ℝ) (k : ℕ) :
    (crossoverFreeCholeskyCoordinateLaw T v k).map (fun p ↦ (crossoverCholeskyStateFromEndpoints k p).2)=
      crossoverFreeCholeskyTerminalLaw hT v k := by
  let A (p : Y[k]) := (crossoverCholeskyStateFromEndpoints k p).2
  let E (x : X[k+1]) : M[k+1] := x.2 1
  let D := crossoverCholeskyEndpointScale (Real.sqrt T) k ∘ (Prod.snd : Z[k]→Y[k])
  let μ := (crossoverFreeCholeskyTangentCoordinates v k T:Measure Z[k])
  have hA : Measurable A := (continuous_crossoverCholeskyStateFromEndpoints k).snd.measurable
  have hE : Measurable E := ((continuous_eval_const (1:unitInterval)).comp continuous_snd).measurable
  have hD : Measurable D := (continuous_crossoverCholeskyEndpointScale (Real.sqrt T) k).measurable.comp measurable_snd
  unfold crossoverFreeCholeskyTerminalLaw crossoverFreeCholeskyCoordinateLaw
  rw [← crossoverFreeCholeskyTangentCoordinates_map_state hT v k]
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  change (μ.map D).map A=(μ.map Prod.fst).map E
  rw [Measure.map_map hA hD,Measure.map_map hE measurable_fst]
  apply Measure.map_congr
  filter_upwards [ae_crossoverFreeCholeskyTangentCoordinates_terminal v k T] with p hp
  exact (congrArg Prod.snd hp).symm

theorem crossoverFreeCholeskyCoordinateLaw_semigroup {S T : ℝ} (hS : 0<S) (hT : 0<T)
    (v : ℕ→ℝ) (k : ℕ) :
    crossoverFreeCholeskyCoordinateLaw (S+T) v k=
      ((crossoverFreeCholeskyCoordinateLaw S v k).prod (crossoverFreeCholeskyCoordinateLaw T v k)).map
        (fun p ↦ crossoverCholeskyEndpointLeftTranslate k p.1 p.2) := by
  let A (p : Y[k]) := (crossoverCholeskyStateFromEndpoints k p).2
  let B (p : Y[k]×Y[k]) := crossoverCholeskyEndpointLeftTranslate k p.1 p.2
  let Mul (p : M[k+1]×M[k+1]) := p.1*p.2
  let μ := crossoverFreeCholeskyCoordinateLaw S v k
  let ν := crossoverFreeCholeskyCoordinateLaw T v k
  have hA : Continuous A := (continuous_crossoverCholeskyStateFromEndpoints k).snd
  have hE : MeasurableEmbedding A := hA.measurableEmbedding (injective_crossoverCholeskyStateFromEndpoints_matrix k)
  have hB : Measurable B := (continuous_crossoverCholeskyEndpointLeftTranslate k).measurable
  have hM : Measurable Mul := by
    apply Measurable.of_eval_matrix
    intro i j
    simp only [Mul,Matrix.mul_apply]
    exact Finset.measurable_sum _ fun l _ ↦ measurable_fst.eval_matrix.mul measurable_snd.eval_matrix
  have hEq : A ∘ B=Mul ∘ Prod.map A A := funext fun p ↦ crossoverCholeskyEndpointLeftTranslate_matrix k p.1 p.2
  have hLeft := crossoverFreeCholeskyCoordinateLaw_map_matrix (add_pos hS hT) v k
  have hμ := crossoverFreeCholeskyCoordinateLaw_map_matrix hS v k
  have hν := crossoverFreeCholeskyCoordinateLaw_map_matrix hT v k
  have hSemi := crossoverFreeCholeskyTerminalLaw_semigroup hS hT v k
  rw [← hLeft,← hμ,← hν] at hSemi
  apply ProbabilityMeasure.toMeasure_injective
  apply hE.map_injective
  simp only [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod]
  change (crossoverFreeCholeskyCoordinateLaw (S+T) v k:Measure Y[k]).map A=
    (((μ:Measure Y[k]).prod (ν:Measure Y[k])).map B).map A
  rw [Measure.map_map hA.measurable hB,hEq,← Measure.map_map hM (hA.measurable.prodMap hA.measurable),
    ← Measure.map_prod_map _ _ hA.measurable hA.measurable]
  simpa only [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod] using
    congrArg (fun q : ProbabilityMeasure M[k+1] ↦ (q:Measure M[k+1])) hSemi

def crossoverFreeCholeskyCoordinateTransition (T : ℝ) (v : ℕ→ℝ) (k : ℕ) (p : Y[k]) : ProbabilityMeasure Y[k] :=
  (crossoverFreeCholeskyCoordinateLaw T v k).map (crossoverCholeskyEndpointLeftTranslate k p)

theorem continuous_crossoverFreeCholeskyCoordinateTransition (T : ℝ) (v : ℕ→ℝ) (k : ℕ) :
    Continuous (crossoverFreeCholeskyCoordinateTransition T v k) :=
  (continuous_probabilityMeasure_map_family (continuous_crossoverCholeskyEndpointLeftTranslate k)).comp
    (continuous_id.prodMk continuous_const)

def crossoverFreeCholeskyCoordinateKernel (T : ℝ) (v : ℕ→ℝ) (k : ℕ) : Kernel Y[k] Y[k] :=
  probabilityMeasureKernelOfContinuous _ (continuous_crossoverFreeCholeskyCoordinateTransition T v k)

instance (T : ℝ) (v : ℕ→ℝ) (k : ℕ) : IsMarkovKernel (crossoverFreeCholeskyCoordinateKernel T v k) := by
  unfold crossoverFreeCholeskyCoordinateKernel
  infer_instance

theorem crossoverFreeCholeskyCoordinateKernel_semigroup {S T : ℝ} (hS : 0<S) (hT : 0<T)
    (v : ℕ→ℝ) (k : ℕ) :
    crossoverFreeCholeskyCoordinateKernel T v k ∘ₖ crossoverFreeCholeskyCoordinateKernel S v k=
      crossoverFreeCholeskyCoordinateKernel (S+T) v k := by
  let K := crossoverFreeCholeskyCoordinateKernel T v k
  let μ := (crossoverFreeCholeskyCoordinateLaw S v k:Measure Y[k])
  let ν := (crossoverFreeCholeskyCoordinateLaw T v k:Measure Y[k])
  let B (q : Y[k]×Y[k]) := crossoverCholeskyEndpointLeftTranslate k q.1 q.2
  have hB : Measurable B := (continuous_crossoverCholeskyEndpointLeftTranslate k).measurable
  have hSemi := congrArg (fun r : ProbabilityMeasure Y[k] ↦ (r:Measure Y[k]))
    (crossoverFreeCholeskyCoordinateLaw_semigroup hS hT v k)
  simp only [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod] at hSemi
  ext p s hs
  let A := crossoverCholeskyEndpointLeftTranslate k p
  let C (q : Y[k]×Y[k]) := crossoverCholeskyEndpointLeftTranslate k (A q.1) q.2
  have hA : Measurable A := measurable_crossoverCholeskyEndpointLeftTranslate k p
  have hC : Measurable C := hB.comp (hA.prodMap measurable_id)
  have hEq : C=A ∘ B := funext fun q ↦ crossoverCholeskyEndpointLeftTranslate_assoc k p q.1 q.2
  rw [Kernel.comp_apply]
  change ((μ.map A).bind K) s=((crossoverFreeCholeskyCoordinateLaw (S+T) v k:Measure Y[k]).map A) s
  rw [Measure.bind_map hA.aemeasurable K.measurable.aemeasurable,hSemi,Measure.map_map hA hB,← hEq]
  change (μ.bind (K ∘ A)) s=((μ.prod ν).map C) s
  rw [Measure.bind_apply hs (K.measurable.comp hA).aemeasurable,Measure.map_apply hC hs,
    Measure.prod_apply (hC hs)]
  apply lintegral_congr
  intro q
  have hPair : Measurable (Prod.mk q : Y[k] → Y[k] × Y[k]) :=
    measurable_const.prodMk measurable_id
  change (ν.map (C ∘ Prod.mk q)) s = _
  exact Measure.map_apply (hC.comp hPair) hs

end NHBandPoisson
