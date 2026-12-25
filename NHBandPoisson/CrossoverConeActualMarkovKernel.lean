module

public import NHBandPoisson.CrossoverConeEndpointChartRange
public import NHBandPoisson.CrossoverConeActualMatrixGenerator
public import NHBandPoisson.CrossoverConeGramGeneratorUnitary
public import Mathlib.Probability.Kernel.Composition.CompMap

/-! Cholesky coordinates transport the exact convolution semigroup
to a Markov transition on the positive Hermitian cone. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder Matrix.Norms.Elementwise ProbabilityTheory Topology

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "Y[" k "]" => crossoverCholeskyEndpointSpace k

abbrev CrossoverPositiveCone (k : ℕ) := {A : M[k] // A.PosDef}

local notation "P[" k "]" => CrossoverPositiveCone k

def crossoverPositiveConeChartMap (k : ℕ) : Y[k] → M[k+1] :=
  crossoverConeFromCholeskyTerminalState (k+1) ∘ crossoverCholeskyStateFromEndpoints k

theorem range_crossoverPositiveConeChartMap (k : ℕ) :
    Set.range (crossoverPositiveConeChartMap k) = {A | A.PosDef} := by
  ext A
  constructor
  · rintro ⟨p,rfl⟩
    change (crossoverConeFromCholeskyTerminalState (k+1) (crossoverCholeskyStateFromEndpoints k p)).PosDef
    exact posDef_crossoverCholeskyConeReadout _ _ _
  · exact exists_crossoverConeFromCholeskyEndpoints_of_posDef A

def crossoverPositiveConeCholeskyChart (k : ℕ) : Y[k] ≃ᵐ P[k+1] :=
  let F := crossoverPositiveConeChartMap k
  let hF : MeasurableEmbedding F := measurableEmbedding_crossoverConeFromCholeskyEndpoints k
  let hR := range_crossoverPositiveConeChartMap k
  let D : Set.range F ≃ᵐ P[k+1] :=
    { toFun := fun ⟨p,hp⟩ ↦ ⟨p,by
        rw [hR] at hp
        exact hp⟩
      invFun := fun ⟨p,hp⟩ ↦ ⟨p,by
        rw [hR]
        exact hp⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      measurable_toFun := measurable_subtype_coe.subtype_mk
      measurable_invFun := measurable_subtype_coe.subtype_mk }
  hF.equivRange.trans D

theorem crossoverPositiveConeCholeskyChart_val (k : ℕ) (p : Y[k]) :
    let A := (crossoverCholeskyStateFromEndpoints k p).2
    (crossoverPositiveConeCholeskyChart k p).val = A*Aᴴ := by
  intro A
  unfold crossoverPositiveConeCholeskyChart
  rw [MeasurableEquiv.trans_apply]
  change ((measurableEmbedding_crossoverConeFromCholeskyEndpoints k).equivRange p).val = _
  rw [MeasurableEmbedding.equivRange_apply]
  change crossoverConeFromCholeskyTerminalState (k+1) (crossoverCholeskyStateFromEndpoints k p) = _
  exact crossoverConeFromCholeskyStateFromEndpoints_eq_gram k p

def crossoverPositiveConeCholeskyFactor (k : ℕ) (P : P[k+1]) : M[k+1] :=
  (crossoverCholeskyStateFromEndpoints k ((crossoverPositiveConeCholeskyChart k).symm P)).2

theorem crossoverPositiveConeCholeskyFactor_gram (k : ℕ) (P : P[k+1]) :
    let A := crossoverPositiveConeCholeskyFactor k P
    A*Aᴴ = P.val := by
  have h := crossoverPositiveConeCholeskyChart_val k ((crossoverPositiveConeCholeskyChart k).symm P)
  rw [MeasurableEquiv.apply_symm_apply] at h
  exact h.symm

def crossoverFreeWeylConeKernel (T : ℝ) (k : ℕ) : Kernel P[k+1] P[k+1] :=
  let e := crossoverPositiveConeCholeskyChart k
  let v (i : ℕ) := ((k:ℝ)-2*i)/4
  Kernel.deterministic e e.measurable ∘ₖ
    (crossoverFreeCholeskyCoordinateKernel T v k ∘ₖ Kernel.deterministic e.symm e.symm.measurable)

instance (T : ℝ) (k : ℕ) : IsMarkovKernel (crossoverFreeWeylConeKernel T k) := by
  unfold crossoverFreeWeylConeKernel
  infer_instance

theorem crossoverFreeWeylConeKernel_semigroup {S T : ℝ} (hS : 0 < S) (hT : 0 < T) (k : ℕ) :
    crossoverFreeWeylConeKernel T k ∘ₖ crossoverFreeWeylConeKernel S k =
      crossoverFreeWeylConeKernel (S+T) k := by
  let e := crossoverPositiveConeCholeskyChart k
  let C := Kernel.deterministic e e.measurable
  let D := Kernel.deterministic e.symm e.symm.measurable
  let v (i : ℕ) := ((k:ℝ)-2*i)/4
  let K (t : ℝ) := crossoverFreeCholeskyCoordinateKernel t v k
  have hInv : D ∘ₖ C = Kernel.id := by
    unfold C D
    rw [Kernel.deterministic_comp_deterministic]
    have h : (e.symm : P[k+1] → Y[k]) ∘ (e : Y[k] → P[k+1]) = id := funext e.symm_apply_apply
    unfold Kernel.id
    congr 1
  change (C ∘ₖ (K T ∘ₖ D)) ∘ₖ (C ∘ₖ (K S ∘ₖ D)) = C ∘ₖ (K (S+T) ∘ₖ D)
  calc
    _ = C ∘ₖ (K T ∘ₖ ((D ∘ₖ C) ∘ₖ (K S ∘ₖ D))) := by simp only [Kernel.comp_assoc]
    _ = C ∘ₖ ((K T ∘ₖ K S) ∘ₖ D) := by rw [hInv,Kernel.id_comp,← Kernel.comp_assoc (K T) (K S) D]
    _ = _ := by rw [crossoverFreeCholeskyCoordinateKernel_semigroup hS hT v k]

theorem map_val_crossoverFreeWeylConeKernel {T : ℝ} (hT : 0 < T) (k : ℕ) (P : P[k+1]) :
    let A := crossoverPositiveConeCholeskyFactor k P
    (crossoverFreeWeylConeKernel T k P).map Subtype.val =
      (crossoverFreeWeylConeTerminalLaw hT k : Measure M[k+1]).map (crossoverConeFactorCongruence A) := by
  intro A
  let e := crossoverPositiveConeCholeskyChart k
  let p := e.symm P
  let v (i : ℕ) := ((k:ℝ)-2*i)/4
  let μ := (crossoverFreeCholeskyCoordinateLaw T v k : Measure Y[k])
  let K := crossoverFreeCholeskyCoordinateKernel T v k
  let F (p : Y[k]) := (crossoverCholeskyStateFromEndpoints k p).2
  let G (B : M[k+1]) := B*Bᴴ
  let H := crossoverConeFactorCongruence A
  let L := crossoverCholeskyEndpointLeftTranslate k p
  have hF : Measurable F := (continuous_crossoverCholeskyStateFromEndpoints k).snd.measurable
  have hG : Measurable G := (continuous_id.matrix_mul continuous_id.matrix_conjTranspose).measurable
  have hH : Measurable H := by
    apply Measurable.of_eval_matrix
    intro i j
    exact (H.continuous.matrix_elem i j).measurable
  have hL : Measurable L := measurable_crossoverCholeskyEndpointLeftTranslate k p
  unfold crossoverFreeWeylConeKernel
  change ((Kernel.deterministic e e.measurable ∘ₖ (K ∘ₖ Kernel.deterministic e.symm e.symm.measurable)) P).map _ = _
  rw [Kernel.deterministic_comp_eq_map,Kernel.comp_deterministic_eq_comap,
    Kernel.map_apply _ e.measurable,Kernel.comap_apply]
  have hK : K p = μ.map L := by
    change (crossoverFreeCholeskyCoordinateTransition T v k p : Measure Y[k]) = _
    rw [crossoverFreeCholeskyCoordinateTransition,ProbabilityMeasure.toMeasure_map]
  change ((K p).map e).map Subtype.val = _
  rw [hK,Measure.map_map measurable_subtype_coe e.measurable,
    Measure.map_map (measurable_subtype_coe.comp e.measurable) hL]
  have hμ : μ.map F = (crossoverFreeCholeskyTerminalLaw hT v k : Measure M[k+1]) := by
    exact congrArg (fun r : ProbabilityMeasure M[k+1] ↦ (r : Measure M[k+1]))
      (crossoverFreeCholeskyCoordinateLaw_map_matrix hT v k)
  rw [crossoverFreeWeylConeTerminalLaw_eq_gram_map,ProbabilityMeasure.toMeasure_map]
  change μ.map _ = (((crossoverFreeCholeskyTerminalLaw hT v k : Measure M[k+1]).map G).map H)
  rw [← hμ,Measure.map_map hG hF,Measure.map_map hH (hG.comp hF)]
  congr 1
  funext q
  change (e (L q)).val = H (G (F q))
  rw [crossoverPositiveConeCholeskyChart_val,crossoverCholeskyEndpointLeftTranslate_matrix]
  change (A * F q)*(A * F q)ᴴ = (A*(F q*(F q)ᴴ))*Aᴴ
  simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]

theorem tendsto_crossoverFreeWeylConeKernel_generator (k : ℕ) (P : P[k+1]) (g : M[k+1] → ℝ)
    (hg : ContDiff ℝ 3 g) {C : ℝ} (hC : ∀ y, ‖g y‖ ≤ C) :
    Tendsto (fun T : ℝ ↦ ((∫ Q : P[k+1], g Q.val ∂crossoverFreeWeylConeKernel T k P) - g P.val)/T)
      (𝓝[>] (0:ℝ)) (𝓝 (crossoverConeMatrixGeneratorAtFactor (crossoverPositiveConeCholeskyFactor k P) g)) := by
  let A := crossoverPositiveConeCholeskyFactor k P
  have hGram : A*Aᴴ = P.val := crossoverPositiveConeCholeskyFactor_gram k P
  have h := tendsto_crossoverFreeWeylConeTerminalLaw_matrix_generator k A g hg hC
  change Tendsto _ _ (𝓝 (crossoverConeMatrixGeneratorAtFactor A g)) at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with T hT
  have hT₀ : 0 < T := hT
  rw [dite_eq_left hT₀,hGram]
  have hgM : Measurable g := by
    let g₀ (x : Fin (k+1) → Fin (k+1) → ℂ) := g x
    change Measurable g₀
    have hg₀ : Continuous g₀ := hg.continuous
    exact hg₀.measurable
  have hA : Measurable (crossoverConeFactorCongruence A) := by
    apply Measurable.of_eval_matrix
    intro i j
    exact ((crossoverConeFactorCongruence A).continuous.matrix_elem i j).measurable
  have hEq := congrArg (fun μ : Measure M[k+1] ↦ ∫ y, g y ∂μ)
    (map_val_crossoverFreeWeylConeKernel hT₀ k P)
  rw [integral_map measurable_subtype_coe.aemeasurable hgM.aestronglyMeasurable,
    integral_map hA.aemeasurable hgM.aestronglyMeasurable] at hEq
  rw [hEq]

end NHBandPoisson
