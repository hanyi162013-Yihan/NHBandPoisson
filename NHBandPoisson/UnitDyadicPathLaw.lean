module

public import NHBandPoisson.UnitDyadicGrid
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Independence.Basic

/-! The laws of all dyadic evaluation vectors determine a probability
law on continuous paths, since the grids are nested and dense. -/

@[expose] public noncomputable section

open Function Set MeasureTheory MeasurableSpace ProbabilityTheory TopologicalSpace
open scoped Topology

namespace NHBandPoisson

def unitDyadicEval {E : Type*} [TopologicalSpace E] (m : ℕ)
    (f : C(unitInterval,E)) (i : Fin (2^m+1)) : E :=
  f (unitDyadicGrid m i)

theorem continuous_unitDyadicEval {E : Type*} [TopologicalSpace E] (m : ℕ) :
    Continuous (unitDyadicEval (E:=E) m) :=
  continuous_pi fun i ↦ continuous_eval_const (unitDyadicGrid m i)

def unitDyadicPathEval (m : ℕ) (f : C(unitInterval, ℝ)) (i : Fin (2^m+1)) : ℝ :=
  f (unitDyadicGrid m i)

theorem continuous_unitDyadicPathEval (m : ℕ) : Continuous (unitDyadicPathEval m) :=
  continuous_unitDyadicEval m

def unitDyadicInclusion {m n : ℕ} (h : m ≤ n) (i : Fin (2^m+1)) : Fin (2^n+1) :=
  ⟨i.val*2^(n-m),Nat.lt_succ_of_le (calc
    _ ≤ 2^m*2^(n-m) := Nat.mul_le_mul_right _ (Nat.le_of_lt_succ i.isLt)
    _ = _ := by rw [← pow_add,Nat.add_sub_of_le h])⟩

theorem unitDyadicGrid_inclusion {m n : ℕ} (h : m ≤ n) (i : Fin (2^m+1)) :
    unitDyadicGrid n (unitDyadicInclusion h i) = unitDyadicGrid m i := by
  apply Subtype.ext
  have hN : (2:ℝ)^n = (2:ℝ)^m*(2:ℝ)^(n-m) := by rw [← pow_add,Nat.add_sub_of_le h]
  simp only [unitDyadicGrid_val,unitDyadicInclusion,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [hN]
  field_simp

section PathValue

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

private def unitDyadicCylinders : Set (Set C(unitInterval, E)) :=
  {U | ∃ (m : ℕ) (E : Set (Fin (2^m+1) → E)), MeasurableSet E ∧ U = unitDyadicEval m ⁻¹' E}

private theorem isPiSystem_unitDyadicCylinders : IsPiSystem (unitDyadicCylinders (E:=E)) := by
  intro U hU V hV _
  obtain ⟨m,A,hA,rfl⟩ := hU
  obtain ⟨n,B,hB,rfl⟩ := hV
  let k := max m n
  let F (x : Fin (2^k+1) → E) (i : Fin (2^m+1)) := x (unitDyadicInclusion (le_max_left m n) i)
  let G (x : Fin (2^k+1) → E) (i : Fin (2^n+1)) := x (unitDyadicInclusion (le_max_right m n) i)
  have hF : Measurable F := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  have hG : Measurable G := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  have heF (f) : F (unitDyadicEval k f) = unitDyadicEval m f := by
    funext i
    unfold F unitDyadicEval
    rw [unitDyadicGrid_inclusion]
  have heG (f) : G (unitDyadicEval k f) = unitDyadicEval n f := by
    funext i
    unfold G unitDyadicEval
    rw [unitDyadicGrid_inclusion]
  refine ⟨k,F ⁻¹' A ∩ G ⁻¹' B,(hA.preimage hF).inter (hB.preimage hG),?_⟩
  ext f
  simp only [mem_inter_iff,mem_preimage,heF,heG]

private theorem generateFrom_unitDyadicCylinders :
    MeasurableSpace.generateFrom (unitDyadicCylinders (E:=E)) = (inferInstance : MeasurableSpace C(unitInterval, E)) := by
  apply le_antisymm
  · apply generateFrom_le
    rintro _ ⟨m,A,hA,rfl⟩
    exact (continuous_unitDyadicEval m).measurable hA
  · rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
    apply iSup_le
    intro t
    have h : @Measurable _ _ (MeasurableSpace.generateFrom (unitDyadicCylinders (E:=E))) _ (fun f : C(unitInterval, E) ↦ f t) := by
      let _ : MeasurableSpace C(unitInterval, E) := MeasurableSpace.generateFrom (unitDyadicCylinders (E:=E))
      have hGrid (m : ℕ) : Measurable (unitDyadicEval m) := fun A hA ↦
        MeasurableSpace.measurableSet_generateFrom
          (show unitDyadicEval (E:=E) m ⁻¹' A ∈ unitDyadicCylinders from ⟨m,A,hA,rfl⟩)
      refine measurable_of_tendsto_metrizable (f:=fun m f ↦ f (unitDyadicLower m t))
        (fun m ↦ (measurable_pi_apply (unitDyadicIndex m t)).comp (hGrid m)) ?_
      exact tendsto_pi_nhds.mpr fun f ↦ f.continuous.continuousAt.tendsto.comp (tendsto_unitDyadicLower t)
    exact measurable_iff_comap_le.mp h

theorem probabilityMeasure_eq_of_unitDyadicEval {P Q : ProbabilityMeasure C(unitInterval, E)}
    (h : ∀ m : ℕ, P.map (unitDyadicEval m) = Q.map (unitDyadicEval m)) : P = Q := by
  apply ProbabilityMeasure.toMeasure_injective
  refine ext_of_generate_finite (unitDyadicCylinders (E:=E)) generateFrom_unitDyadicCylinders.symm
    isPiSystem_unitDyadicCylinders ?_ (by simp)
  rintro _ ⟨m,A,hA,rfl⟩
  have hm := congrArg (fun T : ProbabilityMeasure (Fin (2^m+1) → E) ↦ (T:Measure _) A) (h m)
  simpa only [ProbabilityMeasure.toMeasure_map,Measure.map_apply
    (continuous_unitDyadicEval m).measurable hA] using hm

end PathValue

theorem probabilityMeasure_eq_of_unitDyadicPathEval {P Q : ProbabilityMeasure C(unitInterval, ℝ)}
    (h : ∀ m : ℕ, P.map (unitDyadicPathEval m) = Q.map (unitDyadicPathEval m)) : P = Q :=
  probabilityMeasure_eq_of_unitDyadicEval h

theorem indepFun_of_unitDyadicPathEval {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {U : Ω → X} {V : Ω → C(unitInterval, ℝ)}
    (hV : Measurable V) (h : ∀ m : ℕ, IndepFun U (unitDyadicPathEval m ∘ V) μ) :
    IndepFun U V μ := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro A B hA hB
  let E := U ⁻¹' A
  have hMeasure : (μ.restrict E).map V = (μ E) • μ.map V := by
    refine ext_of_generate_finite (unitDyadicCylinders (E:=ℝ)) generateFrom_unitDyadicCylinders.symm
      isPiSystem_unitDyadicCylinders ?_ ?_
    · rintro _ ⟨m,S,hS,rfl⟩
      have hPre := hS.preimage (continuous_unitDyadicEval (E:=ℝ) m).measurable
      rw [Measure.map_apply hV hPre,Measure.restrict_apply (hPre.preimage hV),
        Measure.smul_apply,Measure.map_apply hV hPre,inter_comm]
      exact (h m).measure_inter_preimage_eq_mul A S hA hS
    · simp [Measure.map_apply hV MeasurableSet.univ]
  have hEq := congrArg (fun ν : Measure C(unitInterval, ℝ) ↦ ν B) hMeasure
  simp only [Measure.map_apply hV hB,Measure.restrict_apply (hB.preimage hV),Measure.smul_apply] at hEq
  rw [inter_comm] at hEq
  exact hEq

end NHBandPoisson
