module

public import NHBandPoisson.CriticalRingLocalBrownianMarginals
public import NHBandPoisson.UnitDyadicPathLaw

/-! Independence of the mark and every positive dyadic evaluation
vector determines the joint law when the path is anchored at zero. -/

@[expose] public noncomputable section

open Function MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace NHBandPoisson

local notation "Path" => C(unitInterval, ℝ)

theorem indepFun_of_positive_unitDyadicEuclideanEval
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U : Ω → X} {V : Ω → Path} (hV : Measurable V)
    (hZero : ∀ᵐ p ∂μ, V p 0 = 0)
    (h : ∀ m : ℕ, IndepFun U
      (ringPathEuclideanEval (fun i : Fin (2^m) ↦ unitDyadicGrid m i.succ) ∘ V) μ) :
    IndepFun U V μ := by
  apply indepFun_of_unitDyadicPathEval hV
  intro m
  let E := ringPathEuclideanEval (fun i : Fin (2^m) ↦ unitDyadicGrid m i.succ)
  let J (x : EuclideanSpace ℝ (Fin (2^m))) (i : Fin (2^m+1)) : ℝ :=
    Fin.cases (motive := fun _ ↦ ℝ) 0 (fun j ↦ x j) i
  have hJ : Measurable J := Measurable.of_eval fun i ↦ by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact measurable_const
    · exact (PiLp.continuous_apply 2 (fun _ : Fin (2^m) ↦ ℝ) j).measurable
  have hJInd := (h m).comp measurable_id hJ
  change IndepFun U (J ∘ E ∘ V) μ at hJInd
  refine hJInd.congr Filter.EventuallyEq.rfl ?_
  filter_upwards [hZero] with p hp
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · change 0 = V p (unitDyadicGrid m 0)
    have h₀ : unitDyadicGrid m 0 = 0 := by apply Subtype.ext; simp
    rw [h₀,hp]
  · rfl

theorem eq_prod_of_marked_positive_unitDyadicEuclideanEval {X : Type*} [MeasurableSpace X]
    (R : ProbabilityMeasure (X × Path)) (Q : ProbabilityMeasure X) (B : ProbabilityMeasure Path)
    (hQ : R.map Prod.fst = Q) (hB : R.map Prod.snd = B)
    (hZero : ∀ᵐ p ∂(R : Measure (X × Path)), p.2 0 = 0)
    (h : ∀ m : ℕ,
      let E := ringPathEuclideanEval (fun i : Fin (2^m) ↦ unitDyadicGrid m i.succ)
      R.map (Prod.map id E) = Q.prod (B.map E)) :
    R = Q.prod B := by
  let μ := (R : Measure (X × Path))
  have hFst : μ.map Prod.fst = (Q : Measure X) := congrArg ProbabilityMeasure.toMeasure hQ
  have hSnd : μ.map Prod.snd = (B : Measure Path) := congrArg ProbabilityMeasure.toMeasure hB
  have hIndep : IndepFun Prod.fst Prod.snd μ := by
    apply indepFun_of_positive_unitDyadicEuclideanEval measurable_snd hZero
    intro m
    let E := ringPathEuclideanEval (fun i : Fin (2^m) ↦ unitDyadicGrid m i.succ)
    have hE : Measurable E := E.continuous.measurable
    apply (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      (hE.comp measurable_snd).aemeasurable).mpr
    change μ.map (Prod.map id E) = (μ.map Prod.fst).prod (μ.map (E ∘ Prod.snd))
    rw [hFst,← Measure.map_map hE measurable_snd,hSnd]
    exact congrArg ProbabilityMeasure.toMeasure (h m)
  have hProd := hIndep.map_prod_eq_prod_map_map measurable_fst.aemeasurable measurable_snd.aemeasurable
  change μ.map id = (μ.map Prod.fst).prod (μ.map Prod.snd) at hProd
  rw [Measure.map_id,hFst,hSnd] at hProd
  exact ProbabilityMeasure.toMeasure_injective hProd

end NHBandPoisson
