module

public import NHBandPoisson.MarkedPositiveDyadicIndependence
public import NHBandPoisson.MesoscopicBrownianBranchMarginals

/-! Two anchored continuous paths are independent if all paired
vectors of positive-time evaluations have the independent law. -/

@[expose] public noncomputable section

open Function MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace NHBandPoisson

local notation "Path" => C(unitInterval, ℝ)

set_option maxHeartbeats 10500000 in
theorem eq_prod_of_positive_branchEuclideanEval
    (R : ProbabilityMeasure (Path × Path)) (B : ProbabilityMeasure Path)
    (hFirst : R.map Prod.fst = B) (hSecond : R.map Prod.snd = B)
    (hZero₁ : ∀ᵐ p ∂(R : Measure (Path × Path)), p.1 0 = 0)
    (hZero₂ : ∀ᵐ p ∂(R : Measure (Path × Path)), p.2 0 = 0)
    (h : ∀ (d e : ℕ),
      let I := Fin (2^d) ⊕ Fin (2^e)
      let branch : I → Bool := Sum.elim (fun _ ↦ false) (fun _ ↦ true)
      let t : I → unitInterval := Sum.elim (fun i ↦ unitDyadicGrid d i.succ) (fun j ↦ unitDyadicGrid e j.succ)
      R.map (ringBranchEuclideanEval branch t) = (B.prod B).map (ringBranchEuclideanEval branch t)) :
    R = B.prod B := by
  let μ := (R : Measure (Path × Path))
  let ν := (B : Measure Path)
  have hFst : μ.map Prod.fst = ν := congrArg ProbabilityMeasure.toMeasure hFirst
  have hSnd : μ.map Prod.snd = ν := congrArg ProbabilityMeasure.toMeasure hSecond
  have hIndep : IndepFun Prod.fst Prod.snd μ := by
    apply IndepFun.symm
    apply indepFun_of_positive_unitDyadicEuclideanEval measurable_fst hZero₁
    intro d
    apply IndepFun.symm
    apply indepFun_of_positive_unitDyadicEuclideanEval measurable_snd hZero₂
    intro e
    let I := Fin (2^d) ⊕ Fin (2^e)
    let branch : I → Bool := Sum.elim (fun _ ↦ false) (fun _ ↦ true)
    let t₁ (i : Fin (2^d)) := unitDyadicGrid d i.succ
    let t₂ (i : Fin (2^e)) := unitDyadicGrid e i.succ
    let t : I → unitInterval := Sum.elim t₁ t₂
    let E₁ := ringPathEuclideanEval t₁
    let E₂ := ringPathEuclideanEval t₂
    let G := ringBranchEuclideanEval branch t
    let K (x : EuclideanSpace ℝ I) : EuclideanSpace ℝ (Fin (2^d)) × EuclideanSpace ℝ (Fin (2^e)) :=
      (WithLp.toLp 2 (fun i ↦ x (Sum.inl i)),WithLp.toLp 2 (fun i ↦ x (Sum.inr i)))
    have hK : Measurable K := by
      apply Continuous.measurable
      exact ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
        PiLp.continuous_apply 2 (fun _ : I ↦ ℝ) (Sum.inl i))).prodMk
        ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
          PiLp.continuous_apply 2 (fun _ : I ↦ ℝ) (Sum.inr i)))
    have hRead : K ∘ G = Prod.map E₁ E₂ := rfl
    have hEq := congrArg (fun P : ProbabilityMeasure (EuclideanSpace ℝ I) ↦ P.map K) (h d e)
    have hM := congrArg ProbabilityMeasure.toMeasure hEq
    change (μ.map G).map K = ((ν.prod ν).map G).map K at hM
    rw [Measure.map_map hK G.continuous.measurable,Measure.map_map hK G.continuous.measurable,hRead] at hM
    have hE₁ : Measurable E₁ := E₁.continuous.measurable
    have hE₂ : Measurable E₂ := E₂.continuous.measurable
    apply (indepFun_iff_map_prod_eq_prod_map_map (hE₁.comp measurable_fst).aemeasurable
      (hE₂.comp measurable_snd).aemeasurable).mpr
    change μ.map (Prod.map E₁ E₂) = (μ.map (E₁ ∘ Prod.fst)).prod (μ.map (E₂ ∘ Prod.snd))
    rw [hM,← Measure.map_map hE₁ measurable_fst,← Measure.map_map hE₂ measurable_snd,hFst,hSnd,
      Measure.map_prod_map _ _ hE₁ hE₂]
  have hP := hIndep.map_prod_eq_prod_map_map measurable_fst.aemeasurable measurable_snd.aemeasurable
  change μ.map id = (μ.map Prod.fst).prod (μ.map Prod.snd) at hP
  rw [Measure.map_id,hFst,hSnd] at hP
  exact ProbabilityMeasure.toMeasure_injective hP

end NHBandPoisson
