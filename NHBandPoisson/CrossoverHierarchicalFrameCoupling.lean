module

public import NHBandPoisson.CrossoverConditionedShearCoupling
public import NHBandPoisson.CrossoverConditionedDiagonalCoupling
public import NHBandPoisson.GinibreFrameHierarchicalLaw

/-! Sharing unrestricted Gaussian drivers at each rank constructs a
coupling of the hierarchical positive reference and the cyclic Gaussian
increments before conditioning. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder ENNReal

namespace NHBandPoisson

local notation "F[" k "," n "]" => Fin n → HermitianMatrixCoordinates k
local notation "E[" n "]" => EuclideanSpace ℝ (Fin (n + 1))
local notation "D[" k "," n "]" => EuclideanSpace ℝ (((Fin n × Fin k) ⊕ Fin k) × Fin 2)
local notation "U[" k "," n "]" => F[k,n] × F[k,n+1]

def crossoverUnrestrictedShear {k n : ℕ} (z : D[k,n]) (i : Fin (n + 1)) (b : Fin k) : ℂ :=
  let e := ginibreFrameFullConditionedRowSiteIndex n k
  ⟨z (e (i, (b, 0))), z (e (i, (b, 1)))⟩

theorem measurable_crossoverUnrestrictedShear (k n : ℕ) :
    Measurable (crossoverUnrestrictedShear (k := k) (n := n)) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro b
  let e := ginibreFrameFullConditionedRowSiteIndex n k
  have h (d : Fin 2) : Measurable (fun z : D[k,n] ↦ z (e (i, (b, d)))) :=
    (PiLp.proj 2 _ _ : D[k,n] →L[ℝ] ℝ).continuous.measurable
  exact Complex.equivRealProdCLM.symm.continuous.measurable.comp ((h 0).prodMk (h 1))

def crossoverHierarchicalFrameCoupledStep {k n : ℕ}
    (K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (p : U[k,n] × (E[n] × D[k,n])) : U[k+1,n] :=
  let a := crossoverCoupledFreeDiagonal p.2.1
  let w := ginibreFrameCoupledFreeRow K ((a, p.1.1), p.2.2)
  (ginibreFrameRankAssemble p.1.1 a w, ginibreFrameRankAssemble p.1.2 p.2.1.ofLp
    (crossoverUnrestrictedShear p.2.2))

theorem measurable_crossoverHierarchicalFrameCoupledStep {k n : ℕ}
    (K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    Measurable (crossoverHierarchicalFrameCoupledStep (k := k) K) := by
  let P := U[k,n] × (E[n] × D[k,n])
  have ha : Measurable (fun p : P ↦ crossoverCoupledFreeDiagonal p.2.1) :=
    (measurable_crossoverCoupledFreeDiagonal n).comp measurable_snd.fst
  have hw : Measurable (fun p : P ↦ ginibreFrameCoupledFreeRow K
      ((crossoverCoupledFreeDiagonal p.2.1, p.1.1), p.2.2)) :=
    (measurable_ginibreFrameCoupledFreeRow K).comp
      ((ha.prodMk measurable_fst.fst).prodMk measurable_snd.snd)
  have hDiag : Measurable (fun p : P ↦ p.2.1.ofLp) :=
    (PiLp.continuous_ofLp 2 _).measurable.comp measurable_snd.fst
  have hShear : Measurable (fun p : P ↦ crossoverUnrestrictedShear p.2.2) :=
    (measurable_crossoverUnrestrictedShear k n).comp measurable_snd.snd
  exact (measurePreserving_ginibreFrameRankAssemble.measurable.comp
    (measurable_fst.fst.prodMk (ha.prodMk hw))).prodMk
    (measurePreserving_ginibreFrameRankAssemble.measurable.comp
      (measurable_fst.snd.prodMk (hDiag.prodMk hShear)))

def crossoverHierarchicalFrameCoupling (n : ℕ) (q W : ℝ) :
    (k : ℕ) → Measure U[k,n]
  | 0 => (volume : Measure F[0,n]).map (fun x ↦ (x, 0))
  | k + 1 =>
    let K := ginibreCyclicComplexRowCovariance n q W
    ((crossoverHierarchicalFrameCoupling n q W k).prod
      ((quadraticRingReferenceGaussian q W (n + 1)).prod
        (gaussianProperComplex (ginibreFrameReindexedRowCovariance (k := k) K)))).map
      (crossoverHierarchicalFrameCoupledStep K)


theorem isProbabilityMeasure_crossoverHierarchicalFrameCoupling (n : ℕ) (q W : ℝ)
    (hK : (ginibreCyclicComplexRowCovariance n q W).PosDef) (k : ℕ) :
    IsProbabilityMeasure (crossoverHierarchicalFrameCoupling n q W k) := by
  induction k with
  | zero =>
    let _ : IsProbabilityMeasure (volume : Measure F[0,n]) :=
      isProbabilityMeasure_ginibreFrameHierarchicalLaw q W hK 0
    have h : Measurable (fun x : F[0,n] ↦ (x, (0 : F[0,n+1]))) :=
      measurable_id.prodMk measurable_const
    exact (Measure.isProbabilityMeasure_map_iff h.aemeasurable).mpr inferInstance
  | succ k ih =>
    let _ := ih
    let _ : IsProbabilityMeasure (quadraticRingReferenceGaussian q W (n + 1)) := by
      unfold quadraticRingReferenceGaussian
      infer_instance
    let _ : IsProbabilityMeasure (gaussianProperComplex
        (ginibreFrameReindexedRowCovariance (k := k) (ginibreCyclicComplexRowCovariance n q W))) := by
      unfold gaussianProperComplex
      infer_instance
    rw [crossoverHierarchicalFrameCoupling]
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_crossoverHierarchicalFrameCoupledStep _).aemeasurable).mpr inferInstance

set_option maxHeartbeats 2300000 in
theorem map_fst_crossoverHierarchicalFrameCoupling (n : ℕ) (q W : ℝ)
    (hK : (ginibreCyclicComplexRowCovariance n q W).PosDef) (k : ℕ) :
    (crossoverHierarchicalFrameCoupling n q W k).map Prod.fst =
      ginibreFrameHierarchicalLaw n q W hK k := by
  induction k with
  | zero =>
    have h : Measurable (fun x : F[0,n] ↦ (x, (0 : F[0,n+1]))) :=
      measurable_id.prodMk measurable_const
    rw [crossoverHierarchicalFrameCoupling, ginibreFrameHierarchicalLaw, Measure.map_map measurable_fst h]
    exact Measure.map_id
  | succ k ih =>
    let K := ginibreCyclicComplexRowCovariance n q W
    let ν := quadraticRingReferenceGaussian q W (n + 1)
    let η := gaussianProperComplex (ginibreFrameReindexedRowCovariance (k := k) K)
    let ρ := crossoverHierarchicalFrameCoupling n q W k
    let step := crossoverHierarchicalFrameCoupledStep (k := k) K
    let _ : IsProbabilityMeasure ρ := isProbabilityMeasure_crossoverHierarchicalFrameCoupling n q W hK k
    let _ : IsProbabilityMeasure ν := by unfold ν quadraticRingReferenceGaussian; infer_instance
    let _ : IsProbabilityMeasure η := by unfold η gaussianProperComplex; infer_instance
    rw [crossoverHierarchicalFrameCoupling, Measure.map_map measurable_fst
      (measurable_crossoverHierarchicalFrameCoupledStep K)]
    apply Measure.ext_of_lintegral
    intro f hf
    let G (p : U[k,n] × (E[n] × D[k,n])) := f (step p).1
    have hG : Measurable G := hf.comp
      (measurable_fst.comp (measurable_crossoverHierarchicalFrameCoupledStep K))
    change (∫⁻ y, f y ∂(ρ.prod (ν.prod η)).map (Prod.fst ∘ step)) = _
    rw [lintegral_map hf (measurable_fst.comp (measurable_crossoverHierarchicalFrameCoupledStep K))]
    change (∫⁻ p, G p ∂ρ.prod (ν.prod η)) = _
    rw [lintegral_prod _ hG.aemeasurable, lintegral_ginibreFrameHierarchicalLaw_succ q W hK hf]
    let H (x : F[k,n]) (a : Fin n → ℝ) := ∫⁻ w, f (ginibreFrameRankAssemble x a w)
      ∂ginibreFrameConditionedRowKernel K hK (a, x)
    have hH : Measurable (Function.uncurry H) := by
      let κ := ginibreFrameHierarchicalRowKernel (k := k) (n := n) q W hK
      have hg := hf.comp (measurable_ginibreFrameHierarchicalAssemble (k := k) (n := n))
      exact hg.lintegral_kernel_prod_right' (κ := κ)
    have hEq (p : U[k,n]) : (∫⁻ d, G (p, d) ∂ν.prod η) =
        ∫⁻ a, H p.1 a ∂ginibreScalarTangentFreeLaw n q W := by
      have hG' : Measurable (fun d : E[n] × D[k,n] ↦ G (p, d)) :=
        hG.comp (measurable_const.prodMk measurable_id)
      rw [lintegral_prod _ hG'.aemeasurable]
      have hRow (v : E[n]) : (∫⁻ z, G (p, (v, z)) ∂η) = H p.1 (crossoverCoupledFreeDiagonal v) := by
        let a := crossoverCoupledFreeDiagonal v
        let r := fun z : D[k,n] ↦ ginibreFrameCoupledFreeRow K ((a, p.1), z)
        let g := fun w : Fin n → Fin k → ℂ ↦ f (ginibreFrameRankAssemble p.1 a w)
        have hg : Measurable g := hf.comp
          (measurePreserving_ginibreFrameRankAssemble.measurable.comp
            (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
        have hr : Measurable r := (measurable_ginibreFrameCoupledFreeRow K).comp
          (measurable_const.prodMk measurable_id)
        change (∫⁻ z, g (r z) ∂η) = _
        rw [← lintegral_map hg hr, map_ginibreFrameCoupledFreeRow K hK a p.1]
      have hp : Measurable (fun a : Fin n → ℝ ↦ (p.1, a)) :=
        measurable_const.prodMk measurable_id
      have hHp : Measurable (H p.1) := by
        change Measurable ((Function.uncurry H) ∘ (fun a : Fin n → ℝ ↦ (p.1, a)))
        exact hH.comp hp
      let T := crossoverCoupledFreeDiagonal (n := n)
      calc
        _ = ∫⁻ v, H p.1 (T v) ∂ν := lintegral_congr hRow
        _ = ∫⁻ a, H p.1 a ∂ν.map T :=
          (lintegral_map (μ := ν) hHp (measurable_crossoverCoupledFreeDiagonal n)).symm
        _ = _ := congrArg (fun μ : Measure (Fin n → ℝ) ↦ ∫⁻ a, H p.1 a ∂μ)
          (map_crossoverCoupledFreeDiagonal_eq_freeLaw n q W)
    let νc := ginibreScalarTangentFreeLaw n q W
    let J (x : F[k,n]) := ∫⁻ a, H x a ∂νc
    have hJ : Measurable J := by
      change Measurable (fun x : F[k,n] ↦ ∫⁻ a, Function.uncurry H (x, a) ∂νc)
      exact hH.lintegral_prod_right' (ν := νc)
    calc
      _ = ∫⁻ p, J p.1 ∂ρ := lintegral_congr hEq
      _ = ∫⁻ x, J x ∂ρ.map Prod.fst := (lintegral_map hJ measurable_fst).symm
      _ = _ := congrArg (fun μ : Measure F[k,n] ↦ ∫⁻ x, J x ∂μ) ih


theorem map_snd_crossoverHierarchicalFrameCoupling_succ (n : ℕ) (q W : ℝ)
    (hK : (ginibreCyclicComplexRowCovariance n q W).PosDef) (k : ℕ) :
    let K := ginibreCyclicComplexRowCovariance n q W
    let μ := (crossoverHierarchicalFrameCoupling n q W k).map Prod.snd
    let ν := quadraticRingReferenceGaussian q W (n + 1)
    let η := gaussianProperComplex (ginibreFrameReindexedRowCovariance (k := k) K)
    (crossoverHierarchicalFrameCoupling n q W (k + 1)).map Prod.snd =
      (μ.prod (ν.prod η)).map (fun p : F[k,n+1] × (E[n] × D[k,n]) ↦
        ginibreFrameRankAssemble p.1 p.2.1.ofLp (crossoverUnrestrictedShear p.2.2)) := by
  intro K μ ν η
  let ρ := crossoverHierarchicalFrameCoupling n q W k
  let step := crossoverHierarchicalFrameCoupledStep (k := k) K
  let assemble (p : F[k,n+1] × (E[n] × D[k,n])) :=
    ginibreFrameRankAssemble p.1 p.2.1.ofLp (crossoverUnrestrictedShear p.2.2)
  let _ : IsProbabilityMeasure ρ := isProbabilityMeasure_crossoverHierarchicalFrameCoupling n q W hK k
  let _ : IsProbabilityMeasure ν := by unfold ν quadraticRingReferenceGaussian; infer_instance
  let _ : IsProbabilityMeasure η := by unfold η gaussianProperComplex; infer_instance
  let _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr
      (inferInstanceAs (IsProbabilityMeasure ρ))
  have hA : Measurable assemble := measurePreserving_ginibreFrameRankAssemble.measurable.comp
    (measurable_fst.prodMk
      (((PiLp.continuous_ofLp 2 _).measurable.comp measurable_snd.fst).prodMk
        ((measurable_crossoverUnrestrictedShear k n).comp measurable_snd.snd)))
  have hMap : Measurable (Prod.map (Prod.snd : U[k,n] → F[k,n+1]) (id : E[n] × D[k,n] → E[n] × D[k,n])) :=
    measurable_snd.prodMap measurable_id
  rw [crossoverHierarchicalFrameCoupling,
    Measure.map_map measurable_snd (measurable_crossoverHierarchicalFrameCoupledStep K)]
  change (ρ.prod (ν.prod η)).map (assemble ∘ Prod.map Prod.snd id) = _
  rw [← Measure.map_map hA hMap, ← Measure.map_prod_map _ _ measurable_snd measurable_id,
    Measure.map_id]

end NHBandPoisson
