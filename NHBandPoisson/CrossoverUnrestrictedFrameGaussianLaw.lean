module

public import NHBandPoisson.CrossoverUnrestrictedFrameComponents
public import NHBandPoisson.CrossoverCyclicGaussianScaling

/-! The unrestricted marginal of the rank coupling is a product of
independent cyclic Gaussian fields in orthonormal real coordinates. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory Set
open scoped ComplexOrder

namespace NHBandPoisson

local notation "K[" k "]" => GinibreHermitianComponent k
local notation "I[" k "]" => Fin k × Fin 2
local notation "E[" n "]" => EuclideanSpace ℝ (Fin (n + 1))
local notation "Z[" k "," n "]" => EuclideanSpace ℝ (((Fin n × Fin k) ⊕ Fin k) × Fin 2)
local notation "F[" k "," n "]" => Fin n → HermitianMatrixCoordinates k

set_option maxHeartbeats 7100000 in
theorem map_crossoverUnrestrictedFrameGaussianComponents_eq_pi
    {q δ W : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ) (hBulk : q ≤ 1 - δ) (hW : 0 < W)
    (n k : ℕ) :
    ((crossoverHierarchicalFrameCoupling n q W k).map Prod.snd).map crossoverFrameGaussianComponents =
      Measure.pi (fun _ : K[k] ↦ quadraticRingReferenceGaussian q W (n + 1)) := by
  let K := ginibreCyclicComplexRowCovariance n q W
  let hK := (ginibreCyclicComplexRowCovariance_bounds hq hδ hBulk hW n).1
  let ν := quadraticRingReferenceGaussian q W (n + 1)
  let _ : IsProbabilityMeasure ν := by unfold ν quadraticRingReferenceGaussian; infer_instance
  induction k with
  | zero =>
    have hEmpty : IsEmpty (FlagLowerEntry 0) := ⟨fun p ↦ Fin.elim0 p.1⟩
    let _ : IsEmpty (K[0]) := inferInstance
    let ρ := crossoverHierarchicalFrameCoupling n q W 0
    let _ : IsProbabilityMeasure ρ := isProbabilityMeasure_crossoverHierarchicalFrameCoupling n q W hK 0
    let _ : IsProbabilityMeasure (ρ.map Prod.snd) :=
      (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance
    let _ : IsProbabilityMeasure ((ρ.map Prod.snd).map crossoverFrameGaussianComponents) :=
      (Measure.isProbabilityMeasure_map_iff
        (measurable_crossoverFrameGaussianComponents 0 (n + 1)).aemeasurable).mpr inferInstance
    change (ρ.map Prod.snd).map crossoverFrameGaussianComponents = Measure.pi (fun _ : K[0] ↦ ν)
    ext s hs
    by_cases h : s.Nonempty
    · obtain ⟨x, hx⟩ := h
      have hAll : s = univ := eq_univ_of_forall fun y ↦ (Subsingleton.elim x y) ▸ hx
      simp [hAll]
    · rw [Set.not_nonempty_iff_eq_empty.mp h, measure_empty, measure_empty]
  | succ k ih =>
    let ρ := (crossoverHierarchicalFrameCoupling n q W k).map Prod.snd
    let η := gaussianProperComplex (ginibreFrameReindexedRowCovariance (k := k) K)
    let ν₂ := quadraticRingReferenceGaussian q (2 * W) (n + 1)
    let _ : IsProbabilityMeasure ν₂ := by unfold ν₂ quadraticRingReferenceGaussian; infer_instance
    let _ : IsProbabilityMeasure η := by unfold η gaussianProperComplex; infer_instance
    let _ : IsProbabilityMeasure (crossoverHierarchicalFrameCoupling n q W k) :=
      isProbabilityMeasure_crossoverHierarchicalFrameCoupling n q W hK k
    let _ : IsProbabilityMeasure ρ :=
      (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance
    let A (p : F[k,n+1] × (E[n] × Z[k,n])) :=
      ginibreFrameRankAssemble p.1 p.2.1.ofLp (crossoverUnrestrictedShear p.2.2)
    let C := crossoverFrameGaussianComponents (k := k) (L := n + 1)
    let T := crossoverFrameGaussianComponents (k := k + 1) (L := n + 1)
    let U (v : E[n]) (_ : Fin 1) := v
    let V (z : Z[k,n]) (b : I[k]) := Real.sqrt 2 • crossoverUnrestrictedShearComponents z b
    have hA : Measurable A := measurePreserving_ginibreFrameRankAssemble.measurable.comp
      (measurable_fst.prodMk (((PiLp.continuous_ofLp 2 _).measurable.comp measurable_snd.fst).prodMk
        ((measurable_crossoverUnrestrictedShear k n).comp measurable_snd.snd)))
    have hC : Measurable C := measurable_crossoverFrameGaussianComponents k _
    have hT : Measurable T := measurable_crossoverFrameGaussianComponents _ _
    have hU : Measurable U := Measurable.of_eval fun _ ↦ measurable_id
    have hV : Measurable V := (continuous_pi fun b ↦
      (euclideanCoordinateReadout (fun i ↦ ginibreFrameFullConditionedRowSiteIndex n k (i, b))).continuous.const_smul
        (Real.sqrt 2)).measurable
    have hDiag : ν.map U = Measure.pi (fun _ : Fin 1 ↦ ν) := by
      have h := (measurePreserving_piUnique (fun _ : Fin 1 ↦ ν)).symm.map_eq
      exact h
    have hShear : η.map V = Measure.pi (fun _ : I[k] ↦ ν) := by
      let s := Real.sqrt 2
      let R (z : I[k] → E[n]) (b : I[k]) := s • z b
      have hScalar : Measurable (fun v : E[n] ↦ s • v) := (continuous_const_smul s).measurable
      have hR : Measurable R := Measurable.of_eval fun b ↦ hScalar.comp (measurable_pi_apply b)
      have hVs : V = R ∘ crossoverUnrestrictedShearComponents := rfl
      have hScaled : ν₂.map (fun v : E[n] ↦ s • v) = ν := by
        have hes : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hsm := map_smul_quadraticRingReferenceGaussian hq hδ hBulk hW
          (show s ≠ 0 from (Real.sqrt_pos.mpr (by norm_num)).ne') (n + 1)
        rwa [hes] at hsm
      rw [hVs, ← Measure.map_map hR (continuous_crossoverUnrestrictedShearComponents k n).measurable,
        show η.map crossoverUnrestrictedShearComponents = Measure.pi (fun _ : I[k] ↦ ν₂)
          from map_crossoverUnrestrictedShearComponents_eq_pi hq hδ hBulk hW k n]
      let _ (b : I[k]) : IsProbabilityMeasure (ν₂.map (fun v : E[n] ↦ s • v)) := by
        rw [hScaled]
        infer_instance
      rw [show (Measure.pi (fun _ : I[k] ↦ ν₂)).map R =
        Measure.pi (fun _ : I[k] ↦ ν₂.map (fun v : E[n] ↦ s • v)) from
          Measure.pi_map_pi (fun _ ↦ hScalar.aemeasurable)]
      simp only [hScaled]
    let e := crossoverFrameComponentSplit k
    let P₁ := MeasurableEquiv.piCongrLeft
      (fun _ : K[k] ⊕ (Fin 1 ⊕ I[k]) ↦ E[n]) e
    let P₂ := MeasurableEquiv.sumPiEquivProdPi (fun _ : K[k] ⊕ (Fin 1 ⊕ I[k]) ↦ E[n])
    let P₃ := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 1 ⊕ I[k] ↦ E[n])
    let P := (P₁.trans P₂).trans ((MeasurableEquiv.refl (K[k] → E[n])).prodCongr P₃)
    have hPack : MeasurePreserving P (Measure.pi (fun _ : K[k+1] ↦ ν))
        ((Measure.pi (fun _ : K[k] ↦ ν)).prod
          ((Measure.pi (fun _ : Fin 1 ↦ ν)).prod (Measure.pi (fun _ : I[k] ↦ ν)))) := by
      exact ((MeasurePreserving.id _).prod (measurePreserving_sumPiEquivProdPi (fun _ ↦ ν))).comp
        ((measurePreserving_sumPiEquivProdPi (fun _ ↦ ν)).comp
          (measurePreserving_piCongrLeft (fun _ ↦ ν) e))
    have hAssemble : T ∘ A = P.symm ∘ Prod.map C (Prod.map U V) := by
      funext p j
      exact crossoverFrameGaussianComponents_unrestricted_assemble p.1 p.2.1 p.2.2 j
    rw [map_snd_crossoverHierarchicalFrameCoupling_succ n q W hK k]
    change ((ρ.prod (ν.prod η)).map A).map T = _
    rw [Measure.map_map hT hA, hAssemble,
      ← Measure.map_map P.symm.measurable (hC.prodMap (hU.prodMap hV)),
      ← Measure.map_prod_map ρ (ν.prod η) hC (hU.prodMap hV),
      ← Measure.map_prod_map ν η hU hV, hDiag, hShear]
    change ((ρ.map C).prod _).map P.symm = _
    rw [show ρ.map C = Measure.pi (fun _ : K[k] ↦ ν) from ih]
    exact hPack.symm.map_eq

end NHBandPoisson
