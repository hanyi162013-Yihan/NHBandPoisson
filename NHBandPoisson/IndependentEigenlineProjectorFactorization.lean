module

public import NHBandPoisson.IndependentEigenlineProjectorLaw

/-! The independent projector array law factors over entire selected
lines, with one Gaussian sequence per line. -/

@[expose] public section

noncomputable section

open Function MeasureTheory ProbabilityTheory
open scoped ComplexConjugate

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {I : Type*} [Fintype I]

theorem map_independentCircularGaussianRowsLaw_flip :
    (independentCircularGaussianRowsLaw I).map (fun z j r ↦ z r j) =
      Measure.pi (fun _ : I ↦ Measure.infinitePi (fun _ : ℕ ↦ circularGaussian (1 / 2))) := by
  let μ := circularGaussian (1 / 2)
  let ν := Measure.infinitePi (fun _ : ℕ × I ↦ μ)
  let κ := Measure.infinitePi (fun _ : I × ℕ ↦ μ)
  let C := MeasurableEquiv.curry ℕ I ℂ
  let D := MeasurableEquiv.curry I ℕ ℂ
  let S (z : ℕ × I → ℂ) (p : I × ℕ) := z p.swap
  let T (z : ℕ → I → ℂ) (j : I) (r : ℕ) := z r j
  have hS : Measurable S := measurable_pi_iff.mpr fun p ↦ measurable_pi_apply p.swap
  have hT : Measurable T := measurable_pi_iff.mpr fun j ↦
    measurable_pi_iff.mpr fun r ↦ (measurable_pi_apply j).comp (measurable_pi_apply r)
  have hC : ν.map C = independentCircularGaussianRowsLaw I := by
    simpa only [ν, C, μ, independentCircularGaussianRowsLaw, Measure.infinitePi_eq_pi]
      using (Measure.infinitePi_map_curry (ι := ℕ) (κ := I) (X := ℂ) (μ := fun _ _ ↦ circularGaussian (1 / 2)))
  have hD : κ.map D = Measure.pi (fun _ : I ↦ Measure.infinitePi (fun _ : ℕ ↦ circularGaussian (1 / 2))) := by
    simpa only [κ, D, μ, Measure.infinitePi_eq_pi]
      using (Measure.infinitePi_map_curry (ι := I) (κ := ℕ) (X := ℂ) (μ := fun _ _ ↦ circularGaussian (1 / 2)))
  have hSwap : ν.map S = κ := Measure.map_infinitePi_infinitePi_of_inj Prod.swap_injective
  change (independentCircularGaussianRowsLaw I).map T = _
  rw [← hC, Measure.map_map hT C.measurable, show T ∘ C = D ∘ S from rfl,
    ← Measure.map_map D.measurable hS, hSwap, hD]

def gaussianSingleLineProjectorLaw : Measure (ℕ × ℕ → ℂ) :=
  (Measure.infinitePi (fun _ : ℕ ↦ circularGaussian (1 / 2))).map
    (fun z p ↦ z p.1 * conj (z p.2))

theorem measurable_gaussianSingleLineProjectorReadout :
    Measurable (fun (z : ℕ → ℂ) (p : ℕ × ℕ) ↦ z p.1 * conj (z p.2)) :=
  measurable_pi_iff.mpr fun p ↦ (measurable_pi_apply p.1).mul
    (Complex.continuous_conj.measurable.comp (measurable_pi_apply p.2))

instance isProbabilityMeasure_gaussianSingleLineProjectorLaw :
    IsProbabilityMeasure gaussianSingleLineProjectorLaw :=
  (Measure.isProbabilityMeasure_map_iff measurable_gaussianSingleLineProjectorReadout.aemeasurable).mpr inferInstance

set_option maxHeartbeats 5800000 in
theorem map_independentEigenlineProjectorRowsWithGeometryLaw_flip [DecidableEq I]
    {X : Type*} [MeasurableSpace X] (Q : ProbabilityMeasure X) :
    (independentEigenlineProjectorRowsWithGeometryLaw (I := I) Q : Measure (X × (ℕ × ℕ → I → ℂ))).map
      (fun p ↦ (p.1, fun j rs ↦ p.2 rs j)) =
      (Q : Measure X).prod (Measure.pi (fun _ : I ↦ gaussianSingleLineProjectorLaw)) := by
  let μ := independentCircularGaussianRowsLaw I
  let T : (ℕ → I → ℂ) → (ℕ × ℕ → I → ℂ) := complexProjectionRowProjectors
  let U (p : ℕ × ℕ → I → ℂ) (j : I) (rs : ℕ × ℕ) := p rs j
  let S (z : ℕ → I → ℂ) (j : I) (r : ℕ) := z r j
  let R (v : ℕ → ℂ) (p : ℕ × ℕ) := v p.1 * conj (v p.2)
  have hT : Measurable T := continuous_complexProjectionRowProjectors.measurable
  let : IsProbabilityMeasure (μ.map T) :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr isProbabilityMeasure_independentCircularGaussianRowsLaw
  have hU : Measurable U := measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun rs ↦
    (measurable_pi_apply j).comp (measurable_pi_apply rs)
  have hS : Measurable S := measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun r ↦
    (measurable_pi_apply j).comp (measurable_pi_apply r)
  have hR : Measurable R := measurable_gaussianSingleLineProjectorReadout
  have hM : Measurable (fun w : I → ℕ → ℂ ↦ fun j ↦ R (w j)) :=
    measurable_pi_iff.mpr fun j ↦ hR.comp (measurable_pi_apply j)
  have hLaw : (μ.map T).map U = Measure.pi (fun _ : I ↦ gaussianSingleLineProjectorLaw) := by
    rw [Measure.map_map hU hT]
    change μ.map ((fun w : I → ℕ → ℂ ↦ fun j ↦ R (w j)) ∘ S) = _
    rw [← Measure.map_map hM hS, map_independentCircularGaussianRowsLaw_flip]
    exact (measurePreserving_pi _ _ fun _ ↦ ⟨hR, rfl⟩).map_eq
  change ((Q : Measure X).prod (μ.map T)).map (Prod.map id U) = _
  calc
    _ = ((Q : Measure X).map (id : X → X)).prod ((μ.map T).map U) :=
      (Measure.map_prod_map (Q : Measure X) (μ.map T) measurable_id hU).symm
    _ = _ := by rw [Measure.map_id, hLaw]

set_option maxHeartbeats 6300000 in
theorem map_independentEigenlineProjectorRowsWithGeometryLaw_lineReadouts [DecidableEq I]
    {X K : Type*} [MeasurableSpace X] [MeasurableSpace K] (Q : ProbabilityMeasure X)
    {c : X → K} (hc : Measurable c)
    {J : Type*} [Fintype J] {Z : J → Type*} [∀ j, MeasurableSpace (Z j)]
    (line : J → I) (hLine : Injective line)
    {f : ∀ j, (ℕ × ℕ → ℂ) → Z j} (hf : ∀ j, Measurable (f j)) :
    (independentEigenlineProjectorRowsWithGeometryLaw (I := I) Q : Measure (X × (ℕ × ℕ → I → ℂ))).map
      (fun p ↦ (c p.1, fun j ↦ f j (fun rs ↦ p.2 rs (line j)))) =
      ((Q : Measure X).map c).prod
        (Measure.pi (fun j ↦ gaussianSingleLineProjectorLaw.map (f j))) := by
  let Y := ℕ × ℕ → ℂ
  let A := X × (ℕ × ℕ → I → ℂ)
  let ν : Measure A := independentEigenlineProjectorRowsWithGeometryLaw (I := I) Q
  let μ := Measure.pi (fun _ : I ↦ gaussianSingleLineProjectorLaw)
  let R (p : A) := (p.1, fun j rs ↦ p.2 rs j)
  let L (y : I → Y) (j : J) := y (line j)
  let F (y : J → Y) (j : J) := f j (y j)
  have hR : Measurable R := measurable_fst.prodMk (measurable_pi_iff.mpr fun i ↦
    measurable_pi_iff.mpr fun rs ↦ (measurable_pi_apply i).comp ((measurable_pi_apply rs).comp measurable_snd))
  have hL : Measurable L := measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (line j)
  have hF : Measurable F := measurable_pi_iff.mpr fun j ↦ (hf j).comp (measurable_pi_apply j)
  have hLMap : μ.map L = Measure.pi (fun _ : J ↦ gaussianSingleLineProjectorLaw) := by
    change (Measure.pi (fun _ : I ↦ gaussianSingleLineProjectorLaw)).map (fun y j ↦ y (line j)) = _
    rw [← Measure.infinitePi_eq_pi, Measure.map_infinitePi_infinitePi_of_inj hLine, Measure.infinitePi_eq_pi]
  have hFMap : (Measure.pi (fun _ : J ↦ gaussianSingleLineProjectorLaw)).map F =
      Measure.pi (fun j ↦ gaussianSingleLineProjectorLaw.map (f j)) := by
    let : ∀ j, IsProbabilityMeasure (gaussianSingleLineProjectorLaw.map (f j)) :=
      fun j ↦ (Measure.isProbabilityMeasure_map_iff (hf j).aemeasurable).mpr inferInstance
    exact Measure.pi_map_pi (μ := fun _ ↦ gaussianSingleLineProjectorLaw) (f := f)
      (fun j ↦ (hf j).aemeasurable)
  change ν.map (Prod.map c (F ∘ L) ∘ R) = _
  rw [← Measure.map_map (hc.prodMap (hF.comp hL)) hR]
  change ((independentEigenlineProjectorRowsWithGeometryLaw (I := I) Q : Measure A).map R).map _ = _
  rw [map_independentEigenlineProjectorRowsWithGeometryLaw_flip Q]
  change ((Q : Measure X).prod μ).map (Prod.map c (F ∘ L)) = _
  rw [← Measure.map_prod_map (Q : Measure X) μ hc (hF.comp hL),
    ← Measure.map_map hF hL, hLMap, hFMap]

end NHBandPoisson
