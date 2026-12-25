module

public import NHBandPoisson.GinibreCyclicAngularWindow
public import NHBandPoisson.GinibreCausalAngularMoments
public import NHBandPoisson.EntryMarginals

/-! A window of independent symmetric log increments has a cubic
square-mean bound linear in the window length. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal BigOperators Matrix.Norms.Operator

namespace NHBandPoisson

set_option maxHeartbeats 14000000 in
theorem memLp_and_integral_sq_crossoverCompactFreeCubicWindow_le
    {X : Type*} [MeasurableSpace X] {η : Measure X} [IsProbabilityMeasure η]
    {k L m : ℕ} [NeZero L] (hm : m≤L)
    (ζ : X→Matrix (Fin k) (Fin k) ℂ) (hζ : Measurable ζ)
    (hNeg : MeasurePreserving (fun z : Matrix (Fin k) (Fin k) ℂ ↦ -z) (η.map ζ) (η.map ζ))
    {v a r : ℝ} (hv : 0≤v) (hMom : MemLp id 6 (η.map ζ)) (hNorm : eLpNorm id 6 (η.map ζ)≤ENNReal.ofReal v)
    (ha : |a|≤r) (hhalf : 1/2≤r) (hr : r<1)
    (N : ℕ) (start : Fin L) (S : Finset (Fin m)) (hS : ∀ i∈S,N≤ i.val) :
    let μ := Measure.pi (fun _ : Fin L ↦ η)
    let e := ginibreCyclicWindowIndex hm start
    let F (x : Fin L→X) := ∑ i∈S,ginibreCyclicAngularCubic a N (ζ ∘ x) (e i)
    MemLp F 2 μ ∧ (∫ x,(F x)^2 ∂μ)≤(m:ℝ)*(384*(k:ℝ)*(v/(1-r))^3)^2*(2*(1-r)⁻¹) := by
  intro μ e F
  let M := Matrix (Fin k) (Fin k) ℂ
  let θ := η.map ζ
  let : IsProbabilityMeasure θ := (Measure.isProbabilityMeasure_map_iff hζ.aemeasurable).mpr inferInstance
  let e' : Fin m ↪ Fin L := ⟨e,(finCycle start).injective.comp (Fin.castLE_injective hm)⟩
  let Q := Measure.pi (fun _ : Fin m ↦ η)
  let P := Measure.pi (fun _ : Fin m ↦ θ)
  let Z (x : Fin m→X) (i : Fin m) := ζ (x i)
  let g (x : Fin m→M) := ∑ i∈S,ginibreCausalAngularCubic a N x i
  have hRead : MeasurePreserving (fun x : Fin L→X ↦ x ∘ e') μ Q :=
    measurePreserving_pi_restrict_embedding e' η
  have hZ : MeasurePreserving Z Q P := ⟨measurable_pi_iff.mpr fun i ↦ hζ.comp (measurable_pi_apply i),
    Measure.pi_map_pi (fun _ ↦ hζ.aemeasurable)⟩
  have hEq : F=g ∘ Z ∘ (fun x : Fin L→X ↦ x ∘ e') := by
    funext x
    apply Finset.sum_congr rfl
    intro i hi
    exact ginibreCyclicAngularCubic_eq_causalWindow hm start a N (ζ ∘ x) i (hS i hi)
  have h := memLp_and_integral_sq_finsetSum_ginibreCausalAngularCubic_le hNeg hMom hv hNorm ha hhalf hr N S
  have hMP := hZ.comp hRead
  rw [hEq]
  refine ⟨h.1.comp_measurePreserving hMP,?_⟩
  have hg : AEStronglyMeasurable (fun x ↦ (g x)^2) P :=
    ((memLp_two_iff_integrable_sq h.1.aestronglyMeasurable).mp h.1).aestronglyMeasurable
  have hg' := hMP.map_eq.symm ▸ hg
  calc
    _ = ∫ x,(g x)^2 ∂P := by
      rw [← hMP.map_eq,integral_map hMP.aemeasurable hg']
      rfl
    _ ≤ _ := h.2

end NHBandPoisson
