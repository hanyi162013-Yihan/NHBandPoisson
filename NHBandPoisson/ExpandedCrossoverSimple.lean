module

public import NHBandPoisson.CrossoverCenterAspectContinuity
public import NHBandPoisson.PlanarVagueSecondCountable
public import NHBandPoisson.SimpleSpectrum

/-! Simplicity on bounded windows. A finite simple configuration is the
image of an injective tuple, including the unique empty tuple. The tuple
sets are open and σ-compact, so this describes a Borel event on the
space of locally finite measures. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

open Function FinitePlanarPoisson


def finiteSimpleConfigurations : Set PlanarVagueMeasure :=
  ⋃ m : ℕ, PlanarVagueMeasure.ofFinite '' {x : Fin m → ℂ | Injective x}

theorem measurableSet_finiteSimpleConfigurations : MeasurableSet finiteSimpleConfigurations := by
  apply MeasurableSet.iUnion
  intro m
  let S := {x : Fin m → ℂ | Injective x}
  have hs : IsOpen S := by
    have he : S = ⋂ i : Fin m, ⋂ j : Fin m, ⋂ _ : i ≠ j, {x : Fin m → ℂ | x i ≠ x j} := by
      ext x
      simp only [S,mem_ofPred_eq,mem_iInter]
      exact ⟨fun h _ _ hn ↦ h.ne hn,fun h i j he ↦ by_contra fun hn ↦ h i j hn he⟩
    rw [he]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
      isOpen_iInter_of_finite fun _ ↦ isOpen_ne_fun (continuous_apply i) (continuous_apply j)
  let : LocallyCompactSpace S := hs.locallyCompactSpace
  have hc : IsSigmaCompact S := isSigmaCompact_iff_isSigmaCompact_univ.mpr isSigmaCompact_univ
  obtain ⟨K,hK,hS⟩ := hc.image PlanarVagueMeasure.continuous_ofFinite
  rw [← hS]
  exact MeasurableSet.iUnion fun j ↦ (hK j).isClosed.measurableSet

theorem finiteSimpleConfigurations_restrict {I : Type*} [Fintype I] {x : I → ℂ}
    (hx : Injective x) {B : Set ℂ} (hB : MeasurableSet B) :
    (PlanarVagueMeasure.ofFinite x).restrict B ∈ finiteSimpleConfigurations := by
  classical
  let s := selectedIndices B x
  let e := (Fintype.equivFin s).symm
  let y (i : Fin (Fintype.card s)) := x (e i).val
  have hy : Injective y := hx.comp (Subtype.val_injective.comp e.injective)
  refine mem_iUnion.mpr ⟨Fintype.card s,y,hy,?_⟩
  have he : (PlanarVagueMeasure.ofFinite y).measure =
      ((PlanarVagueMeasure.ofFinite x).restrict B).measure := by
    change (∑ i, Measure.dirac (y i)) = (PlanarVagueMeasure.ofFinite x).measure.restrict B
    rw [← measure_configuration_windowState_eq_restrict B hB,measure_configuration_windowState]
    exact (e.sum_comp (fun i : s ↦ Measure.dirac (x i.val))).trans
      (Finset.sum_coe_sort s (fun i ↦ Measure.dirac (x i)))
  exact (show ∀ (p q : PlanarVagueMeasure), p.measure = q.measure → p=q from by
    rintro ⟨p,hp⟩ ⟨q,hq⟩ he
    cases he
    rfl) _ _ he

theorem ae_scaledBandSpectral_simple {W L : ℕ} (hw : 0 < W) {s : ℝ} (hs : 0 < s)
    (a : ℂ) {B : Set ℂ} (hB : MeasurableSet B) :
    ∀ᵐ p ∂(scaledBandSpectralPointProcessLaw (matrixLaw W L) s a : Measure PlanarVagueMeasure),
      p.restrict B ∈ finiteSimpleConfigurations := by
  let y (A : BandMatrix W L) j := (s:ℂ) * (orderedEigenvalues A j-a)
  have hm : Measurable (PlanarVagueMeasure.ofFinite ∘ y) :=
    PlanarVagueMeasure.continuous_ofFinite.measurable.comp (measurable_scaledBandEigenvalues s a)
  change ∀ᵐ p ∂(matrixLaw W L).map (PlanarVagueMeasure.ofFinite ∘ y),
    p.restrict B ∈ finiteSimpleConfigurations
  rw [ae_map_iff hm.aemeasurable ((PlanarVagueMeasure.measurable_restrict hB)
    measurableSet_finiteSimpleConfigurations)]
  filter_upwards [ae_charpoly_separable hw] with A hA
  apply finiteSimpleConfigurations_restrict _ hB
  intro i j he
  exact orderedEigenvalues_injective_of_separable hA
    (sub_left_inj.mp (mul_left_cancel₀ (by exact_mod_cast hs.ne' : (s:ℂ) ≠ 0) he))

end NHBandPoisson

