module

public import NHBandPoisson.PeriodicEigenlineBlockBarycenter
public import NHBandPoisson.PhysicalLeafWindowLawLimit

/-! Finite Laplace observables for the normalized block-mass locations
of left and right bulk eigenlines. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set
open scoped Topology ENNReal Matrix ComplexConjugate CompactlySupported Classical

namespace NHBandPoisson

open FinitePlanarPoisson PlanarVagueMeasure

theorem testIntegral_maskedWindowState_eq_sum
    {J : Type*} [Fintype J] {B : Set ℂ} {a : ℂ} (ha : a∉B)
    (x : J→ℂ) (keep : J→Prop) (f : C_c(ℂ,ℝ)) :
    testIntegral f (configuration (windowState B (maskedPositions x a keep)))=
      ∑ j,if x j∈B ∧ keep j then f (x j) else 0 := by
  let y := maskedPositions x a keep
  let T := selectedIndices B y
  have hEq : configuration (windowState B y)=ofFinite (fun j : ↥T ↦ y j.val) := by
    apply ext_measure
    rw [measure_configuration_windowState,← Finset.sum_coe_sort T (fun j : J ↦ Measure.dirac (y j))]
    rfl
  change testIntegral f (configuration (windowState B y))=_
  rw [hEq,testIntegral_ofFinite,Finset.sum_coe_sort T (fun j : J ↦ f (y j))]
  unfold T selectedIndices
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  rw [show y j∈B ↔ x j∈B ∧ keep j from mem_window_of_maskedPositions_iff ha x keep j]
  by_cases h : keep j <;> simp [y,maskedPositions,h]

variable {W L : ℕ}

theorem orderedRightLineBlockBarycenter_mem_unitInterval (A : BandMatrix W L)
    (j : Fin (Fintype.card (Site W L))) :
    orderedRightLineBlockBarycenter A j∈Icc (0:ℝ) 1 := by
  by_cases hSep : A.charpoly.Separable
  · obtain ⟨v,hv,_,h⟩ := orderedRightLine_spec hSep j
    rw [orderedRightLineBlockBarycenter_lineProjector h]
    exact blockBarycenter_mem_unitInterval hv
  · simp [orderedRightLineBlockBarycenter,orderedRightLine,hSep,markedBlockMass]

def periodicBarycenterEnergy (s : ℝ) (z : ℂ) (B : Set ℂ)
    (fR fL : ℂ×ℝ→ℝ) (A : BandMatrix W L) : ℝ :=
  let x j := (s:ℂ)*(orderedEigenvalues A j-z)
  let y j := (s:ℂ)*(conj (orderedEigenvalues Aᴴ j)-z)
  (∑ j,if x j∈B then fR (x j,orderedRightLineBlockBarycenter A j) else 0)+
    ∑ j,if y j∈B then fL (y j,orderedRightLineBlockBarycenter Aᴴ j) else 0

theorem periodicBarycenterEnergy_nonneg (s : ℝ) (z : ℂ) (B : Set ℂ)
    {fR fL : ℂ×ℝ→ℝ} (hR : ∀ p,0≤fR p) (hL : ∀ p,0≤fL p) (A : BandMatrix W L) :
    0≤periodicBarycenterEnergy s z B fR fL A := by
  unfold periodicBarycenterEnergy
  apply add_nonneg
  · exact Finset.sum_nonneg fun j _ ↦ by split <;> first | exact hR _ | exact le_rfl
  · exact Finset.sum_nonneg fun j _ ↦ by split <;> first | exact hL _ | exact le_rfl

theorem measurable_periodicBarycenterEnergy (s : ℝ) (z : ℂ) {B : Set ℂ} (hB : MeasurableSet B)
    {fR fL : ℂ×ℝ→ℝ} (hR : Measurable fR) (hL : Measurable fL) :
    Measurable (periodicBarycenterEnergy (W:=W) (L:=L) s z B fR fL) := by
  unfold periodicBarycenterEnergy
  apply Measurable.add <;> apply Finset.measurable_fun_sum <;> intro j _
  · have hx : Measurable (fun A : BandMatrix W L ↦ (s:ℂ)*(orderedEigenvalues A j-z)) :=
      ((measurable_orderedEigenvalues.eval (a:=j)).sub_const z).const_mul _
    exact (hR.comp (hx.prodMk (measurable_orderedRightLineBlockBarycenter j))).ite (hx hB) measurable_const
  · have hA : Measurable (Matrix.conjTranspose : BandMatrix W L→BandMatrix W L) :=
      (continuous_adjoint W L).measurable
    have hy : Measurable (fun A : BandMatrix W L ↦ (s:ℂ)*(conj (orderedEigenvalues Aᴴ j)-z)) :=
      ((Complex.conjCLE.continuous.measurable.comp ((measurable_orderedEigenvalues.eval (a:=j)).comp
        hA)).sub_const z).const_mul _
    exact (hL.comp (hy.prodMk ((measurable_orderedRightLineBlockBarycenter j).comp hA))).ite (hy hB) measurable_const

theorem sum_unfoldedAdjoint_windowIndicator_eq (A : BandMatrix W L) (s : ℝ) (z : ℂ) (B : Set ℂ) :
    (∑ j,if (s:ℂ)*(conj (orderedEigenvalues Aᴴ j)-z)∈B then (1:ℝ) else 0)=
      (scaledBandWindowCount s z B A:ℝ) := by
  rw [sum_orderedEigenvalues_adjoint A (fun w ↦ if (s:ℂ)*(conj w-z)∈B then (1:ℝ) else 0)]
  simp only [starRingEnd_apply,star_star]
  rw [scaledBandWindowCount_cast_eq_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : (s:ℂ)*(orderedEigenvalues A j-z)∈B <;> simp [h,indicator]

end NHBandPoisson
