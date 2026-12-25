module

public import NHBandPoisson.SimultaneousWindowEigenlineMarks
public import NHBandPoisson.PlanarVagueMeasurableRestriction

/-! Keep an eigenvalue only when its right line and every associated
left line have the required localization mark. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Function
open scoped CompactlySupported ENNReal BigOperators

namespace NHBandPoisson

variable {W L : ℕ}

def eigenvalueHasLineMarks (S : Set (BandMatrix W L)) (A : BandMatrix W L)
    (j : Fin (Fintype.card (Site W L))) : Prop :=
  orderedRightLine A j∈S ∧ ∀ k,(indexedLeftEigenpair k A).1=orderedEigenvalues A j →
    (indexedLeftEigenpair k A).2∈S

theorem measurableSet_eigenvalueHasLineMarks {S : Set (BandMatrix W L)} (hS : MeasurableSet S)
    (j : Fin (Fintype.card (Site W L))) :
    MeasurableSet {A : BandMatrix W L | eigenvalueHasLineMarks S A j} := by
  let D (k : Fin (Fintype.card (Site W L))) :=
    {A : BandMatrix W L | (indexedLeftEigenpair k A).1=orderedEigenvalues A j}
  let E (k : Fin (Fintype.card (Site W L))) :=
    {A : BandMatrix W L | (indexedLeftEigenpair k A).2∈S}
  have hD (k : Fin (Fintype.card (Site W L))) : MeasurableSet (D k) :=
    measurableSet_eq_fun (measurable_indexedLeftEigenpair k).fst (measurable_orderedEigenvalues.eval)
  have hE (k : Fin (Fintype.card (Site W L))) : MeasurableSet (E k) :=
    (measurable_indexedLeftEigenpair k).snd hS
  have he : {A : BandMatrix W L | eigenvalueHasLineMarks S A j}=
      (fun A : BandMatrix W L ↦ orderedRightLine A j) ⁻¹' S ∩ ⋂ k,(D k)ᶜ∪E k := by
    ext A
    simp [eigenvalueHasLineMarks,D,E,imp_iff_not_or]
  rw [he]
  exact (measurable_orderedRightLine j hS).inter (MeasurableSet.iInter fun k ↦ (hD k).compl.union (hE k))

theorem eigenvalueHasLineMarks_of_notMem_eigenlineWindowFailures {S : Set (BandMatrix W L)}
    {A : BandMatrix W L} {U : Set ℂ} (hGood : A∉eigenlineWindowFailures U S)
    {j : Fin (Fintype.card (Site W L))} (hz : orderedEigenvalues A j∈U) :
    eigenvalueHasLineMarks S A j := by
  constructor
  · by_contra h
    exact hGood (Or.inl ⟨j,⟨hz,h⟩⟩)
  · intro k hk
    by_contra h
    exact hGood (Or.inr ⟨k,⟨hk ▸ hz,h⟩⟩)

def lineMarkedEigenvalueIndices (S : Set (BandMatrix W L)) (A : BandMatrix W L) :
    Finset (Fin (Fintype.card (Site W L))) := by
  classical
  exact Finset.univ.filter (eigenvalueHasLineMarks S A)

def localizedScaledBandSpectrum (s : ℝ) (z : ℂ) (S : Set (BandMatrix W L)) (A : BandMatrix W L) :
    PlanarVagueMeasure :=
  PlanarVagueMeasure.ofFinite (fun j : lineMarkedEigenvalueIndices S A ↦
    (s:ℂ)*(orderedEigenvalues A j.val-z))

theorem testIntegral_localizedScaledBandSpectrum (s : ℝ) (z : ℂ) (S : Set (BandMatrix W L))
    (A : BandMatrix W L) (f : C_c(ℂ,ℝ)) : by
    classical
    exact PlanarVagueMeasure.testIntegral f (localizedScaledBandSpectrum s z S A)=
      ∑ j,if eigenvalueHasLineMarks S A j then f ((s:ℂ)*(orderedEigenvalues A j-z)) else 0 := by
  classical
  unfold localizedScaledBandSpectrum
  rw [PlanarVagueMeasure.testIntegral_ofFinite]
  let g (j : Fin (Fintype.card (Site W L))) := f ((s:ℂ)*(orderedEigenvalues A j-z))
  change (∑ j : lineMarkedEigenvalueIndices S A,g j.val)=
    ∑ j,if eigenvalueHasLineMarks S A j then g j else 0
  rw [Finset.sum_coe_sort _ g,lineMarkedEigenvalueIndices,Finset.sum_filter]

theorem measurable_localizedScaledBandSpectrum (s : ℝ) (z : ℂ)
    {S : Set (BandMatrix W L)} (hS : MeasurableSet S) :
    Measurable (localizedScaledBandSpectrum s z S) := by
  classical
  apply PlanarVagueMeasure.measurable_iff_vagueCoordinates.mpr
  apply Measurable.of_eval
  intro i
  let f := rationalPlanarVagueTest i.1 i.2
  change Measurable (fun A ↦ PlanarVagueMeasure.testIntegral f (localizedScaledBandSpectrum s z S A))
  simp_rw [testIntegral_localizedScaledBandSpectrum s z S]
  exact Finset.measurable_fun_sum _ fun j _ ↦ Measurable.ite (measurableSet_eigenvalueHasLineMarks hS j)
    (f.continuous.measurable.comp (((measurable_orderedEigenvalues.eval (a:=j)).sub_const z).const_mul _))
    measurable_const

theorem laplace_localizedScaledBandSpectrum_eq_of_notMem_failure (s : ℝ) (z : ℂ)
    {B : Set ℂ} {S : Set (BandMatrix W L)} (f : PlanarLaplaceTest)
    (hSupp : Function.support f.val⊆B) {A : BandMatrix W L}
    (hGood : A∉eigenlineWindowFailures ((fun w : ℂ ↦ (s:ℂ)*(w-z)) ⁻¹' B) S) :
    (PlanarVagueMeasure.laplace (localizedScaledBandSpectrum s z S A) f : ℝ)=
      PlanarVagueMeasure.laplace (PlanarVagueMeasure.ofFinite
        (fun j ↦ (s:ℂ)*(orderedEigenvalues A j-z))) f := by
  classical
  change Real.exp (-PlanarVagueMeasure.testIntegral f.val (localizedScaledBandSpectrum s z S A))=
    Real.exp (-PlanarVagueMeasure.testIntegral f.val (PlanarVagueMeasure.ofFinite
      (fun j ↦ (s:ℂ)*(orderedEigenvalues A j-z))))
  rw [testIntegral_localizedScaledBandSpectrum s z S,PlanarVagueMeasure.testIntegral_ofFinite]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : f.val ((s:ℂ)*(orderedEigenvalues A j-z))=0
  · simp only [h,ite_self]
  · rw [ite_eq_left (eigenvalueHasLineMarks_of_notMem_eigenlineWindowFailures hGood (hSupp h))]

end NHBandPoisson
