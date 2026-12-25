module

public import NHBandPoisson.FiniteObservationAtoms
public import NHBandPoisson.PhysicalBarycenterConditionedLimit

/-! Right and left counting measures are combined by an orientation
tag. The limiting Poisson configuration has both tags for each point
and its common block location. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Matrix ComplexConjugate Classical NNReal

namespace NHBandPoisson

open FiniteBorelObservation

abbrev OrientedBarycenterPoint := Bool × (ℂ×ℝ)

abbrev BarycenterObservation := FiniteBorelObservation OrientedBarycenterPoint

variable {W L : ℕ}

def periodicBarycenterAtoms (s : ℝ) (z : ℂ) (A : BandMatrix W L) :
    Bool × Fin (Fintype.card (Site W L))→OrientedBarycenterPoint
  | (false,j) =>
      (false,((s:ℂ)*(orderedEigenvalues A j-z),orderedRightLineBlockBarycenter A j))
  | (true,j) =>
      (true,((s:ℂ)*(conj (orderedEigenvalues Aᴴ j)-z),orderedRightLineBlockBarycenter Aᴴ j))

theorem measurable_periodicBarycenterAtoms (s : ℝ) (z : ℂ) :
    Measurable (periodicBarycenterAtoms (W:=W) (L:=L) s z) := by
  apply Measurable.of_eval
  rintro ⟨b,j⟩
  have hEig : Measurable (fun A : BandMatrix W L ↦ orderedEigenvalues A j) :=
    measurable_orderedEigenvalues.eval (a:=j)
  have hC : Measurable (Matrix.conjTranspose : BandMatrix W L→BandMatrix W L) :=
    (continuous_adjoint W L).measurable
  cases b
  · exact measurable_const.prodMk (((hEig.sub_const z).const_mul (s:ℂ)).prodMk
      (measurable_orderedRightLineBlockBarycenter j))
  · have hY := ((Complex.conjCLE.continuous.measurable.comp (hEig.comp hC)).sub_const z).const_mul (s:ℂ)
    exact measurable_const.prodMk (hY.prodMk ((measurable_orderedRightLineBlockBarycenter j).comp hC))

def periodicBarycenterObservation (s : ℝ) (z : ℂ) (B : Set ℂ)
    (A : BandMatrix W L) : BarycenterObservation :=
  ofFilteredAtoms (fun A i ↦ (periodicBarycenterAtoms s z A i).2.1∈B) (periodicBarycenterAtoms s z) A

theorem measurable_periodicBarycenterObservation (s : ℝ) (z : ℂ) {B : Set ℂ} (hB : MeasurableSet B) :
    Measurable (periodicBarycenterObservation (W:=W) (L:=L) s z B) := by
  apply measurable_ofFilteredAtoms _ (measurable_periodicBarycenterAtoms s z)
  intro i
  exact ((measurable_fst.comp measurable_snd).comp
    ((measurable_pi_apply i).comp (measurable_periodicBarycenterAtoms s z))) hB

def barycenterLaplaceSection (f : Test OrientedBarycenterPoint) (b : Bool) : C(ℂ×ℝ,ℝ) :=
  ⟨fun p ↦ (f (b,p):ℝ),NNReal.continuous_coe.comp (f.continuous.comp (continuous_const.prodMk continuous_id))⟩

theorem barycenterLaplaceSection_nonneg (f : Test OrientedBarycenterPoint) (b : Bool) :
    0≤barycenterLaplaceSection f b := fun p ↦ (f (b,p)).property

theorem laplace_periodicBarycenterObservation (s : ℝ) (z : ℂ) (B : Set ℂ) (A : BandMatrix W L)
    (f : Test OrientedBarycenterPoint) :
    (laplace (periodicBarycenterObservation s z B A) f:ℝ)=
      periodicBarycenterLaplace s z B (barycenterLaplaceSection f false) (barycenterLaplaceSection f true) A := by
  unfold periodicBarycenterObservation ofFilteredAtoms
  rw [laplace_ofAtoms,Finset.sum_filter,Fintype.sum_prod_type,Fintype.sum_bool]
  change Real.exp (-(_+_))=Real.exp (-(_+_))
  congr 2
  exact add_comm _ _

def barycenterPoissonObservation (p : PoissonIIDSample (ℂ×ℝ)) : BarycenterObservation :=
  ofAtoms (Finset.univ : Finset (Bool×Fin p.1)) (fun i ↦ (i.1,p.2 i.2.val))

theorem continuous_barycenterPoissonObservation : Continuous barycenterPoissonObservation := by
  apply continuous_prod_of_discrete_left.mpr
  intro n
  apply (continuous_ofAtoms (Finset.univ : Finset (Bool×Fin n))).comp
  exact continuous_pi fun (i : Bool×Fin n) ↦ continuous_const.prodMk (continuous_apply i.2.val)

theorem laplace_barycenterPoissonObservation (p : PoissonIIDSample (ℂ×ℝ))
    (f : Test OrientedBarycenterPoint) :
    (laplace (barycenterPoissonObservation p) f:ℝ)=
      poissonIIDLaplace (fun q ↦ barycenterLaplaceSection f false q+barycenterLaplaceSection f true q) p := by
  unfold barycenterPoissonObservation poissonIIDLaplace
  rw [laplace_ofAtoms,Fintype.sum_prod_type,Fintype.sum_bool]
  change Real.exp (-((∑ j : Fin p.1,(f (true,p.2 j.val):ℝ))+
    ∑ j : Fin p.1,(f (false,p.2 j.val):ℝ)))=_
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ (f (true,p.2 j):ℝ)),
    Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ (f (false,p.2 j):ℝ)),Finset.sum_add_distrib]
  congr 2
  exact add_comm _ _

end NHBandPoisson
