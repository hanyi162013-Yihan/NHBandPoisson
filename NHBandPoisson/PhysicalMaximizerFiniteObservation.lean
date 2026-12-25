module

public import NHBandPoisson.BlockMaximizerCoordinate
public import NHBandPoisson.PeriodicMaximizerBarycenterAgreement
public import NHBandPoisson.PhysicalBarycenterFiniteObservation

/-! The first block-mass maximizer provides another measurable
location for the same oriented eigenline observations. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Matrix ComplexConjugate

namespace NHBandPoisson

open FiniteBorelObservation

variable {W L : ℕ}

def periodicMaximizerAtoms (s : ℝ) (z : ℂ) (A : BandMatrix W L) :
    Bool×Fin (Fintype.card (Site W L))→OrientedBarycenterPoint
  | (false,j) =>
      (false,((periodicBarycenterAtoms s z A (false,j)).2.1,orderedRightLineMaximizerCoordinate A j))
  | (true,j) =>
      (true,((periodicBarycenterAtoms s z A (true,j)).2.1,orderedRightLineMaximizerCoordinate Aᴴ j))

theorem measurable_periodicMaximizerAtoms (s : ℝ) (z : ℂ) :
    Measurable (periodicMaximizerAtoms (W:=W) (L:=L) s z) := by
  apply Measurable.of_eval
  rintro ⟨b,j⟩
  have hX := (measurable_fst.comp measurable_snd).comp
    ((measurable_pi_apply (b,j)).comp (measurable_periodicBarycenterAtoms (W:=W) (L:=L) s z))
  cases b
  · exact measurable_const.prodMk (hX.prodMk (measurable_orderedRightLineMaximizerCoordinate j))
  · exact measurable_const.prodMk (hX.prodMk ((measurable_orderedRightLineMaximizerCoordinate j).comp
      (continuous_adjoint W L).measurable))

theorem periodicMaximizerAtoms_mark_mem_unitInterval (s : ℝ) (z : ℂ) (A : BandMatrix W L)
    (i : Bool×Fin (Fintype.card (Site W L))) : (periodicMaximizerAtoms s z A i).2.2∈Icc (0:ℝ) 1 := by
  rcases i with ⟨b,j⟩
  cases b <;> exact firstBlockMassMaximizerCoordinate_mem_unitInterval _

theorem periodicBarycenterAtoms_mark_mem_unitInterval (s : ℝ) (z : ℂ) (A : BandMatrix W L)
    (i : Bool×Fin (Fintype.card (Site W L))) : (periodicBarycenterAtoms s z A i).2.2∈Icc (0:ℝ) 1 := by
  rcases i with ⟨b,j⟩
  cases b <;> exact orderedRightLineBlockBarycenter_mem_unitInterval _ j

theorem abs_periodicMaximizerAtoms_sub_barycenter_le (hL : 0<L) (s : ℝ) (z : ℂ) (B : Set ℂ)
    (A : BandMatrix W L) (hSep : A.charpoly.Separable) (hSep' : Aᴴ.charpoly.Separable) {d : ℝ}
    (hGood : periodicEigenvectorMaximizersAgree ((fun w : ℂ ↦ (s:ℂ)*(w-z)) ⁻¹' B) d A)
    (i : Bool×Fin (Fintype.card (Site W L))) (hi : (periodicBarycenterAtoms s z A i).2.1∈B) :
    |(periodicMaximizerAtoms s z A i).2.2-(periodicBarycenterAtoms s z A i).2.2|≤d := by
  let U := (fun w : ℂ ↦ (s:ℂ)*(w-z)) ⁻¹' B
  rcases i with ⟨b,j⟩
  cases b
  · obtain ⟨v,hv,hPair,hProj⟩ := orderedRightLine_spec hSep j
    obtain ⟨c,hc,hMax⟩ := orderedRightLineMaximizerCoordinate_eq_of_lineProjector hL hProj
    change |orderedRightLineMaximizerCoordinate A j-orderedRightLineBlockBarycenter A j|≤d
    rw [hMax,orderedRightLineBlockBarycenter_lineProjector hProj]
    exact hGood _ (show orderedEigenvalues A j∈U from hi) v hv (Or.inl hPair) c hc
  · obtain ⟨v,hv,hPair,hProj⟩ := orderedRightLine_spec hSep' j
    obtain ⟨c,hc,hMax⟩ := orderedRightLineMaximizerCoordinate_eq_of_lineProjector hL hProj
    let w := conj (orderedEigenvalues Aᴴ j)
    have hLeft : LeftEigenpair A w v := by
      unfold LeftEigenpair
      rw [show Complex.conjCLE w=orderedEigenvalues Aᴴ j from star_star _]
      exact hPair
    change |orderedRightLineMaximizerCoordinate Aᴴ j-orderedRightLineBlockBarycenter Aᴴ j|≤d
    rw [hMax,orderedRightLineBlockBarycenter_lineProjector hProj]
    exact hGood w (show w∈U from hi) v hv (Or.inr hLeft) c hc

def periodicMaximizerObservation (s : ℝ) (z : ℂ) (B : Set ℂ) (A : BandMatrix W L) : BarycenterObservation :=
  ofFilteredAtoms (fun A i ↦ (periodicBarycenterAtoms s z A i).2.1∈B) (periodicMaximizerAtoms s z) A

theorem measurable_periodicMaximizerObservation (s : ℝ) (z : ℂ) {B : Set ℂ} (hB : MeasurableSet B) :
    Measurable (periodicMaximizerObservation (W:=W) (L:=L) s z B) := by
  apply measurable_ofFilteredAtoms _ (measurable_periodicMaximizerAtoms s z)
  intro i
  exact ((measurable_fst.comp measurable_snd).comp
    ((measurable_pi_apply i).comp (measurable_periodicBarycenterAtoms s z))) hB

end NHBandPoisson
