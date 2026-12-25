module

public import NHBandPoisson.PhysicalLocationWholeSpectrumLaw
public import NHBandPoisson.MarkedPoissonAnnulusEnergy

/-! Restrict an annular marked Poisson sample to an arbitrary Borel
spectral window and compute the Laplace transform of its finite measure. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Classical

namespace NHBandPoisson.MarkedPoissonAnnulus

open PlanarPoissonWindow (support region rate positions map_positions area_ne_zero area_ne_top)
open FiniteBorelObservation

def activeAtoms {m : ℕ} (p : State m) (i : Bool×Fin p.1) : OrientedBarycenterPoint :=
  (i.1,((p.2 i.2.val).1.val,(p.2 i.2.val).2))

def windowObservation {m : ℕ} (B : Set ℂ) (p : State m) : BarycenterObservation :=
  ofAtoms (Finset.univ.filter fun i ↦ (activeAtoms p i).2.1∈B) (activeAtoms p)

theorem measurable_windowObservation (m : ℕ) {B : Set ℂ} (hB : MeasurableSet B) :
    Measurable (windowObservation (m:=m) B) := by
  apply measurable_from_prod_countable_right
  intro n
  let X := support m×ℝ
  have hA : Continuous (fun (q : ℕ→X) (i : Bool×Fin n) ↦
      (i.1,((q i.2.val).1.val,(q i.2.val).2))) :=
    continuous_pi fun i ↦ continuous_const.prodMk
      ((continuous_subtype_val.comp (continuous_fst.comp (continuous_apply i.2.val))).prodMk
        (continuous_snd.comp (continuous_apply i.2.val)))
  exact measurable_windowOrientedObservation hB hA.measurable

theorem measure_windowObservation {m : ℕ} {B : Set ℂ} (hB : MeasurableSet B) (p : State m) :
    ((windowObservation B p).finiteMeasure:Measure OrientedBarycenterPoint)=
      (configuration m p).measure.restrict ((fun q : OrientedBarycenterPoint ↦ q.2.1) ⁻¹' B) := by
  let C := (fun q : OrientedBarycenterPoint ↦ q.2.1) ⁻¹' B
  have hC : MeasurableSet C := (measurable_fst.comp measurable_snd) hB
  apply Measure.ext
  intro D hD
  change (∑ i∈Finset.univ.filter (fun i ↦ activeAtoms p i∈C),Measure.dirac (activeAtoms p i)) D=
    (∑ i : Bool×Fin p.1,Measure.dirac (activeAtoms p i)).restrict C D
  rw [Measure.restrict_apply hD,Measure.finsetSum_apply,Measure.finsetSum_apply,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : activeAtoms p i∈C
  · rw [ite_eq_left hi,Measure.dirac_apply' _ hD,Measure.dirac_apply' _ (hD.inter hC)]
    by_cases hd : activeAtoms p i∈D
    · have hdc : activeAtoms p i∈D∩C := ⟨hd,hi⟩
      rw [indicator_of_mem hd,indicator_of_mem hdc]
    · have hdc : activeAtoms p i∉D∩C := fun h ↦ hd h.1
      rw [indicator_of_notMem hd,indicator_of_notMem hdc]
  · have hdc : activeAtoms p i∉D∩C := fun h ↦ hi h.2
    rw [ite_eq_right hi,Measure.dirac_apply' _ (hD.inter hC),indicator_of_notMem hdc]

def windowEnergy (B : Set ℂ) (f : Test OrientedBarycenterPoint) (q : ℂ×ℝ) : ℝ :=
  B.indicator (fun w ↦ barycenterLaplaceSection f false (w,q.2)+barycenterLaplaceSection f true (w,q.2)) q.1

theorem measurable_windowEnergy {B : Set ℂ} (hB : MeasurableSet B) (f : Test OrientedBarycenterPoint) :
    Measurable (windowEnergy B f) :=
  ((barycenterLaplaceSection f false).continuous.measurable.add
    (barycenterLaplaceSection f true).continuous.measurable).indicator (measurable_fst hB)

theorem windowEnergy_nonneg (B : Set ℂ) (f : Test OrientedBarycenterPoint) (q : ℂ×ℝ) :
    0≤windowEnergy B f q :=
  indicator_nonneg (fun w _ ↦ add_nonneg (barycenterLaplaceSection_nonneg f false (w,q.2))
    (barycenterLaplaceSection_nonneg f true (w,q.2))) _

theorem one_sub_exp_neg_windowEnergy (B : Set ℂ) (f : Test OrientedBarycenterPoint) (w : ℂ) (t : ℝ) :
    1-Real.exp (-(windowEnergy B f (w,t)))=
      B.indicator (fun v ↦ physicalBarycenterPoissonKernel
        (barycenterLaplaceSection f false) (barycenterLaplaceSection f true) (v,t)) w := by
  by_cases hw : w∈B
  · unfold windowEnergy
    rw [indicator_of_mem hw,indicator_of_mem hw]
    rfl
  · unfold windowEnergy
    rw [indicator_of_notMem hw,indicator_of_notMem hw,neg_zero,Real.exp_zero,sub_self]

theorem laplace_windowObservation {m : ℕ} (B : Set ℂ) (p : State m)
    (f : Test OrientedBarycenterPoint) :
    (laplace (windowObservation B p) f:ℝ)=poissonIIDLaplace (fun q : support m×ℝ ↦ windowEnergy B f (q.1.val,q.2)) p := by
  rw [windowObservation,laplace_ofAtoms,Finset.sum_filter,Fintype.sum_prod_type,Fintype.sum_bool]
  let G (b : Bool) (j : ℕ) :=
    B.indicator (fun w ↦ barycenterLaplaceSection f b (w,(p.2 j).2)) (p.2 j).1.val
  change Real.exp (-((∑ j : Fin p.1,G true j.val)+(∑ j : Fin p.1,G false j.val)))=_
  rw [Fin.sum_univ_eq_sum_range (G true),Fin.sum_univ_eq_sum_range (G false),← Finset.sum_add_distrib]
  unfold poissonIIDLaplace
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  change G true j+G false j=windowEnergy B f ((p.2 j).1.val,(p.2 j).2)
  unfold G windowEnergy
  by_cases hj : (p.2 j).1.val∈B
  · simp only [indicator_of_mem hj,add_comm]
  · simp only [indicator_of_notMem hj,add_zero]

theorem integral_windowObservation_laplace (m : ℕ) {B : Set ℂ} (hB : MeasurableSet B)
    (f : Test OrientedBarycenterPoint) :
    (∫ p,(laplace (windowObservation B p) f:ℝ) ∂law m)=
      Real.exp (-(physicalBarycenterPoissonExponent (region m ∩ B)
        (barycenterLaplaceSection f false) (barycenterLaplaceSection f true))) := by
  let K := physicalBarycenterPoissonKernel (barycenterLaplaceSection f false) (barycenterLaplaceSection f true)
  let I (w : ℂ) := ∫ t,K (w,t) ∂uniformBlockLocationLaw
  simp_rw [laplace_windowObservation]
  rw [integral_measurableEnergy_laplace m (measurable_windowEnergy hB f) (windowEnergy_nonneg B f)]
  have hIn (w : ℂ) : (∫ t,1-Real.exp (-(windowEnergy B f (w,t))) ∂uniformBlockLocationLaw)=B.indicator I w := by
    simp_rw [one_sub_exp_neg_windowEnergy]
    by_cases hw : w∈B
    · simp_rw [indicator_of_mem hw]
      rfl
    · simp_rw [indicator_of_notMem hw,integral_zero]
  simp_rw [hIn]
  rw [integral_indicator hB,Measure.restrict_restrict hB,inter_comm B]
  rfl

end NHBandPoisson.MarkedPoissonAnnulus
