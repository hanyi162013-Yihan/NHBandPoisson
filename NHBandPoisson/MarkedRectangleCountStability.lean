module

public import NHBandPoisson.MarkedRectangleWindowCounts
public import NHBandPoisson.SpectralCountEventStability

/-! Changing the spectral side of a marked rectangle can affect its
count only if a spectral point lies in the changed region. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal symmDiff

namespace NHBandPoisson

variable {W L : ℕ}

def periodicLocationObservation (maximizer : Bool) (s : ℝ) (z : ℂ) (A : BandMatrix W L) :
    MarkedVagueSpectrum :=
  if maximizer then wholePeriodicMaximizerObservation s z A else wholePeriodicBarycenterObservation s z A

theorem measurable_periodicLocationObservation (maximizer : Bool) (s : ℝ) (z : ℂ) :
    Measurable (periodicLocationObservation (W:=W) (L:=L) maximizer s z) := by
  cases maximizer
  · exact measurable_wholePeriodicBarycenterObservation s z
  · exact measurable_wholePeriodicMaximizerObservation s z

theorem real_periodicLocationObservation_eq_markedVagueCount (maximizer : Bool) (s : ℝ) (z : ℂ) (a : BandMatrix W L)
    {D : Set OrientedBarycenterPoint} (hD : MeasurableSet D) :
    (periodicLocationObservation maximizer s z a).measure.real D=
      (markedVagueCount D (periodicLocationObservation maximizer s z a):ℝ) := by
  cases maximizer
  · exact real_wholeOrientedObservation_eq_markedVagueCount (periodicBarycenterAtoms s z a) hD
  · exact real_wholeOrientedObservation_eq_markedVagueCount (periodicMaximizerAtoms s z a) hD

theorem symmDiff_orientedSpectralWindow_subset (b : Bool) (B C : Set ℂ) (T : Set ℝ) :
    orientedSpectralWindow b B T∆orientedSpectralWindow b C T⊆orientedSpectralWindow b (B∆C) univ := by
  intro p hp
  simp only [orientedSpectralWindow,barycenterRectangle,Set.mem_symmDiff,mem_sdiff,mem_prod,mem_univ,and_true] at hp ⊢
  tauto

theorem markedVagueCount_periodicLocationObservation_eq_of_no_spectralPoints
    (maximizer b : Bool) (s : ℝ) (z : ℂ) (a : BandMatrix W L)
    {B C : Set ℂ} (hB : MeasurableSet B) (hC : MeasurableSet C) (T : Set ℝ)
    (hZero : scaledBandWindowCount s z (B∆C) a=0) :
    markedVagueCount (orientedSpectralWindow b B T) (periodicLocationObservation maximizer s z a)=
      markedVagueCount (orientedSpectralWindow b C T) (periodicLocationObservation maximizer s z a) := by
  let U := orientedSpectralWindow b (B∆C) univ
  let atoms := if maximizer then periodicMaximizerAtoms s z a else periodicBarycenterAtoms s z a
  have hAvoid i : (atoms i).2.1∉B∆C := by
    cases maximizer
    · exact periodicBarycenterAtoms_avoid s z a hZero i
    · change (periodicMaximizerAtoms s z a i).2.1∉B∆C
      rw [periodicMaximizerAtoms_spectrum_eq_barycenter]
      exact periodicBarycenterAtoms_avoid s z a hZero i
  have hEq : periodicLocationObservation maximizer s z a=wholeOrientedObservation atoms := by
    cases maximizer <;> rfl
  have hNull : (periodicLocationObservation maximizer s z a).measure U=0 := by
    rw [hEq]
    change (∑ i : Bool×Fin (Fintype.card (Site W L)),Measure.dirac (atoms i)) U=0
    rw [Measure.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro i _
    have hi : atoms i∉U := fun h ↦ hAvoid i h.2.1
    rw [Measure.dirac_apply' _ (measurableSet_orientedSpectralWindow b (hB.symmDiff hC) MeasurableSet.univ),
      indicator_of_notMem hi]
  have he := measure_congr (measure_symmDiff_eq_zero_iff.mp
    (measure_mono_null (symmDiff_orientedSpectralWindow_subset b B C T) hNull))
  unfold markedVagueCount
  simp_rw [measureReal_def,he]

theorem real_markedRectangle_mismatch_le_mean
    (μ : Measure (BandMatrix W L)) [IsFiniteMeasure μ]
    (maximizer b : Bool) (s : ℝ) (z : ℂ) {B C : Set ℂ}
    (hB : MeasurableSet B) (hC : MeasurableSet C) (T : Set ℝ) :
    μ.real {a | markedVagueCount (orientedSpectralWindow b B T) (periodicLocationObservation maximizer s z a)≠
      markedVagueCount (orientedSpectralWindow b C T) (periodicLocationObservation maximizer s z a)}≤
      ∫ a,(scaledBandWindowCount s z (B∆C) a:ℝ) ∂μ := by
  let D := {a : BandMatrix W L |
    markedVagueCount (orientedSpectralWindow b B T) (periodicLocationObservation maximizer s z a)≠
      markedVagueCount (orientedSpectralWindow b C T) (periodicLocationObservation maximizer s z a)}
  let E := {a : BandMatrix W L | scaledBandWindowCount s z (B∆C) a≠0}
  have hSub : D⊆E := by
    intro a ha hz
    exact ha (markedVagueCount_periodicLocationObservation_eq_of_no_spectralPoints
      maximizer b s z a hB hC T hz)
  exact (measureReal_mono (μ:=μ) hSub).trans
    (measureReal_scaledBandWindowCount_nonzero_le_mean μ s z (hB.symmDiff hC))

namespace MarkedPoissonSample

theorem markedVagueCount_configuration_eq_of_no_spectralPoints (x : State) (b : Bool)
    {B C : Set ℂ} (hB : MeasurableSet B) (hC : MeasurableSet C)
    (hBb : Bornology.IsBounded B) (hCb : Bornology.IsBounded C) (T : Set ℝ)
    (hZero : spectralWindowCount (B∆C) x=0) :
    markedVagueCount (orientedSpectralWindow b B T) (configuration x)=
      markedVagueCount (orientedSpectralWindow b C T) (configuration x) := by
  let U := B∆C
  have hU : MeasurableSet U := hB.symmDiff hC
  have hUb : Bornology.IsBounded U := (hBb.union hCb).subset symmDiff_subset_union
  have hRead := spectralWindowCount_cast_eq_atoms_real hU hUb x
  rw [hZero,Nat.cast_zero,measureReal_def] at hRead
  have hFinite : PlanarPoissonSample.atoms (forgetLocations x) U≠∞ :=
    ne_top_of_le_ne_top hUb.isCompact_closure.measure_lt_top.ne (measure_mono subset_closure)
  have hSpec : PlanarPoissonSample.atoms (forgetLocations x) U=0 :=
    (ENNReal.toReal_eq_zero_iff _).mp hRead.symm |>.resolve_right hFinite
  have hNull : (configuration x).measure (orientedSpectralWindow b U univ)=0 := by
    rw [measure_orientedSpectralWindow x b hU MeasurableSet.univ (fun _ _ ↦ mem_univ _)]
    exact hSpec
  have hEq := measure_congr (measure_symmDiff_eq_zero_iff.mp
    (measure_mono_null (symmDiff_orientedSpectralWindow_subset b B C T) hNull))
  unfold markedVagueCount
  simp_rw [measureReal_def,hEq]

theorem real_markedRectangle_mismatch_le_area (b : Bool)
    {B C : Set ℂ} (hB : MeasurableSet B) (hC : MeasurableSet C)
    (hBb : Bornology.IsBounded B) (hCb : Bornology.IsBounded C) (T : Set ℝ) :
    law.real {x | markedVagueCount (orientedSpectralWindow b B T) (configuration x)≠
      markedVagueCount (orientedSpectralWindow b C T) (configuration x)}≤volume.real (B∆C) := by
  let U := B∆C
  have hU : MeasurableSet U := hB.symmDiff hC
  have hUb : Bornology.IsBounded U := (hBb.union hCb).subset symmDiff_subset_union
  let E := {x | spectralWindowCount U x≠0}
  have hE : MeasurableSet E := (measurableSet_eq_fun (measurable_spectralWindowCount hU) measurable_const).compl
  let H := {x | markedVagueCount (orientedSpectralWindow b B T) (configuration x)≠
    markedVagueCount (orientedSpectralWindow b C T) (configuration x)}
  have hSub : H⊆E := by
    intro x hx hz
    exact hx (markedVagueCount_configuration_eq_of_no_spectralPoints x b hB hC hBb hCb T hz)
  refine (measureReal_mono (μ:=law) hSub).trans ?_
  obtain ⟨hI,hMean⟩ := integral_spectralWindowCount_eq_area hU hUb
  rw [← hMean]
  have hEmpty : E∆(∅ : Set State)=E := by ext x; simp [Set.mem_symmDiff]
  have hE₀ : ∀ x∈E∆(∅ : Set State),0<spectralWindowCount U x := by
    rw [hEmpty]
    exact fun x hx ↦ Nat.pos_of_ne_zero hx
  simpa only [hEmpty] using measureReal_symmDiff_le_integral_of_count law hE MeasurableSet.empty hI hE₀

end MarkedPoissonSample

end NHBandPoisson
