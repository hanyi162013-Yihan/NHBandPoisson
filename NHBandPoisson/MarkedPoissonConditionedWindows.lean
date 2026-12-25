module

public import NHBandPoisson.MarkedPoissonWindowIndependence
public import NHBandPoisson.PhysicalLocationWholeConditionedLaw
public import NHBandPoisson.PhysicalMaximizerConditionedWeakLaw

/-! Fixing the count in one bounded spectral window leaves the
sample in any area-disjoint bounded window unchanged and independent. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace NHBandPoisson

def orientedObservationSpectralCount (p : BarycenterObservation) : ℕ :=
  ⌊((p.finiteMeasure:Measure OrientedBarycenterPoint).real univ)/2⌋₊

theorem measurable_orientedObservationSpectralCount : Measurable orientedObservationSpectralCount :=
  (((continuous_snd.comp FiniteBorelObservation.continuous_finiteMassCoordinates).div_const 2).measurable).nat_floor

theorem orientedObservationSpectralCount_barycenterPoissonObservation (p : PoissonIIDSample (ℂ×ℝ)) :
    orientedObservationSpectralCount (barycenterPoissonObservation p)=p.1 := by
  rw [orientedObservationSpectralCount,measureReal_barycenterPoissonObservation_univ,
    mul_div_cancel_left₀ _ (by norm_num : (2:ℝ)≠0),Nat.floor_natCast]

theorem cond_boundedWindowBarycenterPoissonObservationLaw {B : Set ℂ}
    (hBb : Bornology.IsBounded B) (hArea : 0<volume.real B) (m : ℕ) :
    cond (boundedWindowBarycenterPoissonObservationLaw B hBb:Measure BarycenterObservation)
      {p | orientedObservationSpectralCount p=m}=
        (boundedWindowBarycenterFixedCountLaw B hBb m:Measure BarycenterObservation) := by
  let Q := (boundedWindowBarycenterPoissonSampleLaw B hBb:Measure (PoissonIIDSample (ℂ×ℝ)))
  let F := barycenterPoissonObservation
  let E := {p | orientedObservationSpectralCount p=m}
  have hF : Measurable F := continuous_barycenterPoissonObservation.measurable
  have hE : MeasurableSet E := measurableSet_eq_fun measurable_orientedObservationSpectralCount measurable_const
  have hP : MeasurePreserving F Q (boundedWindowBarycenterPoissonObservationLaw B hBb:Measure BarycenterObservation) :=
    ⟨hF,rfl⟩
  have he : F ⁻¹' E={p | p.1=m} := by
    ext p
    change orientedObservationSpectralCount (barycenterPoissonObservation p)=m ↔ p.1=m
    rw [orientedObservationSpectralCount_barycenterPoissonObservation]
  have hPos : 0<Q.real {p | p.1=m} := by
    rw [boundedWindowBarycenterPoissonSampleLaw_real_count hBb m]
    exact poissonMeasure_real_singleton_pos m (by exact hArea)
  have hMass : Q {p | p.1=m}≠0 := fun h ↦ hPos.ne' (by rw [measureReal_def,h,ENNReal.toReal_zero])
  change cond (boundedWindowBarycenterPoissonObservationLaw B hBb:Measure BarycenterObservation) E=_
  rw [← cond_map_of_measurePreserving hP hE,he]
  rw [← conditionedObservationLaw_toMeasure_of_ne_zero Q hF hMass,
    conditionedPoissonBarycenterObservationLaw_eq_fixedCount hBb hArea m]

namespace MarkedPoissonSample

theorem orientedObservationSpectralCount_boundedWindowObservation (x : State)
    {B : Set ℂ} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) :
    orientedObservationSpectralCount (boundedWindowObservation B hBb x)=spectralWindowCount B x := by
  let F := orientedSpectralWindow false B univ
  let T := orientedSpectralWindow true B univ
  let C := (fun p : OrientedBarycenterPoint ↦ p.2.1) ⁻¹' B
  have hSplit : C=F∪T := by
    ext p
    rcases p with ⟨b,w,t⟩
    cases b <;> simp [C,F,T,orientedSpectralWindow,barycenterRectangle]
  have hDis : Disjoint F T := by
    apply Set.disjoint_left.mpr
    intro p hp hq
    have ha : p.1=false := hp.1
    have hb : p.1=true := hq.1
    exact Bool.false_ne_true (ha.symm.trans hb)
  have hMeasT : MeasurableSet T := measurableSet_orientedSpectralWindow true hB MeasurableSet.univ
  have hRead (b : Bool) : (configuration x).measure.real (orientedSpectralWindow b B univ)=
      (spectralWindowCount B x:ℝ) := by
    rw [measureReal_def,measure_orientedSpectralWindow x b hB MeasurableSet.univ (fun _ _ ↦ mem_univ _)]
    exact (spectralWindowCount_cast_eq_atoms_real hB hBb x).symm
  have hBRadius := (exists_nat_spectralWindow_bound hBb).choose_spec
  let k := (exists_nat_spectralWindow_bound hBb).choose
  have hBound : (atoms x) (spectralBall k)≠∞ := by
    rw [atoms_spectralBall_eq_finsetSum]
    exact ENNReal.sum_ne_top.mpr fun m _ ↦
      measure_ne_top ((MarkedPoissonAnnulus.atoms m (x m)).finiteMeasure:Measure OrientedBarycenterPoint) _
  have hF : (atoms x) F≠∞ := ne_top_of_le_ne_top hBound (measure_mono (fun _ hp ↦ hBRadius hp.2.1))
  have hT : (atoms x) T≠∞ := ne_top_of_le_ne_top hBound (measure_mono (fun _ hp ↦ hBRadius hp.2.1))
  have hMass : ((boundedWindowObservation B hBb x).finiteMeasure:Measure OrientedBarycenterPoint).real univ=
      (spectralWindowCount B x:ℝ)+(spectralWindowCount B x:ℝ) := by
    rw [measure_boundedWindowObservation x hB hBb,measureReal_def,Measure.restrict_apply_univ]
    change (atoms x).real C=_
    rw [hSplit,measureReal_union hDis hMeasT hF hT]
    exact congrArg₂ (·+·) (hRead false) (hRead true)
  rw [orientedObservationSpectralCount,hMass,← two_mul,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ)≠0),
    Nat.floor_natCast]

theorem map_cond_law_boundedWindowObservationPair_of_areaDisjoint {B D : Set ℂ}
    (hB : MeasurableSet B) (hD : MeasurableSet D) (hBb : Bornology.IsBounded B)
    (hDb : Bornology.IsBounded D) (hArea : 0<volume.real B) (hDis : volume (B∩D)=0) (m : ℕ) :
    (cond law (poissonSpectralCountEvent B m)).map
        (fun x ↦ (boundedWindowObservation B hBb x,boundedWindowObservation D hDb x))=
      (boundedWindowBarycenterFixedCountLaw B hBb m:Measure BarycenterObservation).prod
        (boundedWindowBarycenterPoissonObservationLaw D hDb:Measure BarycenterObservation) := by
  let P := (boundedWindowBarycenterPoissonObservationLaw B hBb:Measure BarycenterObservation)
  let Q := (boundedWindowBarycenterPoissonObservationLaw D hDb:Measure BarycenterObservation)
  let F (x : State) := (boundedWindowObservation B hBb x,boundedWindowObservation D hDb x)
  let E := {p | orientedObservationSpectralCount p=m}
  have hF : Measurable F := (measurable_boundedWindowObservation hB hBb).prodMk
    (measurable_boundedWindowObservation hD hDb)
  have hE : MeasurableSet E := measurableSet_eq_fun measurable_orientedObservationSpectralCount measurable_const
  have hMP : MeasurePreserving F law (P.prod Q) :=
    ⟨hF,congrArg ProbabilityMeasure.toMeasure
      (boundedWindowObservationPairLaw_eq_prod_of_areaDisjoint hB hD hBb hDb hDis)⟩
  have he : poissonSpectralCountEvent B m=F ⁻¹' (Prod.fst ⁻¹' E) := by
    ext x
    change spectralWindowCount B x=m ↔ orientedObservationSpectralCount (boundedWindowObservation B hBb x)=m
    rw [orientedObservationSpectralCount_boundedWindowObservation x hB hBb]
  change (cond law (poissonSpectralCountEvent B m)).map F=_
  rw [he,cond_map_of_measurePreserving hMP (measurable_fst hE),cond_prod_preimage_fst]
  rw [show cond P E=(boundedWindowBarycenterFixedCountLaw B hBb m:Measure BarycenterObservation) from
    cond_boundedWindowBarycenterPoissonObservationLaw hBb hArea m]

end MarkedPoissonSample

end NHBandPoisson
