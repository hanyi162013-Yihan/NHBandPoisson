module

public import NHBandPoisson.PeriodicEigenlineBlockProfile

/-! Probability measures on the block interval as compact metric marks. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Matrix

namespace NHBandPoisson

abbrev BlockProfileMark := LevyProkhorov BlockProfile

instance : MeasurableSpace BlockProfileMark := borel _

instance : BorelSpace BlockProfileMark := ⟨rfl⟩

instance : CompactSpace BlockProfileMark :=
  (LevyProkhorov.probabilityMeasureHomeomorph (Ω := BlockLocation)).compactSpace

def blockDiracMark (t : ℝ) : BlockProfileMark :=
  LevyProkhorov.ofMeasure (locationDirac (unitBlockLocation t))

theorem lipschitzWith_blockDiracMark : LipschitzWith 1 blockDiracMark := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change levyProkhorovDist (Measure.dirac (unitBlockLocation x)) (Measure.dirac (unitBlockLocation y)) ≤ _
  simpa using (levyProkhorovDist_locationDirac_le _ _).trans (dist_unitBlockLocation_le x y)

theorem continuous_blockDiracMark : Continuous blockDiracMark :=
  lipschitzWith_blockDiracMark.continuous

theorem continuous_finiteLocationProfile {I A : Type*} [Fintype I] [TopologicalSpace A]
    (x : I → BlockLocation) (w : A → I → ℝ) (hw : ∀ a i, 0 ≤ w a i)
    (hSum : ∀ a, ∑ i, w a i = 1) (hW : ∀ i, Continuous fun a ↦ w a i) :
    Continuous (fun a ↦ finiteLocationProfile x (w a) (hw a) (hSum a)) := by
  apply ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr
  intro f
  have he (a : A) :
      (∫ t, f t ∂(finiteLocationProfile x (w a) (hw a) (hSum a)).toMeasure) =
        ∑ i, w a i * f (x i) := by
    change (∫ t, f t ∂(∑ i, ENNReal.ofReal (w a i) • Measure.dirac (x i))) = _
    rw [integral_finsetSum_measure (fun i _ ↦ (f.integrable _).smul_measure ENNReal.ofReal_ne_top)]
    simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw a _), smul_eq_mul]
  simp_rw [he]
  exact continuous_finsetSum _ fun i _ ↦ (hW i).mul continuous_const

def orderedRightLineBlockProfileMark {W L : ℕ} (A : BandMatrix W L)
    (j : Fin (Fintype.card (Site W L))) : BlockProfileMark :=
  LevyProkhorov.ofMeasure (orderedRightLineBlockProfile A j)

theorem measurable_orderedRightLineBlockProfileMark {W L : ℕ} (j : Fin (Fintype.card (Site W L))) :
    Measurable (fun A : BandMatrix W L ↦ orderedRightLineBlockProfileMark A j) := by
  classical
  let S := {A : BandMatrix W L | A.charpoly.Separable}
  let P := BandMatrix W L
  let x (b : Fin L) : BlockLocation := ⟨blockCoordinate b, blockCoordinate_mem_unitInterval b⟩
  let T := {Q : P | (∀ b, 0 ≤ markedBlockMass Q b) ∧ (∑ b, markedBlockMass Q b) = 1}
  let F (Q : T) : BlockProfile :=
    finiteLocationProfile x (markedBlockMass Q.val) Q.property.1 Q.property.2
  have hF : Continuous F := continuous_finiteLocationProfile x (fun Q : T ↦ markedBlockMass Q.val)
    (fun Q ↦ Q.property.1) (fun Q ↦ Q.property.2)
    (fun b ↦ (continuous_markedBlockMass b).comp continuous_subtype_val)
  let G (A : S) : T := ⟨orderedRightLine A.val j,
    fun b ↦ (markedBlockMass_orderedRightLine_nonneg_le_one A.val j b).1,
    sum_markedBlockMass_orderedRightLine_eq_one A.property j⟩
  have hG : Measurable G := ((measurable_orderedRightLine j).comp measurable_subtype_coe).subtype_mk
  have hFG : Measurable (fun A : S ↦ (LevyProkhorov.ofMeasure (F (G A)) : BlockProfileMark)) :=
    ((LevyProkhorov.probabilityMeasureHomeomorph (Ω := BlockLocation)).continuous.comp hF).measurable.comp hG
  have he : (fun A : BandMatrix W L ↦ orderedRightLineBlockProfileMark A j) =
      fun A ↦ if h : A ∈ S then LevyProkhorov.ofMeasure (F (G ⟨A, h⟩)) else blockDiracMark 0 := by
    funext A
    by_cases h : A.charpoly.Separable
    · have hS : A ∈ S := h
      rw [dite_eq_left hS, orderedRightLineBlockProfileMark, orderedRightLineBlockProfile, dite_eq_left h]
    · have hS : A ∉ S := h
      rw [dite_eq_right hS, orderedRightLineBlockProfileMark, orderedRightLineBlockProfile, dite_eq_right h]
      rfl
  rw [he]
  exact hFG.dite measurable_const measurableSet_charpoly_separable

def periodicProfileMark {W L : ℕ} (b : Bool) (A : BandMatrix W L)
    (j : Fin (Fintype.card (Site W L))) : BlockProfileMark :=
  LevyProkhorov.ofMeasure (periodicLocationBlockProfile b A j)

theorem measurable_periodicProfileMark {W L : ℕ} (b : Bool) (j : Fin (Fintype.card (Site W L))) :
    Measurable (fun A : BandMatrix W L ↦ periodicProfileMark b A j) := by
  cases b
  · exact measurable_orderedRightLineBlockProfileMark j
  · exact (measurable_orderedRightLineBlockProfileMark j).comp (continuous_adjoint W L).measurable

theorem dist_periodicProfileMark_dirac {W L : ℕ} (b : Bool) (A : BandMatrix W L)
    (j : Fin (Fintype.card (Site W L))) (t : ℝ) :
    dist (periodicProfileMark b A j) (blockDiracMark t) =
      levyProkhorovDist (periodicLocationBlockProfile b A j).toMeasure
        (Measure.dirac (unitBlockLocation t)) := rfl

end NHBandPoisson
