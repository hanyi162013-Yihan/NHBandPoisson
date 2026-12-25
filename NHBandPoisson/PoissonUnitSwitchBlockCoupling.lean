module

public import NHBandPoisson.PoissonLineSwitchIndependentWindows
public import NHBandPoisson.PoissonLineSwitchUnitCounts

/-! Each finite family of nearby unit windows can be localized inside
one union of disks. Separate families then have independent localized
readouts with an explicit probability of agreement. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal

namespace NHBandPoisson.PlanarPoissonSample

open FinitePlanarPoisson (stateLaw restrictState)

def poissonUnitBlockDisk {J : Type*} (a : J → ℝ) (R : ℝ) : Set ℂ :=
  ⋃ j, ball (a j:ℂ) (R+2)

theorem measurableSet_poissonUnitBlockDisk {J : Type*} [Finite J] (a : J → ℝ) (R : ℝ) :
    MeasurableSet (poissonUnitBlockDisk a R) := MeasurableSet.iUnion fun _ ↦ measurableSet_ball

theorem isBounded_poissonUnitBlockDisk {J : Type*} [Finite J] (a : J → ℝ) (R : ℝ) :
    Bornology.IsBounded (poissonUnitBlockDisk a R) := Bornology.isBounded_iUnion.mpr fun _ ↦ isBounded_ball

def finiteRestrictedUnitSwitchCount (a R : ℝ) (q : FinitePlanarPoisson.State) : ℕ :=
  ⌊(finiteLocalLineSwitchMeasure a 1 (restrictState (ball (a:ℂ) (R+2)) q) univ).toReal⌋₊

theorem measurable_finiteRestrictedUnitSwitchCount (a R : ℝ) :
    Measurable (finiteRestrictedUnitSwitchCount a R) :=
  Nat.measurable_floor.comp (((Measure.measurable_coe MeasurableSet.univ).comp
    ((measurable_finiteLocalLineSwitchMeasure a 1).comp
      (FinitePlanarPoisson.measurable_restrictState measurableSet_ball))).ennreal_toReal)

theorem exists_poissonUnitSwitchDependentBlocksCoupling {I : Type*} [Fintype I]
    {J : I → Type*} [∀ i, Fintype (J i)] (a : ∀ i, J i → ℝ) {R : ℝ} (_hR : 0 ≤ R)
    (hSep : ∀ i j, i ≠ j → ∀ (k : J i) (l : J j), 2*(R+2) ≤ dist (a i k) (a j l)) :
    let D i := poissonUnitBlockDisk (a i) R
    let ν := Measure.pi (fun i ↦ stateLaw (volume.restrict (D i)))
    ∃ P : Measure (State × (I → FinitePlanarPoisson.State)),
      P.map Prod.fst = law ∧ P.map Prod.snd = ν ∧
      ∀ᵐ p ∂P, ∀ i k, 0 < borelWindowCount (ball (a i k:ℂ) R) p.1 →
        poissonUnitSwitchCount (a i k) p.1 = finiteRestrictedUnitSwitchCount (a i k) R (p.2 i) := by
  intro D ν
  have hDis : Pairwise (fun i j ↦ Disjoint (D i) (D j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro z hi hj
    obtain ⟨k,hk⟩ := mem_iUnion.mp hi
    obtain ⟨l,hl⟩ := mem_iUnion.mp hj
    have hSep' := hSep i j hij k l
    rw [← Complex.isometry_ofReal.dist_eq] at hSep'
    exact Set.disjoint_left.mp (ball_disjoint_ball (by linarith only [hSep'])) hk hl
  obtain ⟨P,hP,hQ,hCfg⟩ := exists_independentPoissonRestrictionCoupling D
    (fun i ↦ measurableSet_poissonUnitBlockDisk (a i) R)
    (fun i ↦ isBounded_poissonUnitBlockDisk (a i) R)
    (fun i j hij ↦ by rw [(hDis hij).inter_eq,measure_empty])
  let π : MeasurePreserving Prod.fst P law := ⟨measurable_fst,hP⟩
  refine ⟨P,hP,hQ,?_⟩
  filter_upwards [hCfg,π.quasiMeasurePreserving.ae (ae_distinct_radialSpectralPoint_distances 0),
    π.quasiMeasurePreserving.ae ae_atoms_eq_sum_radialSpectralPoint,
    π.quasiMeasurePreserving.ae ae_poissonLineSwitchObservation_measure_eq_count] with p hC hRad hAtoms hObs
  intro i k hHit
  let B := ball (a i k:ℂ) (R+2)
  let q := restrictState B (p.2 i)
  have hB : MeasurableSet B := measurableSet_ball
  have hSub : B ⊆ D i := subset_iUnion (fun k ↦ ball (a i k:ℂ) (R+2)) k
  have hCfg' : (FinitePlanarPoisson.configuration q).measure = (atoms p.1).restrict B := by
    rw [FinitePlanarPoisson.measure_configuration_restrictState hB,hC i,
      Measure.restrict_restrict hB,inter_eq_left.mpr hSub]
  have hLocal := localLineSwitchMeasure_eq_of_restricted_disk p.1 q (a i k) 1 R zero_le_one
    hRad hAtoms hObs (by simpa only [mul_one] using hCfg')
    (exists_radialSpectralPoint_mem_ball_of_count_pos p.1 (a i k:ℂ) R hAtoms hHit)
  have hCount := congrArg (fun M : Measure ℝ ↦ ⌊(M univ).toReal⌋₊) hLocal
  simpa only [poissonLocalLineSwitchMeasure,Measure.restrict_apply_univ,poissonUnitSwitchCount,
    poissonLineSwitchCount,finiteRestrictedUnitSwitchCount] using hCount

theorem exists_poissonUnitSwitchBlocksCoupling {I J : Type*} [Fintype I] [Fintype J]
    (a : I → J → ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hSep : ∀ i j, i ≠ j → ∀ k l, 2*(R+2) ≤ dist (a i k) (a j l)) :
    let D i := poissonUnitBlockDisk (a i) R
    let ν := Measure.pi (fun i ↦ stateLaw (volume.restrict (D i)))
    ∃ P : Measure (State × (I → FinitePlanarPoisson.State)),
      P.map Prod.fst = law ∧ P.map Prod.snd = ν ∧
      ∀ᵐ p ∂P, ∀ i k, 0 < borelWindowCount (ball (a i k:ℂ) R) p.1 →
        poissonUnitSwitchCount (a i k) p.1 = finiteRestrictedUnitSwitchCount (a i k) R (p.2 i) :=
  exists_poissonUnitSwitchDependentBlocksCoupling (J:=fun _ ↦ J) a hR hSep

theorem real_some_poissonUnitDisk_empty_le {I J : Type*} [Fintype I] [Fintype J]
    (a : I → J → ℝ) {R : ℝ} (hR : 0 ≤ R) :
    law.real {p | ∃ i k, borelWindowCount (ball (a i k:ℂ) R) p = 0} ≤
      (Fintype.card I:ℝ)*(Fintype.card J:ℝ)*Real.exp (-(Real.pi*R^2)) := by
  have he : {p | ∃ i k, borelWindowCount (ball (a i k:ℂ) R) p = 0} =
      ⋃ i : I × J, {p | borelWindowCount (ball (a i.1 i.2:ℂ) R) p = 0} := by
    ext p
    simp only [mem_ofPred_eq,mem_iUnion,Prod.exists]
  rw [he]
  apply (measureReal_iUnion_fintype_le _).trans
  simp only [real_borelWindowCount_ball_zero _ hR,Finset.sum_const,Finset.card_univ,Fintype.card_prod,
    nsmul_eq_mul,Nat.cast_mul]
  rfl

end NHBandPoisson.PlanarPoissonSample
