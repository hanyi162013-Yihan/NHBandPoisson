module

public import NHBandPoisson.TranslatedBorelWindowCountLimit
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! Counts of the planar Poisson sample are uniformly tight under
arbitrary translations of finitely many bounded Borel windows. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal BigOperators

namespace NHBandPoisson.PlanarPoissonSample

variable {I : Type*} [Fintype I]

theorem borelWindowCountVectorLaw_real_gt_le {B : I → Set ℂ}
    (hB : ∀ i,MeasurableSet (B i)) (hBb : ∀ i,Bornology.IsBounded (B i)) (i : I) (M : ℕ) :
    (borelWindowCountVectorLaw B).real {k | M<k i}≤volume.real (B i)/((M+1:ℕ):ℝ) := by
  let T : Set State := {x | ((M+1:ℕ):ℝ≥0∞)≤atoms x (B i)}
  have hPre : (fun x : State ↦ fun j ↦ ⌊(atoms x (B j)).toReal⌋₊) ⁻¹' {k : I→ℕ | M<k i}=T := by
    ext x
    obtain ⟨n,hn⟩ := exists_nat_atoms_apply_of_bounded x (hB i) (hBb i)
    change M<⌊(atoms x (B i)).toReal⌋₊ ↔ ((M+1:ℕ):ℝ≥0∞)≤atoms x (B i)
    rw [hn,ENNReal.toReal_natCast,Nat.floor_natCast,Nat.cast_le]
    exact Nat.succ_le_iff.symm
  have hMap : borelWindowCountVectorLaw B {k | M<k i}=law T := by
    unfold borelWindowCountVectorLaw
    rw [Measure.map_apply (measurable_borelWindowCountVector hB) MeasurableSet.of_discrete]
    exact congrArg (fun S : Set State ↦ law S) hPre
  have hMarkov := mul_meas_ge_le_lintegral (μ:=law) (measurable_atoms_apply (hB i)) ((M+1:ℕ):ℝ≥0∞)
  rw [lintegral_atoms_apply (hB i)] at hMarkov
  have hVol : (volume : Measure ℂ) (B i)≠∞ :=
    measure_ne_top_of_subset subset_closure (hBb i).isCompact_closure.measure_lt_top.ne
  have h := ENNReal.toReal_mono hVol hMarkov
  rw [ENNReal.toReal_mul,ENNReal.toReal_natCast] at h
  rw [measureReal_def,hMap]
  have hDen : 0<((M+1:ℕ):ℝ) := by positivity
  exact (le_div_iff₀ hDen).mpr (by simpa only [measureReal_def,mul_comm] using h)

def countVectorBox (M : ℕ) : Finset (I→ℕ) :=
  (finite_range (fun k : I→Fin (M+1) ↦ fun i ↦ (k i).val)).toFinset

private theorem mem_countVectorBox (M : ℕ) (k : I→ℕ) :
    k∈countVectorBox M ↔ ∀ i,k i≤M := by
  unfold countVectorBox
  rw [Finite.mem_toFinset]
  constructor
  · rintro ⟨j,rfl⟩ i
    exact Nat.le_of_lt_succ (j i).isLt
  · intro hk
    exact ⟨fun i ↦ ⟨k i,Nat.lt_succ_of_le (hk i)⟩,rfl⟩

theorem borelWindowCountVectorLaw_real_compl_box_le {B : I → Set ℂ}
    (hB : ∀ i,MeasurableSet (B i)) (hBb : ∀ i,Bornology.IsBounded (B i)) (M : ℕ) :
    (borelWindowCountVectorLaw B).real ((countVectorBox M : Finset (I→ℕ)) : Set (I→ℕ))ᶜ≤
      (∑ i,volume.real (B i))/((M+1:ℕ):ℝ) := by
  have he : ((countVectorBox M : Finset (I→ℕ)) : Set (I→ℕ))ᶜ=⋃ i,{k : I→ℕ | M<k i} := by
    ext k
    simp [mem_countVectorBox,not_forall,not_le]
  rw [he,Finset.sum_div]
  exact (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun i _ ↦
    borelWindowCountVectorLaw_real_gt_le hB hBb i M)

theorem translatedBorelWindowCountVectorLaws_uniformlyTight {B : I→Set ℂ}
    (hB : ∀ i,MeasurableSet (B i)) (hBb : ∀ i,Bornology.IsBounded (B i)) (a : ℕ→I→ℂ)
    (ε : ℝ) (hε : 0<ε) :
    ∃ K : Finset (I→ℕ),∀ n,
      (borelWindowCountVectorLaw (fun i ↦ translatedWindow (a n i) (B i))).real (K:Set (I→ℕ))ᶜ≤ε := by
  obtain ⟨M,hM⟩ := exists_nat_gt ((∑ i,volume.real (B i))/ε)
  refine ⟨countVectorBox M,?_⟩
  intro n
  have hUb (i : I) : Bornology.IsBounded (translatedWindow (a n i) (B i)) := by
    obtain ⟨J,_,hJ⟩ := (hBb i).subset_ball_lt 0 (0:ℂ)
    exact isBounded_closedBall.subset (translatedWindow_subset_closedBall (hJ.trans ball_subset_closedBall)
      (le_refl (J+‖a n i‖)))
  have hUB (i : I) : MeasurableSet (translatedWindow (a n i) (B i)) :=
    measurableSet_translatedWindow _ (hB i)
  refine (borelWindowCountVectorLaw_real_compl_box_le hUB hUb M).trans ?_
  simp only [measureReal_def,volume_translatedWindow _ (hB _)]
  apply (div_le_iff₀ (by positivity)).mpr
  have h := (div_lt_iff₀ hε).mp hM
  simp only [measureReal_def] at h
  push_cast
  nlinarith only [h,hε]

end NHBandPoisson.PlanarPoissonSample
