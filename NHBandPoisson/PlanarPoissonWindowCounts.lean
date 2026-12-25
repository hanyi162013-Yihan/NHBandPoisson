module

public import NHBandPoisson.PlanarPoissonLaw

/-! The constructed Poisson configurations have integer counts in
bounded windows and avoid deterministic Lebesgue-null sets. -/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal BigOperators

namespace NHBandPoisson

namespace PlanarPoissonWindow

theorem ae_positions_avoid_null (m : ℕ) {B : Set ℂ}
    (hB : MeasurableSet B) (hNull : volume B=0) :
    ∀ᵐ x : support m ∂positions m,(x:ℂ)∉B := by
  have he : ((positions m).map Subtype.val) B=0 := by
    rw [map_positions,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply hB]
    have hz : volume (B∩region m)=0 := measure_mono_null inter_subset_left hNull
    rw [hz,mul_zero]
  rw [Measure.map_apply measurable_subtype_coe hB] at he
  rw [ae_iff]
  change (positions m) {x : support m | ¬ (x:ℂ)∉B}=0
  simpa only [not_not,Set.preimage] using he

theorem ae_law_all_positions_avoid_null (m : ℕ) {B : Set ℂ}
    (hB : MeasurableSet B) (hNull : volume B=0) :
    ∀ᵐ p ∂law m,∀ i,(p.2 i:ℂ)∉B := by
  have hAll : ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ ↦ positions m),∀ i,(x i:ℂ)∉B := by
    rw [ae_all_iff]
    intro i
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ positions m) i).quasiMeasurePreserving.ae
      (ae_positions_avoid_null m hB hNull)
  unfold law
  exact Measure.quasiMeasurePreserving_snd.ae hAll

theorem atoms_apply_eq_zero_of_avoid {m : ℕ} (p : State m) {B : Set ℂ}
    (hB : MeasurableSet B) (hAvoid : ∀ i,(p.2 i:ℂ)∉B) :
    atoms p B=0 := by
  rw [atoms,Measure.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro i _
  rw [Measure.dirac_apply' _ hB,Set.indicator_of_notMem (hAvoid i)]

noncomputable def windowCount {m : ℕ} (p : State m) (B : Set ℂ) : ℕ := by
  classical
  exact ((Finset.range p.1).filter (fun i ↦ (p.2 i:ℂ)∈B)).card

theorem atoms_apply_eq_windowCount {m : ℕ} (p : State m) {B : Set ℂ}
    (hB : MeasurableSet B) :
    atoms p B=(windowCount p B:ℝ≥0∞) := by
  classical
  rw [atoms,Measure.finsetSum_apply,windowCount,Finset.card_filter,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : (p.2 i:ℂ)∈B
  · rw [Measure.dirac_apply' _ hB,Set.indicator_of_mem hi,ite_eq_left hi,Pi.one_apply,Nat.cast_one]
  · rw [Measure.dirac_apply' _ hB,Set.indicator_of_notMem hi,ite_eq_right hi,Nat.cast_zero]

end PlanarPoissonWindow

namespace PlanarPoissonSample

open PlanarPoissonWindow

theorem ae_atoms_null_of_volume_null {B : Set ℂ} (hB : MeasurableSet B) (hNull : volume B=0) :
    ∀ᵐ x ∂law,atoms x B=0 := by
  have hAll : ∀ᵐ x ∂law,∀ m i,((x m).2 i:ℂ)∉B := by
    rw [ae_all_iff]
    intro m
    exact (measurePreserving_eval_infinitePi PlanarPoissonWindow.law m).quasiMeasurePreserving.ae
      (ae_law_all_positions_avoid_null m hB hNull)
  filter_upwards [hAll] with x hx
  rw [atoms,Measure.sum_apply _ hB]
  simp only [atoms_apply_eq_zero_of_avoid _ hB (hx _),tsum_zero]

theorem atoms_apply_eq_finsetSum_of_subset_ball (x : State) (k : ℕ) {B : Set ℂ}
    (hB : MeasurableSet B) (hSub : B⊆ball (0:ℂ) k) :
    atoms x B=∑ m∈Finset.range k,PlanarPoissonWindow.atoms (x m) B := by
  rw [atoms,Measure.sum_apply _ hB]
  apply tsum_eq_sum
  intro m hm
  have hDis := disjoint_ball_support k m (by simpa using hm)
  exact atoms_apply_eq_zero_of_disjoint (x m) hB (hDis.mono_left hSub)

theorem exists_nat_atoms_apply_of_bounded (x : State) {B : Set ℂ}
    (hB : MeasurableSet B) (hBound : Bornology.IsBounded B) :
    ∃ n : ℕ,atoms x B=(n:ℝ≥0∞) := by
  obtain ⟨R,hR,hSub⟩ := hBound.subset_ball_lt 0 (0:ℂ)
  obtain ⟨k,hk⟩ := exists_nat_gt R
  refine ⟨∑ m∈Finset.range k,windowCount (x m) B,?_⟩
  rw [atoms_apply_eq_finsetSum_of_subset_ball x k hB (hSub.trans (ball_subset_ball hk.le)),Nat.cast_sum]
  exact Finset.sum_congr rfl (fun m _ ↦ atoms_apply_eq_windowCount _ hB)

end PlanarPoissonSample

end NHBandPoisson
