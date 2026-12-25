module

public import PeriodicBands.OriginalSingleEntryComparison
public import PeriodicBands.OriginalRegularizedPrefix
public import PeriodicBands.ProductExpectationReplacement

/-! # Exact original-law hybrid arrays for coordinate replacement -/

@[expose] public section
noncomputable section
open MeasureTheory Matrix
open scoped BigOperators Matrix.Norms.Elementwise
namespace PeriodicBands
open EllipticLaw
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000

def realEntryHybridLaw {N : ℕ} (L R : Fin N → RealEntryLaw) (k : ℕ) (i : Fin N) : RealEntryLaw :=
  if i.val < k then R i else L i

theorem original_coupled_prefix_measurePreserving {N : ℕ}
    (L R : Fin N → RealEntryLaw) (C : ∀ i, RealEntryCoupling (L i) (R i)) (k : ℕ) :
    MeasurePreserving (coupledPrefix (fun _ => Prod.fst) (fun _ => Prod.snd) k)
      (Measure.pi (fun i => (C i).joint)) (Measure.pi (fun i => (realEntryHybridLaw L R k i).law)) := by
  have h : ∀ i : Fin N, MeasurePreserving (fun p : ℝ × ℝ => if i.val < k then p.2 else p.1)
      (C i).joint (realEntryHybridLaw L R k i).law := by
    intro i
    by_cases hi : i.val < k
    · simpa only [hi, ite_true, realEntryHybridLaw] using (C i).snd_measurePreserving
    · simpa only [hi, ite_false, realEntryHybridLaw] using (C i).fst_measurePreserving
  exact measurePreserving_pi _ _ h

theorem orderedCoordinateBound_sum {I : Type*} [Fintype I] {N : ℕ}
    (e : Fin N ≃ I) (b : I → ℝ) :
    (∑ k ∈ Finset.range N, orderedCoordinateBound e b k) = ∑ i, b i := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [orderedCoordinateBound_atFin]
  exact e.sum_comp b

theorem original_ordered_regularized_log_integrable
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {N : ℕ}
    (laws : Fin N → RealEntryLaw) (e : Fin N ≃ ι × ι)
    (S : Matrix ι ι ℝ) (D : Matrix ι ι ℂ) {η : ℝ} (hη : 0 < η) :
    Integrable (fun y => regularizedLogDet (varianceProfileMatrix S D (orderedOriginalLabels e y)) η)
      (Measure.pi (fun i => (laws i).law)) := by
  have h := original_regularized_fixed_prefix_integrable (fun p => laws (e.symm p)) e S D hη 0 (fun _ => 0)
  simpa only [Equiv.symm_apply_apply, fixedPrefix_zero] using h

theorem original_hybrid_regularized_log_integrable
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {N : ℕ}
    (L R : Fin N → RealEntryLaw) (C : ∀ i, RealEntryCoupling (L i) (R i))
    (e : Fin N ≃ ι × ι) (S : Matrix ι ι ℝ) (D : Matrix ι ι ℂ) {η : ℝ} (hη : 0 < η) (k : ℕ) :
    Integrable (fun x => regularizedLogDet (varianceProfileMatrix S D (orderedOriginalLabels e
      (coupledPrefix (fun _ => Prod.fst) (fun _ => Prod.snd) k x))) η)
      (Measure.pi (fun i => (C i).joint)) :=
  (original_coupled_prefix_measurePreserving L R C k).integrable_comp_of_integrable
    (original_ordered_regularized_log_integrable (realEntryHybridLaw L R k) e S D hη)

theorem ordered_regularized_profile_update_eq_line
    {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (e : Fin N ≃ ι × ι) (S : Matrix ι ι ℝ) (D : Matrix ι ι ℂ) (η : ℝ)
    (x : Fin N → ℝ) (i : Fin N) (u : ℝ) :
    regularizedLogDet (varianceProfileMatrix S D (orderedOriginalLabels e (Function.update x i u))) η =
      regularizedEntryLine (varianceProfileMatrix S D (Function.update (orderedOriginalLabels e x) (e i) 0))
        η (e i).1 (e i).2 (Real.sqrt (S (e i).1 (e i).2) * u) := by
  rw [orderedOriginalLabels_update]
  have h := varianceProfileMatrix_update S D (Function.update (orderedOriginalLabels e x) (e i) 0) (e i).1 (e i).2 u
  simp only [Prod.mk.eta, Function.update_idem, Function.update_self, sub_zero] at h
  unfold regularizedEntryLine
  rw [h]

end PeriodicBands
