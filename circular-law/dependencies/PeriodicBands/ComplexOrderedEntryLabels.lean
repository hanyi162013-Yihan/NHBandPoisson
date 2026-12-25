module

public import PeriodicBands.ComplexFlatEntryMoments
public import PeriodicBands.OriginalHybridEntryLaw
public import PeriodicBands.MaskedComplexEntryCoupling

/-! # Complex independent labels and all entrywise hybrid masks have their exact product marginals -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory EllipticLaw EllipticLaw.Section4
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def orderedComplexLabels {I : Type*} {N : ℕ} (e : Fin N ≃ I) (x : Fin N → ℂ) : I → ℂ :=
  fun i => x (e.symm i)

theorem orderedComplexLabels_measurePreserving {I : Type*} [Fintype I] {N : ℕ}
    (laws : I → CenteredUnitLaw) (e : Fin N ≃ I) :
    MeasurePreserving (orderedComplexLabels e) (Measure.pi (fun i => (laws (e i)).law))
      (Measure.pi (fun i => (laws i).law)) := by
  have h := independent_coordinate_restriction_measurePreserving
    (fun i : Fin N => (laws (e i)).law) e.symm e.symm.injective
  change MeasurePreserving (fun x : Fin N → ℂ => fun i => x (e.symm i))
    (Measure.pi (fun i => (laws (e i)).law)) (Measure.pi (fun i => (laws i).law))
  simpa only [Equiv.apply_symm_apply] using h

theorem orderedComplexLabels_update {I : Type*} [DecidableEq I] {N : ℕ}
    (e : Fin N ≃ I) (x : Fin N → ℂ) (j : Fin N) (u : ℂ) :
    orderedComplexLabels e (Function.update x j u) =
      Function.update (orderedComplexLabels e x) (e j) u := by
  funext i
  by_cases hi : i = e j
  · subst i
    simp only [orderedComplexLabels, Equiv.symm_apply_apply, Function.update_self]
  · have hSymm : e.symm i ≠ j := by
      intro h
      exact hi (by simpa only [Equiv.apply_symm_apply] using congrArg e h)
    simp only [orderedComplexLabels, Function.update_of_ne hSymm, Function.update_of_ne hi]

theorem complex_coupled_prefix_measurePreserving {N : ℕ}
    (L G : Fin N → CenteredUnitLaw) (k : ℕ) :
    MeasurePreserving (coupledPrefix (fun _ => Prod.fst) (fun _ => Prod.snd) k)
      (Measure.pi (fun i => (L i).law.prod (G i).law))
      (Measure.pi (fun i => (maskedComplexEntryLaw L G (fun i => i.val < k) i).law)) := by
  have hFun : coupledPrefix (fun _ => Prod.fst) (fun _ => Prod.snd) k =
      maskedComplexCoupledReadout (fun i : Fin N => i.val < k) := by
    funext x i
    simp only [coupledPrefix, maskedComplexCoupledReadout]
    by_cases hi : i.val < k <;> simp only [hi, ite_true, ite_false]
  rw [hFun]
  exact masked_complex_independent_readout_measurePreserving L G (fun i => i.val < k)

theorem complex_hybrid_regularized_log_integrable
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {N : ℕ}
    (L G : Fin N → CenteredUnitLaw) (e : Fin N ≃ ι × ι)
    (S : Matrix ι ι ℝ) (D : Matrix ι ι ℂ) {η : ℝ} (hη : 0 < η) (k : ℕ) :
    Integrable (fun x => regularizedLogDet (complexVarianceProfileMatrix S D (orderedComplexLabels e
      (coupledPrefix (fun _ => Prod.fst) (fun _ => Prod.snd) k x))) η)
      (Measure.pi (fun i => (L i).law.prod (G i).law)) := by
  let H := maskedComplexEntryLaw L G (fun i => i.val < k)
  have hOrder := orderedComplexLabels_measurePreserving (fun p => H (e.symm p)) e
  simp only [Equiv.symm_apply_apply] at hOrder
  have hMP := hOrder.comp (complex_coupled_prefix_measurePreserving L G k)
  simpa only [H, Equiv.symm_apply_apply, Function.comp_def] using hMP.integrable_comp_of_integrable
    (complex_regularized_log_integrable (fun p => H (e.symm p)) S D hη)

theorem ordered_complex_profile_update_eq_value
    {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (e : Fin N ≃ ι × ι) (S : Matrix ι ι ℝ) (D : Matrix ι ι ℂ) (η : ℝ)
    (x : Fin N → ℂ) (i : Fin N) (u : ℂ) :
    regularizedLogDet (complexVarianceProfileMatrix S D (orderedComplexLabels e (Function.update x i u))) η =
      complexRegularizedEntryValue (complexVarianceProfileMatrix S D
        (Function.update (orderedComplexLabels e x) (e i) 0)) η (e i).1 (e i).2
        ((Real.sqrt (S (e i).1 (e i).2) : ℂ) * u) := by
  rw [orderedComplexLabels_update]
  have h := complexVarianceProfileMatrix_update S D
    (Function.update (orderedComplexLabels e x) (e i) 0) (e i).1 (e i).2 u
  simp only [Prod.mk.eta, Function.update_idem, Function.update_self, sub_zero] at h
  unfold complexRegularizedEntryValue
  rw [h]

end PeriodicBands
