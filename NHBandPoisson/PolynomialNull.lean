module

public import NHBandPoisson.Model
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Topology.Algebra.MvPolynomial

/-! A nonzero polynomial of finitely many independent atomless inputs is almost
surely nonzero. This is used for the algebraic exceptional sets in Appendix A.1. -/

@[expose] public section

open Filter MeasureTheory

namespace NHBandPoisson

private theorem ae_eval_ne_zero_fin
    (μ : Measure ℂ) [SigmaFinite μ] [NullSingletonClass μ]
    (n : ℕ) (p : MvPolynomial (Fin n) ℂ) (hp : p ≠ 0) :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin n ↦ μ), MvPolynomial.eval x p ≠ 0 := by
  classical
  induction n with
  | zero =>
    let e := MvPolynomial.isEmptyRingEquiv ℂ (Fin 0)
    have h := e.symm_apply_apply p
    change e.symm (e p) = p at h
    rw [MvPolynomial.isEmptyRingEquiv_symm_apply] at h
    have hp' : e p ≠ 0 := fun hzero ↦ hp (e.map_eq_zero_iff.mp hzero)
    exact Eventually.of_forall fun x ↦ by rwa [← h, MvPolynomial.eval_C]
  | succ n ih =>
    let q := MvPolynomial.finSuccEquiv ℂ n p
    have hq : q ≠ 0 := fun h ↦ hp ((MvPolynomial.finSuccEquiv ℂ n).map_eq_zero_iff.mp h)
    have hcoeff : q.coeff q.natDegree ≠ 0 := by
      rw [← Polynomial.leadingCoeff]
      exact Polynomial.leadingCoeff_ne_zero.mpr hq
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℂ) 0
    have hequiv (y : ℂ × (Fin n → ℂ)) : e.symm y = Fin.cons y.1 y.2 := by
      ext i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      · simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have hm : MeasurableSet {y : ℂ × (Fin n → ℂ) |
        MvPolynomial.eval (e.symm y) p ≠ 0} :=
      (measurableSet_eq_fun (p.continuous_eval.measurable.comp e.symm.measurable)
        measurable_const).compl
    have ha : ∀ᵐ y ∂μ.prod (Measure.pi fun _ : Fin n ↦ μ),
        MvPolynomial.eval (e.symm y) p ≠ 0 := by
      apply (Measure.ae_prod_iff_ae_ae hm).2
      apply (Measure.ae_ae_comm hm).2
      filter_upwards [ih (q.coeff q.natDegree) hcoeff] with x hx
      let r := q.map (MvPolynomial.eval x)
      have hr : r ≠ 0 := by
        intro hz
        apply hx
        simpa only [r, Polynomial.coeff_map, Polynomial.coeff_zero] using
          congrArg (fun r : Polynomial ℂ ↦ r.coeff q.natDegree) hz
      have hroot := r.roots.toFinset.finite_toSet.countable.ae_notMem μ
      filter_upwards [hroot] with z hz
      rw [hequiv, MvPolynomial.eval_eq_eval_mv_eval']
      intro hz'
      exact hz (Multiset.mem_toFinset.2 ((Polynomial.mem_roots hr).2 hz'))
    have he : MeasurePreserving e (Measure.pi fun _ : Fin (n + 1) ↦ μ)
        (μ.prod (Measure.pi fun _ : Fin n ↦ μ)) :=
      measurePreserving_piFinSuccAbove (fun _ ↦ μ) 0
    simpa only [MeasurableEquiv.symm_apply_apply] using he.quasiMeasurePreserving.ae ha

/-- Polynomial exceptional sets are null under finite products of an atomless law. -/
theorem ae_eval_ne_zero_pi {ι : Type*} [Fintype ι]
    (μ : Measure ℂ) [SigmaFinite μ] [NullSingletonClass μ]
    (p : MvPolynomial ι ℂ) (hp : p ≠ 0) :
    ∀ᵐ x ∂Measure.pi (fun _ : ι ↦ μ), MvPolynomial.eval x p ≠ 0 := by
  classical
  let e := Fintype.equivFin ι
  let q := MvPolynomial.rename e p
  have hq : q ≠ 0 := by
    intro h
    apply hp
    exact MvPolynomial.rename_injective _ e.injective (by simpa [q] using h)
  have he := measurePreserving_piCongrLeft (fun _ : Fin (Fintype.card ι) ↦ μ) e
  filter_upwards [he.quasiMeasurePreserving.ae (ae_eval_ne_zero_fin μ _ q hq)] with x hx
  rw [show q = MvPolynomial.rename e p from rfl, MvPolynomial.eval_rename] at hx
  simpa only [Function.comp_def, MeasurableEquiv.piCongrLeft_apply_apply] using hx

theorem entryLaw_nullSingletonClass {W : ℕ} (hW : 0 < W) :
    NullSingletonClass (entryLaw W) := by
  let g := ProbabilityTheory.gaussianReal 0 ((6 * (W : NNReal))⁻¹)
  have hvar : (6 * (W : NNReal))⁻¹ ≠ 0 := by positivity
  let : NullSingletonClass g := ProbabilityTheory.nullSingletonClass_gaussianReal hvar
  refine ⟨fun z ↦ ?_⟩
  change ((g.prod g).map Complex.equivRealProdCLM.symm) {z} = 0
  rw [Measure.map_apply Complex.equivRealProdCLM.symm.continuous.measurable
    (measurableSet_singleton z)]
  have he : (⇑Complex.equivRealProdCLM.symm) ⁻¹' {z} = {Complex.equivRealProdCLM z} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact Complex.equivRealProdCLM.symm_apply_eq
  rw [he, measure_singleton]

end NHBandPoisson
