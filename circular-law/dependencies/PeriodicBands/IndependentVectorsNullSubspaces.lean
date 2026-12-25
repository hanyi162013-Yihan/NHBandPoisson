module

public import PeriodicBands.StandardGaussianSubspaceNull
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! # Independent continuous-subspace sampling gives actual full-rank finite frames -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory Module
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]

theorem finite_linearIndependent_measurableSet (r : ℕ) :
    MeasurableSet {v : Fin r → E | LinearIndependent ℂ v} := by
  have hGram : Continuous (fun v : Fin r → E => Matrix.gram ℂ v) := by
    unfold Matrix.gram
    fun_prop
  have hZero : MeasurableSet {v : Fin r → E | (Matrix.gram ℂ v).det = 0} :=
    measurableSet_eq_fun (by fun_prop) measurable_const
  convert hZero.compl using 1
  ext v
  exact Matrix.det_gram_ne_zero_iff_linearIndependent.symm

theorem finite_independent_vectors_of_null_proper_subspaces
    (ν : Measure E) [IsProbabilityMeasure ν]
    (hNull : ∀ V : Submodule ℂ E, V ≠ ⊤ → ν (V : Set E) = 0) :
    ∀ r : ℕ, r ≤ finrank ℂ E → ∀ᵐ v ∂(Measure.pi (fun _ : Fin r => ν)), LinearIndependent ℂ v := by
  intro r
  induction r with
  | zero =>
    intro hr
    exact ae_of_all _ (fun v => linearIndependent_empty_type)
  | succ r ih =>
    intro hr
    let μOld := Measure.pi (fun _ : Fin r => ν)
    have hOld := ih (by omega)
    have hCons : Measurable (fun p : (Fin r → E) × E => (Fin.cons p.2 p.1 : Fin (r + 1) → E)) := by
      apply Measurable.of_eval
      intro i
      cases i using Fin.cases with
      | zero => exact measurable_snd
      | succ k => exact (measurable_pi_apply k).comp measurable_fst
    have hSet : MeasurableSet {p : (Fin r → E) × E | LinearIndependent ℂ ((Fin.cons p.2 p.1 : Fin (r + 1) → E))} :=
      hCons (finite_linearIndependent_measurableSet (r + 1))
    have hJoint : ∀ᵐ p ∂(μOld.prod ν), LinearIndependent ℂ ((Fin.cons p.2 p.1 : Fin (r + 1) → E)) := by
      apply (Measure.ae_prod_iff_ae_ae hSet).mpr
      filter_upwards [hOld] with v hv
      have hProper : Submodule.span ℂ (Set.range v) ≠ ⊤ := by
        intro h
        have hDim := finrank_span_eq_card hv
        rw [h, finrank_top] at hDim
        simp only [Fintype.card_fin] at hDim
        omega
      have hFresh : ∀ᵐ x ∂ν, x ∉ Submodule.span ℂ (Set.range v) := by
        rw [ae_iff]
        have hSetEq : {x : E | ¬ x ∉ Submodule.span ℂ (Set.range v)} =
            (Submodule.span ℂ (Set.range v) : Set E) := by ext x; simp
        rw [hSetEq]
        exact hNull (Submodule.span ℂ (Set.range v)) hProper
      exact hFresh.mono (fun x hx => linearIndependent_finCons.mpr ⟨hv, hx⟩)
    have hSplit := (Measure.measurePreserving_swap (μ := ν) (ν := μOld)).comp
      (measurePreserving_piFinSuccAbove (fun _ : Fin (r + 1) => ν) 0)
    have hPull := hSplit.quasiMeasurePreserving.ae hJoint
    filter_upwards [hPull] with v hv
    change LinearIndependent ℂ (Fin.cons (v 0) (fun i => v (Fin.succAbove 0 i))) at hv
    rw [Fin.succAbove_zero] at hv
    change LinearIndependent ℂ (Fin.cons (v 0) (Fin.tail v)) at hv
    rwa [Fin.cons_self_tail] at hv

theorem standard_complex_gaussian_columns_independent_ae {d r : ℕ} (hr : r ≤ d) :
    ∀ᵐ x ∂(Measure.pi (fun _ : Fin r => standardComplexGaussian d)), LinearIndependent ℂ x := by
  apply finite_independent_vectors_of_null_proper_subspaces (standardComplexGaussian d)
    (fun V hV => standard_complex_gaussian_proper_subspace_null V hV) r
  simpa using hr

end PeriodicBands
