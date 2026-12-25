module

public import NHBandPoisson.CrossoverConeSpectralEulerSmooth
public import NHBandPoisson.Eigenvalues
public import Mathlib.Data.Fin.Tuple.Sort

/-! The increasing logarithmic readout is Borel, including at
repeated eigenvalues. -/

@[expose] public noncomputable section

open Filter Function Matrix MeasureTheory
open scoped BigOperators Matrix.Norms.Elementwise Topology

namespace NHBandPoisson

private theorem measurable_tuple_sort_read {X : Type*} [MeasurableSpace X] {n : ℕ}
    (g : X → Fin n → ℝ) (hg : Measurable g) :
    Measurable (fun x ↦ g x ∘ Tuple.sort (g x)) := by
  apply measurable_pi_iff.mpr
  intro i
  apply measurable_of_Iic
  intro a
  let S (e : Equiv.Perm (Fin n)) := {x | Monotone (g x ∘ e)} ∩ {x | g x (e i) ≤ a}
  have hS (e : Equiv.Perm (Fin n)) : MeasurableSet (S e) := by
    have hMon : {x | Monotone (g x ∘ e)} =
        ⋂ (j : Fin n) (l : Fin n) (_ : j ≤ l), {x | g x (e j) ≤ g x (e l)} := by
      ext x
      simp [Monotone]
    unfold S
    rw [hMon]
    refine (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun l ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_le (hg.eval (a := e j)) (hg.eval (a := e l))).inter ?_
    exact measurableSet_le (hg.eval (a := e i)) measurable_const
  have hEq : (fun x ↦ (g x ∘ Tuple.sort (g x)) i) ⁻¹' Set.Iic a = ⋃ e, S e := by
    ext x
    simp only [Set.mem_preimage,Set.mem_Iic,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_ofPred_eq,S]
    constructor
    · intro hx
      exact ⟨Tuple.sort (g x),Tuple.monotone_sort _,hx⟩
    · rintro ⟨e,he,ha⟩
      have h := congrFun (Tuple.comp_sort_eq_comp_iff_monotone.mpr he) i
      rw [← h]
      exact ha
  rw [hEq]
  exact MeasurableSet.iUnion hS

theorem measurable_crossoverConeSortedLogSpectrum (k : ℕ) :
    Measurable (crossoverConeSortedLogSpectrum (k := k)) := by
  let M := Matrix (Fin k) (Fin k) ℂ
  let n := Fintype.card (Fin k)
  let h (z : ℂ) := Real.log z.re
  let g (A : M) (i : Fin n) := h (orderedEigenvalues A i)
  have hh : Measurable h := Real.measurable_log.comp Complex.continuous_re.measurable
  have hg : Measurable g := measurable_pi_iff.mpr fun i ↦ hh.comp (measurable_orderedEigenvalues.eval (a := i))
  let R (A : M) := (A.charpoly.roots.map h).sort (· ≤ ·)
  have hList (A : M) : List.ofFn (g A ∘ Tuple.sort (g A)) = R A := by
    have hCard : (↑(List.ofFn (g A)) : Multiset ℝ) = A.charpoly.roots.map h := by
      change (↑(List.ofFn (h ∘ orderedEigenvalues A)) : Multiset ℝ) = _
      rw [← List.map_ofFn,← Multiset.map_coe,orderedEigenvalues_multiset]
    have hPerm : List.Perm (List.ofFn (g A ∘ Tuple.sort (g A))) (R A) := by
      apply ((Tuple.sort (g A)).ofFn_comp_perm (g A)).trans
      apply Multiset.coe_eq_coe.mp
      rw [hCard,Multiset.sort_eq]
    exact hPerm.eq_of_sortedLE (Tuple.monotone_sort (g A)).sortedLE_ofFn
      (Multiset.pairwise_sort _ _).sortedLE
  apply measurable_pi_iff.mpr
  intro i
  let j : Fin n := Fin.cast (Fintype.card_fin k).symm i
  have hRead (A : M) : crossoverConeSortedLogSpectrum A i = (g A ∘ Tuple.sort (g A)) j := by
    change (R A).getD i.val 0 = _
    have hj : i.val < n := j.isLt
    rw [← hList A, List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using hj),
      List.getElem_ofFn]
    rfl
  simp_rw [hRead]
  exact (measurable_tuple_sort_read g hg).eval (a := j)

theorem measurable_crossoverConeDiagonalIncrementGram_coordinates (k : ℕ) (x : Fin (k+1) → ℝ) :
    Measurable (fun u : EuclideanSpace ℝ (GinibreHermitianComponent (k+1)) ↦
      crossoverConeDiagonalIncrementGram x (WithLp.ofLp u)) := by
  have h : Continuous (fun u : EuclideanSpace ℝ (GinibreHermitianComponent (k+1)) ↦
      crossoverConeDiagonalIncrementGram x (WithLp.ofLp u)) :=
    (contDiff_crossoverConeDiagonalIncrementGram 0 x).continuous.comp
      (PiLp.continuousLinearEquiv 2 ℝ _).continuous
  exact measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ (h.matrix_elem i j).measurable

theorem measurable_crossoverConeSpectralEulerTest (k : ℕ) (f : (Fin (k+1) → ℝ) → ℝ)
    (hf : Measurable f) (x : Fin (k+1) → ℝ) :
    Measurable (crossoverConeSpectralEulerTest f x) :=
  hf.comp ((measurable_crossoverConeSortedLogSpectrum (k+1)).comp
    (measurable_crossoverConeDiagonalIncrementGram_coordinates k x))

end NHBandPoisson
