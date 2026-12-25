module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod

/-! Reassociate finite products of pairs into a product of families. -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators

namespace NHBandPoisson

theorem map_pi_prod_split {I : Type*} [Fintype I] {E F : I → Type*}
    [∀ i, MeasurableSpace (E i)] [∀ i, MeasurableSpace (F i)]
    (μ : ∀ i, Measure (E i)) (ν : ∀ i, Measure (F i))
    [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)] :
    (Measure.pi (fun i ↦ (μ i).prod (ν i))).map
      (fun x : ∀ i, E i × F i ↦ ((fun i ↦ (x i).1), (fun i ↦ (x i).2))) =
      (Measure.pi μ).prod (Measure.pi ν) := by
  open Set Measure in
  refine (FiniteSpanningSetsIn.ext ?_ (isPiSystem_pi.prod isPiSystem_pi)
    ((FiniteSpanningSetsIn.pi fun i ↦ (μ i).toFiniteSpanningSetsIn).prod
    (FiniteSpanningSetsIn.pi fun i ↦ (ν i).toFiniteSpanningSetsIn)) ?_).symm
  · refine (generateFrom_eq_prod generateFrom_pi generateFrom_pi ?_ ?_).symm
    · exact (FiniteSpanningSetsIn.pi (fun i ↦ (μ i).toFiniteSpanningSetsIn)).isCountablySpanning
    · exact (FiniteSpanningSetsIn.pi (fun i ↦ (ν i).toFiniteSpanningSetsIn)).isCountablySpanning
  · rintro _ ⟨_, ⟨S, hS, rfl⟩, ⟨_, ⟨T, hT, rfl⟩, rfl⟩⟩
    have h : Measurable (fun x : ∀ i, E i × F i ↦
        ((fun i ↦ (x i).1), (fun i ↦ (x i).2))) := by fun_prop
    rw [Measure.map_apply h ((MeasurableSet.univ_pi (Set.mem_univ_pi.mp hS)).prod
      (MeasurableSet.univ_pi (Set.mem_univ_pi.mp hT)))]
    have hset : (fun x : ∀ i, E i × F i ↦ ((fun i ↦ (x i).1), (fun i ↦ (x i).2))) ⁻¹'
        (Set.univ.pi S ×ˢ Set.univ.pi T) = Set.univ.pi (fun i ↦ S i ×ˢ T i) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi, forall_and]
    rw [hset]
    simp_rw [Measure.pi_pi, Measure.prod_prod, Measure.pi_pi, Finset.prod_mul_distrib]

theorem measurePreserving_pi_prod_assemble {I : Type*} [Fintype I] {E F : I → Type*}
    [∀ i, MeasurableSpace (E i)] [∀ i, MeasurableSpace (F i)]
    (μ : ∀ i,Measure (E i)) (ν : ∀ i,Measure (F i))
    [∀ i,SigmaFinite (μ i)] [∀ i,SigmaFinite (ν i)] :
    MeasurePreserving (fun (x : (∀ i,E i) × (∀ i,F i)) i ↦ (x.1 i,x.2 i))
      ((Measure.pi μ).prod (Measure.pi ν)) (Measure.pi (fun i ↦ (μ i).prod (ν i))) := by
  let assemble (x : (∀ i,E i) × (∀ i,F i)) (i : I) := (x.1 i,x.2 i)
  let split (x : ∀ i,E i × F i) := ((fun i ↦ (x i).1),(fun i ↦ (x i).2))
  have hAssemble : Measurable assemble := Measurable.of_eval fun i ↦
    ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)
  have hSplit : Measurable split :=
    (Measurable.of_eval fun i ↦ measurable_fst.comp (measurable_pi_apply i)).prodMk
      (Measurable.of_eval fun i ↦ measurable_snd.comp (measurable_pi_apply i))
  refine ⟨hAssemble,?_⟩
  change ((Measure.pi μ).prod (Measure.pi ν)).map assemble=_
  have h := map_pi_prod_split μ ν
  change (Measure.pi (fun i ↦ (μ i).prod (ν i))).map split=_ at h
  rw [← h,Measure.map_map hAssemble hSplit,show assemble ∘ split=id from rfl,Measure.map_id]

end NHBandPoisson
