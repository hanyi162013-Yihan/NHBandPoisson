module

public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.Integration

/-! Splitting an independent array of pairs gives independent
arrays with the corresponding coordinate laws. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace NHBandPoisson

variable {I : Type*} {X Y : I→Type*}
  [∀ i,MeasurableSpace (X i)] [∀ i,MeasurableSpace (Y i)]

def pairColumnsEquiv : ((∀ i,X i)×(∀ i,Y i)) ≃ᵐ (∀ i,X i×Y i) where
  toFun p i := (p.1 i,p.2 i)
  invFun p := (fun i ↦ (p i).1,fun i ↦ (p i).2)
  left_inv _ := rfl
  right_inv p := funext fun i ↦ Prod.eta (p i)
  measurable_toFun := Measurable.of_eval fun i ↦
    ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)
  measurable_invFun := (Measurable.of_eval fun i ↦ measurable_fst.comp (measurable_pi_apply i)).prodMk
    (Measurable.of_eval fun i ↦ measurable_snd.comp (measurable_pi_apply i))

variable (μ : ∀ i,Measure (X i)) (ν : ∀ i,Measure (Y i))
  [∀ i,IsProbabilityMeasure (μ i)] [∀ i,IsProbabilityMeasure (ν i)]

theorem map_prod_infinitePi_pairColumnsEquiv :
    ((Measure.infinitePi μ).prod (Measure.infinitePi ν)).map pairColumnsEquiv=
      Measure.infinitePi (fun i ↦ (μ i).prod (ν i)) := by
  apply Measure.eq_infinitePi
  intro s t ht
  let P := pairColumnsEquiv (X:=X) (Y:=Y)
  have hP : Measurable P := pairColumnsEquiv.measurable
  have hS : MeasurableSet (Set.pi (s:Set I) t) :=
    MeasurableSet.pi s.finite_toSet.countable (fun i _ ↦ ht i)
  rw [Measure.map_apply hP hS,Measure.prod_apply (hP hS)]
  let f (i : I) (a : X i) := (ν i) (Prod.mk a ⁻¹' t i)
  have hf (i : I) : Measurable (f i) := measurable_measure_prodMk_left (ht i)
  have hSection (a : ∀ i,X i) :
      ((Measure.infinitePi ν) (Prod.mk a ⁻¹' P ⁻¹' Set.pi (s:Set I) t))=
        ∏ i∈s,f i (a i) := by
    have he : Prod.mk a ⁻¹' P ⁻¹' Set.pi (s:Set I) t=
        Set.pi (s:Set I) (fun i ↦ Prod.mk (a i) ⁻¹' t i) := by
      ext b
      rfl
    rw [he,Measure.infinitePi_pi ν (fun i _ ↦ measurable_prodMk_left (ht i))]
  simp_rw [hSection]
  have hProd : (∫⁻ a,∏ i∈s,f i (a i) ∂Measure.infinitePi μ)=
      ∏ i∈s,∫⁻ a,f i (a i) ∂Measure.infinitePi μ :=
    lintegral_prod_eq_prod_lintegral_of_indepFun (μ:=Measure.infinitePi μ) s (fun i a ↦ f i (a i))
      (iIndepFun_infinitePi hf) (fun i ↦ (hf i).comp (measurable_pi_apply i))
  rw [hProd]
  apply Finset.prod_congr rfl
  intro i _
  rw [Measure.prod_apply (ht i)]
  change (∫⁻ a,f i (a i) ∂Measure.infinitePi μ)=∫⁻ a,f i a ∂μ i
  rw [← lintegral_map (hf i) (measurable_pi_apply i),Measure.infinitePi_map_eval]

theorem map_infinitePi_prod_columns :
    (Measure.infinitePi (fun i ↦ (μ i).prod (ν i))).map pairColumnsEquiv.symm=
      (Measure.infinitePi μ).prod (Measure.infinitePi ν) :=
  ((MeasurableEquiv.map_apply_eq_iff_map_symm_apply_eq (e:=pairColumnsEquiv)).mp
    (map_prod_infinitePi_pairColumnsEquiv μ ν)).symm

end NHBandPoisson
