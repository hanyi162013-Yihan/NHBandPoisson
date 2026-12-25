module

public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-! A family of couplings with a common first marginal can be put
on one probability space while preserving every pair law. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory MeasurableSpace Set
open scoped BigOperators ENNReal

namespace NHBandPoisson

/-- Given the base coordinate, draw independently from each of
the specified Markov kernels. -/
def independentKernelProduct {Ω I : Type*} {X : I → Type*}
    [MeasurableSpace Ω] [∀ i, MeasurableSpace (X i)]
    (κ : ∀ i, Kernel Ω (X i)) [∀ i, IsMarkovKernel (κ i)] :
    Kernel Ω (∀ i, X i) where
  toFun a := Measure.infinitePi (fun i ↦ κ i a)
  measurable' := by
    apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure (generateFrom_squareCylinders (α:=X)).symm
      (isPiSystem_squareCylinders (fun _ ↦ isPiSystem_measurableSet) (fun _ ↦ MeasurableSet.univ))
    · rintro S ⟨J,t,ht,rfl⟩
      have hT i (hi : i ∈ J) : MeasurableSet (t i) := (Set.mem_univ_pi.mp ht) i
      simp_rw [Measure.infinitePi_pi _ hT]
      exact Finset.measurable_fun_prod _ (fun i hi ↦ (κ i).measurable_coe (hT i hi))

instance {Ω I : Type*} {X : I → Type*} [MeasurableSpace Ω] [∀ i, MeasurableSpace (X i)]
    (κ : ∀ i, Kernel Ω (X i)) [∀ i, IsMarkovKernel (κ i)] :
    IsMarkovKernel (independentKernelProduct κ) where
  isProbabilityMeasure a := inferInstanceAs
    (IsProbabilityMeasure (Measure.infinitePi (fun i ↦ κ i a)))

theorem map_compProd_independentKernelProduct_eval {Ω I : Type*} {X : I → Type*}
    [MeasurableSpace Ω] [∀ i, MeasurableSpace (X i)] (μ : Measure Ω) [SFinite μ]
    (κ : ∀ i, Kernel Ω (X i)) [∀ i, IsMarkovKernel (κ i)] (i : I) :
    (μ ⊗ₘ independentKernelProduct κ).map (fun p : Ω × (∀ j, X j) ↦ (p.1,p.2 i)) =
      μ ⊗ₘ κ i := by
  have hM : Measurable (fun p : Ω × (∀ j, X j) ↦ (p.1,p.2 i)) :=
    measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
  ext S hS
  rw [Measure.map_apply hM hS,Measure.compProd_apply (hS.preimage hM),Measure.compProd_apply hS]
  congr with a
  change Measure.infinitePi (fun j ↦ κ j a) ((fun x ↦ x i) ⁻¹' (Prod.mk a ⁻¹' S)) =
    κ i a (Prod.mk a ⁻¹' S)
  rw [← Measure.map_apply (measurable_pi_apply i) (hS.preimage measurable_prodMk_left),
    (measurePreserving_eval_infinitePi (fun j ↦ κ j a) i).map_eq]

theorem exists_jointLaw_of_common_firstMarginal {Ω I : Type*} {X : I → Type*}
    [MeasurableSpace Ω] [∀ i, MeasurableSpace (X i)]
    [∀ i, StandardBorelSpace (X i)] [∀ i, Nonempty (X i)]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (γ : ∀ i, Measure (Ω × X i)) [∀ i, IsProbabilityMeasure (γ i)]
    (hγ : ∀ i, (γ i).map Prod.fst = μ) :
    ∃ P : Measure (Ω × (∀ i, X i)), P.map Prod.fst = μ ∧
      ∀ i, P.map (fun p ↦ (p.1,p.2 i)) = γ i := by
  let κ (i : I) := (γ i).condKernel
  have : ∀ i, IsMarkovKernel (κ i) := fun i ↦
    inferInstanceAs (IsMarkovKernel (γ i).condKernel)
  refine ⟨μ ⊗ₘ independentKernelProduct κ, Measure.fst_compProd μ _, fun i ↦ ?_⟩
  rw [map_compProd_independentKernelProduct_eval,← hγ i]
  exact Measure.disintegrate (ρ:=γ i) (ρCond:=(γ i).condKernel)

end NHBandPoisson
