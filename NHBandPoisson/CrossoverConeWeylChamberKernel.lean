module

public import NHBandPoisson.CrossoverConeWeylRadialKernel
public import NHBandPoisson.CrossoverConeSortedSpectrumMeasurable
public import Mathlib.Probability.Kernel.Composition.CompMap

/-! The analytic radial Markov transition on strictly ordered
logarithmic eigenvalues, with exact composition at every positive time. -/

@[expose] public noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal ProbabilityTheory

namespace NHBandPoisson

local notation "X[" k "]" => Fin k → ℝ
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ

abbrev CrossoverWeylChamber (k : ℕ) := {x : X[k] // StrictMono x}

local notation "Y[" k "]" => CrossoverWeylChamber k

theorem measurableSet_crossoverWeylChamber (k : ℕ) :
    MeasurableSet {x : X[k] | StrictMono x} := by
  rw [show {x : X[k] | StrictMono x} =
    ⋂ (i : Fin k) (j : Fin k) (_ : i < j), {x : X[k] | x i < x j} by ext x; simp [StrictMono]]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
    measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)

theorem measurableSet_crossoverWeylInjectiveSpectra (k : ℕ) :
    MeasurableSet {x : X[k] | Injective x} := by
  have hEq : {x : X[k] | Injective x} =
      ⋂ (i : Fin k) (j : Fin k) (_ : i ≠ j), {x : X[k] | x i ≠ x j} := by
    ext x
    simp only [Set.mem_iInter,Set.mem_ofPred_eq]
    exact ⟨fun h _ _ hne ↦ fun he ↦ hne (h he),fun h i j he ↦ by
      by_contra hij
      exact h i j hij he⟩
  rw [hEq]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
    (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl

theorem ae_crossoverConeWeylRadialKernel_injective {k : ℕ} (T : ℝ) (x : X[k]) :
    ∀ᵐ y ∂crossoverConeWeylRadialKernel k T x, Injective y := by
  let A := {y : X[k] | ¬Injective y}
  have hA : MeasurableSet A := (measurableSet_crossoverWeylInjectiveSpectra k).compl
  rw [ae_iff,crossoverConeWeylRadialKernel_apply,withDensity_apply _ hA]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [ae_restrict_mem hA] with y hy
  rw [crossoverConeWeylRadialDensity_zero_of_output_collision T x (show ¬Injective y from hy),
    ENNReal.ofReal_zero,Pi.zero_apply]

def crossoverWeylChamberSpectrum (k : ℕ) (x : X[k]) : X[k] :=
  crossoverConeSortedLogSpectrum (Matrix.diagonal (fun i ↦ (Real.exp (x i) : ℂ)))

private theorem measurable_crossoverWeylChamberSpectrum (k : ℕ) :
    Measurable (crossoverWeylChamberSpectrum k) := by
  refine (measurable_crossoverConeSortedLogSpectrum k).comp ?_
  apply Measurable.of_eval_matrix
  intro i j
  by_cases h : i=j
  · subst j
    simp only [Matrix.diagonal_apply_eq]
    change Measurable (Complex.ofReal ∘ Real.exp ∘ (fun x : X[k] ↦ x i))
    exact Complex.continuous_ofReal.measurable.comp (Real.measurable_exp.comp (measurable_pi_apply i))
  · simp only [Matrix.diagonal_apply_ne _ h]
    exact measurable_const

theorem crossoverWeylChamberSpectrum_eq_tupleSort {k : ℕ} {x : X[k]} (hx : Injective x) :
    crossoverWeylChamberSpectrum k x = x ∘ Tuple.sort x := by
  let σ := Tuple.sort x
  have hx₀ : StrictMono (x ∘ σ) := (Tuple.monotone_sort x).strictMono_of_injective (hx.comp σ.injective)
  have hChar :
      (Matrix.diagonal (fun i ↦ (Real.exp (x i) : ℂ))).charpoly =
        (Matrix.diagonal (fun i ↦ (Real.exp ((x ∘ σ) i) : ℂ))).charpoly := by
    rw [Matrix.charpoly_diagonal,Matrix.charpoly_diagonal]
    exact (Equiv.prod_comp σ (fun i ↦ Polynomial.X - Polynomial.C (Real.exp (x i) : ℂ))).symm
  calc
    _ = crossoverConeSortedLogSpectrum (Matrix.diagonal (fun i ↦ (Real.exp ((x ∘ σ) i) : ℂ))) := by
      unfold crossoverWeylChamberSpectrum crossoverConeSortedLogSpectrum
      simp only [hChar]
    _ = _ := crossoverConeSortedLogSpectrum_diagonal hx₀

def crossoverWeylChamberSort (k : ℕ) (x : X[k]) : Y[k] := by
  classical
  exact if hx : StrictMono (crossoverWeylChamberSpectrum k x) then ⟨_,hx⟩
    else ⟨fun i ↦ (i.val:ℝ),fun i j hij ↦ by
      change (i.val:ℝ) < (j.val:ℝ)
      exact_mod_cast hij⟩

theorem measurable_crossoverWeylChamberSort (k : ℕ) : Measurable (crossoverWeylChamberSort k) := by
  classical
  let f := crossoverWeylChamberSpectrum k
  have hf := measurable_crossoverWeylChamberSpectrum k
  have hSet : MeasurableSet {x : X[k] | StrictMono (f x)} :=
    hf (measurableSet_crossoverWeylChamber k)
  let g (x : X[k]) := if StrictMono (f x) then f x else fun i ↦ (i.val:ℝ)
  have hg : Measurable g := hf.piecewise hSet measurable_const
  have hEq (x : X[k]) : (crossoverWeylChamberSort k x).val = g x := by
    unfold crossoverWeylChamberSort g f
    split_ifs <;> rfl
  have hRead : Measurable (fun x ↦ (crossoverWeylChamberSort k x).val) := by
    simp_rw [hEq]
    exact hg
  exact hRead.subtype_mk

theorem crossoverWeylChamberSort_val {k : ℕ} {x : X[k]} (hx : Injective x) :
    (crossoverWeylChamberSort k x).val = x ∘ Tuple.sort x := by
  classical
  have h := crossoverWeylChamberSpectrum_eq_tupleSort hx
  have hM : StrictMono (crossoverWeylChamberSpectrum k x) := by
    rw [h]
    exact (Tuple.monotone_sort x).strictMono_of_injective (hx.comp (Tuple.sort x).injective)
  unfold crossoverWeylChamberSort
  rw [dite_eq_left hM]
  exact h

def crossoverConeWeylChamberKernel (k : ℕ) (T : ℝ) : Kernel Y[k] Y[k] :=
  Kernel.deterministic (crossoverWeylChamberSort k) (measurable_crossoverWeylChamberSort k) ∘ₖ
    (crossoverConeWeylRadialKernel k T ∘ₖ Kernel.deterministic Subtype.val measurable_subtype_coe)

theorem crossoverConeWeylChamberKernel_apply (k : ℕ) (T : ℝ) (x : Y[k]) :
    crossoverConeWeylChamberKernel k T x =
      (crossoverConeWeylRadialKernel k T x.val).map (crossoverWeylChamberSort k) := by
  unfold crossoverConeWeylChamberKernel
  rw [Kernel.deterministic_comp_eq_map,Kernel.comp_deterministic_eq_comap,
    Kernel.map_apply _ (measurable_crossoverWeylChamberSort k),Kernel.comap_apply]

theorem isMarkovKernel_crossoverConeWeylChamberKernel (k : ℕ) {T : ℝ} (hT : 0 < T) :
    IsMarkovKernel (crossoverConeWeylChamberKernel k T) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  rw [crossoverConeWeylChamberKernel_apply,Measure.map_apply (measurable_crossoverWeylChamberSort k)
    MeasurableSet.univ,Set.preimage_univ,crossoverConeWeylRadialKernel_apply_univ hT,ite_eq_left x.property.injective]

theorem crossoverConeWeylChamberKernel_semigroup {k : ℕ} {S T : ℝ} (hS : 0 < S) (hT : 0 < T) :
    crossoverConeWeylChamberKernel k T ∘ₖ crossoverConeWeylChamberKernel k S =
      crossoverConeWeylChamberKernel k (S+T) := by
  let C := Kernel.deterministic (crossoverWeylChamberSort k) (measurable_crossoverWeylChamberSort k)
  let D : Kernel Y[k] X[k] := Kernel.deterministic Subtype.val measurable_subtype_coe
  let K := crossoverConeWeylRadialKernel k
  have hMid : (K T ∘ₖ (D ∘ₖ C)) ∘ₖ K S = K T ∘ₖ K S := by
    unfold C D
    rw [Kernel.deterministic_comp_deterministic,Kernel.comp_deterministic_eq_comap]
    ext x A hA
    rw [Kernel.comp_apply' _ _ _ hA,Kernel.comp_apply' _ _ _ hA]
    apply lintegral_congr_ae
    filter_upwards [ae_crossoverConeWeylRadialKernel_injective S x] with y hy
    rw [Kernel.comap_apply]
    change crossoverConeWeylRadialKernel k T (crossoverWeylChamberSort k y).val A =
      crossoverConeWeylRadialKernel k T y A
    rw [crossoverWeylChamberSort_val hy,crossoverConeWeylRadialKernel_apply,crossoverConeWeylRadialKernel_apply]
    simp_rw [crossoverConeWeylRadialDensity_perm_input]
  change (C ∘ₖ (K T ∘ₖ D)) ∘ₖ (C ∘ₖ (K S ∘ₖ D)) = C ∘ₖ (K (S+T) ∘ₖ D)
  calc
    _ = C ∘ₖ (((K T ∘ₖ (D ∘ₖ C)) ∘ₖ K S) ∘ₖ D) := by simp only [Kernel.comp_assoc]
    _ = _ := by rw [hMid,crossoverConeWeylRadialKernel_semigroup hS hT]

end NHBandPoisson
