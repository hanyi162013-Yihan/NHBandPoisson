module

public import NHBandPoisson.CrossoverCompactBridgeTwoMarginals
public import Mathlib.Probability.ProductMeasure

/-! Cutting independent compact heat increments into consecutive
blocks gives independent heat laws at the block durations. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped BigOperators

namespace NHBandPoisson

variable {m : ℕ}

def crossoverCompactHeatBlockProducts {G : Type*} [Group G] (d : Fin m→ℕ)
    (x : Fin (∑ i,d i)→G) (i : Fin m) : G :=
  ginibreOrderedFinProduct (fun j : Fin (d i) ↦ x (finSigmaFinEquiv ⟨i,j⟩))

theorem measurable_crossoverCompactHeatBlockProducts {G : Type*} [Group G]
    [MeasurableSpace G] [MeasurableMul₂ G] (d : Fin m→ℕ) :
    Measurable (crossoverCompactHeatBlockProducts (G:=G) d) := by
  apply measurable_pi_iff.mpr
  intro i
  exact (measurable_ginibreOrderedFinProduct _).comp
    (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (finSigmaFinEquiv ⟨i,j⟩))

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "H[" k "]" => complexUnitaryHaar (Fin k)

def crossoverCompactHeatLaw (k : ℕ) (t : ℝ) : ProbabilityMeasure (G[k]) :=
  ⟨if 0<t then H[k].withDensity (ginibreSpectralHeatKernel k t) else Measure.dirac 1,by
    split
    · exact isProbabilityMeasure_ginibreSpectralHeatStep k t (by assumption)
    · infer_instance⟩

theorem coe_crossoverCompactHeatLaw_of_pos (k : ℕ) {t : ℝ} (ht : 0<t) :
    (crossoverCompactHeatLaw k t:Measure (G[k]))=H[k].withDensity (ginibreSpectralHeatKernel k t) := by
  change (if 0<t then H[k].withDensity (ginibreSpectralHeatKernel k t) else Measure.dirac 1)=_
  rw [ite_eq_left ht]

theorem coe_crossoverCompactHeatLaw_zero (k : ℕ) :
    (crossoverCompactHeatLaw k 0:Measure (G[k]))=Measure.dirac 1 := by
  change (if 0<(0:ℝ) then H[k].withDensity (ginibreSpectralHeatKernel k 0) else Measure.dirac 1)=_
  rw [ite_eq_right (lt_irrefl (0:ℝ))]

set_option maxHeartbeats 7000000 in
theorem map_crossoverCompactHeat_blockProducts (k : ℕ)
    (d : Fin m→ℕ) {τ : ℝ} (hτ : 0<τ) :
    let η := H[k].withDensity (ginibreSpectralHeatKernel k τ)
    (Measure.pi (fun _ : Fin (∑ i,d i) ↦ η)).map (crossoverCompactHeatBlockProducts d)=
      Measure.pi (fun i : Fin m ↦ (crossoverCompactHeatLaw k ((d i:ℝ)*τ):Measure (G[k]))) := by
  intro η
  let _ : IsProbabilityMeasure η := isProbabilityMeasure_ginibreSpectralHeatStep k τ hτ
  let L := ∑ i,d i
  let A := (i : Fin m) × Fin (d i)
  let F : A ≃ Fin L := finSigmaFinEquiv
  let E : (Fin L→G[k]) ≃ᵐ (A→G[k]) := (MeasurableEquiv.piCongrLeft (fun _ : Fin L ↦ G[k]) F).symm
  let C : (A→G[k]) ≃ᵐ ((i : Fin m)→Fin (d i)→G[k]) :=
    MeasurableEquiv.piCurry (fun (i : Fin m) (_ : Fin (d i)) ↦ G[k])
  let P (a : (i : Fin m)→Fin (d i)→G[k]) (i : Fin m) := ginibreOrderedFinProduct (a i)
  have hP : Measurable P := measurable_pi_iff.mpr fun i ↦
    (measurable_ginibreOrderedFinProduct _).comp (measurable_pi_apply i)
  have hE : MeasurePreserving E (Measure.pi (fun _ : Fin L ↦ η)) (Measure.pi (fun _ : A ↦ η)) :=
    (measurePreserving_piCongrLeft (fun _ : Fin L ↦ η) F).symm
  have hC : (Measure.pi (fun _ : A ↦ η)).map C=
      Measure.pi (fun i : Fin m ↦ Measure.pi (fun _ : Fin (d i) ↦ η)) := by
    have h := Measure.infinitePi_map_piCurry (fun (i : Fin m) (_ : Fin (d i)) ↦ η)
    simpa only [Measure.infinitePi_eq_pi] using h
  have hBlock : crossoverCompactHeatBlockProducts (G:=G[k]) d=(P ∘ C) ∘ E := by
    funext x i
    rfl
  have hStep (N : ℕ) :
      (Measure.pi (fun _ : Fin N ↦ η)).map ginibreOrderedFinProduct =
        (crossoverCompactHeatLaw k ((N:ℝ)*τ):Measure (G[k])) := by
    cases N with
    | zero =>
      rw [Nat.cast_zero,zero_mul,coe_crossoverCompactHeatLaw_zero]
      have hOne : (ginibreOrderedFinProduct : (Fin 0→G[k])→G[k])=fun _ ↦ 1 :=
        funext ginibreOrderedFinProduct_zero
      rw [hOne,Measure.map_const,measure_univ,one_smul]
    | succ n =>
      rw [coe_crossoverCompactHeatLaw_of_pos k (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) hτ)]
      simpa only [Nat.cast_succ] using map_ginibreSpectralHeatStep_orderedProduct k n hτ
  rw [hBlock,← Measure.map_map (hP.comp C.measurable) E.measurable,hE.map_eq,
    ← Measure.map_map hP C.measurable,hC]
  rw [Measure.pi_map_pi]
  · exact congrArg Measure.pi (funext fun i ↦ hStep (d i))
  · exact fun i ↦ (measurable_ginibreOrderedFinProduct (d i)).aemeasurable

theorem map_crossover_compactHeat_blockProducts (k : ℕ)
    (d : Fin m→ℕ) (hd : ∀ i,0<d i) {τ : ℝ} (hτ : 0<τ) :
    let η := H[k].withDensity (ginibreSpectralHeatKernel k τ)
    (Measure.pi (fun _ : Fin (∑ i,d i) ↦ η)).map (crossoverCompactHeatBlockProducts d)=
      Measure.pi (fun i : Fin m ↦ H[k].withDensity (ginibreSpectralHeatKernel k ((d i:ℝ)*τ))) := by
  dsimp only
  rw [map_crossoverCompactHeat_blockProducts k d hτ]
  apply congrArg Measure.pi
  funext i
  exact coe_crossoverCompactHeatLaw_of_pos k (mul_pos (Nat.cast_pos.mpr (hd i)) hτ)

end NHBandPoisson
