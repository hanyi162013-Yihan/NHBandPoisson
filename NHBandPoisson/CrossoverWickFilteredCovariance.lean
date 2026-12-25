module

public import NHBandPoisson.CrossoverWickCrossingPairing

/-! An exact covariance formula for a Wick cubic in linear readouts
of finitely many independent Gaussian coordinates. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

def crossoverFilteredWickTriple (A : Fin 3→I→ℝ) (x : I→ℝ) : ℝ :=
  ∑ u : Fin 3→I, (∏ i,A i (u i))*crossoverWickTriple u x

theorem crossoverFilteredWickTriple_mul_eq_sum (A B : Fin 3→I→ℝ) (x : I→ℝ) :
    crossoverFilteredWickTriple A x*crossoverFilteredWickTriple B x=
      ∑ u : Fin 3→I,∑ v : Fin 3→I,((∏ i,A i (u i))*(∏ i,B i (v i)))*
        (crossoverWickTriple u x*crossoverWickTriple v x) := by
  unfold crossoverFilteredWickTriple
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  ring

theorem integrable_crossoverFilteredWickTriple_mul (A B : Fin 3→I→ℝ) :
    Integrable (fun x ↦ crossoverFilteredWickTriple A x*crossoverFilteredWickTriple B x)
      (Measure.pi fun _ : I ↦ gaussianReal 0 1) := by
  simp_rw [crossoverFilteredWickTriple_mul_eq_sum]
  exact integrable_finsetSum _ fun u _ ↦ integrable_finsetSum _ fun v _ ↦
    (integrable_crossoverWickTriple_mul u v).const_mul _

theorem integral_crossoverFilteredWickTriple_mul (A B : Fin 3→I→ℝ) :
    let μ := Measure.pi (fun _ : I ↦ gaussianReal 0 1)
    (∫ x,crossoverFilteredWickTriple A x*crossoverFilteredWickTriple B x ∂μ)=
      ∑ σ : Equiv.Perm (Fin 3),∏ i,∑ j,A i j*B (σ i) j := by
  classical
  intro μ
  let a (u : Fin 3→I) := ∏ i,A i (u i)
  let b (v : Fin 3→I) := ∏ i,B i (v i)
  let Q (u v : Fin 3→I) (σ : Equiv.Perm (Fin 3)) :=
    a u*b v*(if ∀ i,v (σ i)=u i then (1:ℝ) else 0)
  let f (u v : Fin 3→I) (x : I→ℝ) := (a u*b v)*(crossoverWickTriple u x*crossoverWickTriple v x)
  have hInt (u v : Fin 3→I) : Integrable (f u v) μ :=
    (integrable_crossoverWickTriple_mul u v).const_mul _
  have hMoment (u v : Fin 3→I) : (∫ x,f u v x ∂μ)=∑ σ,Q u v σ := by
    change (∫ x,(a u*b v)*(crossoverWickTriple u x*crossoverWickTriple v x) ∂μ)=_
    rw [integral_const_mul,integral_crossoverGaussianWickPairing,
      crossoverGaussianWickPairing_eq_matching_permutations,Finset.mul_sum]
  have hRead : (∫ x,crossoverFilteredWickTriple A x*crossoverFilteredWickTriple B x ∂μ)=
      ∑ u,∑ v,∑ σ,Q u v σ := by
    calc
      _ = ∫ x,(∑ u,∑ v,f u v x) ∂μ :=
        integral_congr_ae (ae_of_all _ (crossoverFilteredWickTriple_mul_eq_sum A B))
      _ = ∑ u,∫ x,(∑ v,f u v x) ∂μ :=
        integral_finsetSum _ fun u _ ↦ integrable_finsetSum _ fun v _ ↦ hInt u v
      _ = ∑ u,∑ v,∫ x,f u v x ∂μ :=
        Finset.sum_congr rfl fun u _ ↦ integral_finsetSum _ fun v _ ↦ hInt u v
      _ = _ := Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ hMoment u v
  rw [hRead]
  have hComm : (∑ u,∑ v,∑ σ,Q u v σ) = ∑ σ,∑ u,∑ v,Q u v σ := by
    calc
      _ = ∑ u,∑ σ,∑ v,Q u v σ := Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hComm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hMatch (u v : Fin 3→I) : (∀ i,v (σ i)=u i) ↔ v=u ∘ σ.symm := by
    constructor
    · intro h
      funext j
      simpa only [Function.comp_apply,Equiv.apply_symm_apply] using h (σ.symm j)
    · rintro rfl i
      simp
  have hSelect (u : Fin 3→I) : (∑ v,Q u v σ)=a u*b (u ∘ σ.symm) := by
    simp [Q,hMatch]
  simp_rw [hSelect]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  unfold a b
  have hB : (∏ i,B i ((u ∘ σ.symm) i))=∏ i,B (σ i) (u i) := by
    rw [← Equiv.prod_comp σ (fun i ↦ B i ((u ∘ σ.symm) i))]
    simp
  rw [hB,← Finset.prod_mul_distrib]

end NHBandPoisson
