module

public import NHBandPoisson.CrossoverWickFilteredCovariance
public import NHBandPoisson.CrossoverWickTripleExpansion

/-! Wick ordering of a cubic in standard Gaussian coordinates depends
only on the cubic function. Symmetric unit coordinate differences
recover its linear contraction exactly. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

def crossoverCubicWickProjection : ((I→ℝ)→ℝ) →ₗ[ℝ] ((I→ℝ)→ℝ) where
  toFun f x := f x-∑ i : I,(f (x+Pi.single i 1)+f (x-Pi.single i 1)-2*f x)/2
  map_add' f g := by
    ext x
    simp only [Pi.add_apply]
    have h (i : I) : (f (x+Pi.single i 1)+g (x+Pi.single i 1)+
        (f (x-Pi.single i 1)+g (x-Pi.single i 1))-2*(f x+g x))/2=
        (f (x+Pi.single i 1)+f (x-Pi.single i 1)-2*f x)/2+
        (g (x+Pi.single i 1)+g (x-Pi.single i 1)-2*g x)/2 := by ring
    simp only [h,Finset.sum_add_distrib]
    ring
  map_smul' a f := by
    ext x
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    have h (i : I) : (a*f (x+Pi.single i 1)+a*f (x-Pi.single i 1)-2*(a*f x))/2=
        a*((f (x+Pi.single i 1)+f (x-Pi.single i 1)-2*f x)/2) := by ring
    simp only [h,← Finset.mul_sum]
    ring

private theorem sum_crossover_wick_coordinate_pair (i j : I) (z : ℝ) :
    (∑ a : I,(Pi.single a 1 : I→ℝ) i*(Pi.single a 1 : I→ℝ) j*z)=(if i=j then z else 0) := by
  classical
  rw [Finset.sum_eq_single i]
  · simp [Pi.single_apply,eq_comm (a:=j) (b:=i)]
  · intro a _ ha
    simp [Pi.single_apply,Ne.symm ha]
  · simp

theorem crossoverCubicWickProjection_monomial (u : Fin 3→I) :
    crossoverCubicWickProjection (fun x ↦ x (u 0)*x (u 1)*x (u 2))=crossoverWickTriple u := by
  funext x
  let f (t : I→ℝ) := t (u 0)*t (u 1)*t (u 2)
  have hDiff (i : I) :
      (f (x+Pi.single i 1)+f (x-Pi.single i 1)-2*f x)/2=
        (Pi.single i 1 : I→ℝ) (u 0)*(Pi.single i 1 : I→ℝ) (u 1)*x (u 2)+
        (Pi.single i 1 : I→ℝ) (u 0)*(Pi.single i 1 : I→ℝ) (u 2)*x (u 1)+
        (Pi.single i 1 : I→ℝ) (u 1)*(Pi.single i 1 : I→ℝ) (u 2)*x (u 0) := by
    simp only [f,Pi.add_apply,Pi.sub_apply]
    ring
  change f x-(∑ i,(f (x+Pi.single i 1)+f (x-Pi.single i 1)-2*f x)/2)=_
  simp only [hDiff,Finset.sum_add_distrib,sum_crossover_wick_coordinate_pair,crossoverWickTriple_eq_cubic_sub,f]

theorem crossoverCubicWickProjection_filtered (A : Fin 3→I→ℝ) :
    crossoverCubicWickProjection (fun x ↦ ∏ i,∑ j,A i j*x j)=crossoverFilteredWickTriple A := by
  have h (x : I→ℝ) : (∏ i,∑ j,A i j*x j)=
      ∑ u : Fin 3→I,(∏ i,A i (u i))*(x (u 0)*x (u 1)*x (u 2)) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [Finset.prod_mul_distrib,Fin.prod_univ_three]
  have hFun : (fun x : I→ℝ ↦ ∏ i,∑ j,A i j*x j)=
      ∑ u : Fin 3→I,(∏ i,A i (u i)) • (fun x : I→ℝ ↦ x (u 0)*x (u 1)*x (u 2)) := by
    funext x
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using h x
  rw [hFun,map_sum]
  simp only [map_smul,crossoverCubicWickProjection_monomial]
  funext x
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,crossoverFilteredWickTriple]

end NHBandPoisson
