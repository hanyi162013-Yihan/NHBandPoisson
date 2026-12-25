module

public import NHBandPoisson.CrossoverGaussianComplexQuartic

/-! The real-coordinate expansion of a complex Gaussian fourth moment
factors into the three products of complex bilinear covariances. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

variable {I B : Type*} [Fintype B]

def crossoverGaussianComplexCoordinatePair (K : Matrix I I ℝ) (p q : B→I)
    (a b : B→ℂ) : ℂ :=
  ∑ u,∑ w,a u*b w*(K (p u) (q w):ℂ)

private theorem sum_fin_four_functions (f : (Fin 4→B)→ℂ) :
    (∑ u,f u)=∑ a : B,∑ b : B,∑ c : B,∑ d : B,f ![a,b,c,d] := by
  let e : (Fin 4→B) ≃ B×(B×(B×B)) :=
    { toFun := fun u ↦ (u 0,u 1,u 2,u 3)
      invFun := fun p ↦ ![p.1,p.2.1,p.2.2.1,p.2.2.2]
      left_inv := fun u ↦ funext fun i ↦ by fin_cases i <;> rfl
      right_inv := fun _ ↦ rfl }
  calc
    _ = ∑ p : B×(B×(B×B)),f (e.symm p) := by
      apply Fintype.sum_equiv e
      intro u
      rw [e.symm_apply_apply]
    _ = _ := by simp only [Fintype.sum_prod_type]; rfl

private theorem sum_product_fin_four_functions (f g : B→B→ℂ) (e : Equiv.Perm (Fin 4)) :
    (∑ u : Fin 4→B,f (u (e 0)) (u (e 1))*g (u (e 2)) (u (e 3)))=
      (∑ a,∑ b,f a b)*(∑ c,∑ d,g c d) := by
  let E := Equiv.arrowCongr e.symm (Equiv.refl B)
  let G (u : Fin 4→B) := f (u 0) (u 1)*g (u 2) (u 3)
  have h : (∑ u : Fin 4→B,f (u (e 0)) (u (e 1))*g (u (e 2)) (u (e 3)))=∑ u,G u :=
    Equiv.sum_comp E G
  rw [h,sum_fin_four_functions]
  change (∑ a : B,∑ b : B,∑ c : B,∑ d : B,f a b*g c d)=_
  simp_rw [← Finset.mul_sum,← Finset.sum_mul]

set_option maxHeartbeats 6000000 in
theorem crossoverGaussianComplexQuarticPairing_eq_coordinate_pairs (K : Matrix I I ℝ)
    (p : Fin 4→B→I) (c : Fin 4→B→ℂ) :
    let C (i j : Fin 4) := crossoverGaussianComplexCoordinatePair K (p i) (p j) (c i) (c j)
    crossoverGaussianComplexQuarticPairing K p c=C 0 1*C 2 3+C 0 2*C 1 3+C 0 3*C 1 2 := by
  intro C
  let H (u : Fin 4→B) (i j : Fin 4) : ℂ := K (p i (u i)) (p j (u j))
  let A (u : Fin 4→B) := ∏ i,c i (u i)
  have h (e : Equiv.Perm (Fin 4)) :
      (∑ u,A u*(H u (e 0) (e 1)*H u (e 2) (e 3)))=C (e 0) (e 1)*C (e 2) (e 3) := by
    let P (i j : Fin 4) (u v : B) := c i u*c j v*(K (p i u) (p j v):ℂ)
    have hReorder (u : Fin 4→B) : A u=∏ i,c (e i) (u (e i)) :=
      (Equiv.prod_comp e (fun i ↦ c i (u i))).symm
    calc
      _ = ∑ u : Fin 4→B,P (e 0) (e 1) (u (e 0)) (u (e 1))*P (e 2) (e 3) (u (e 2)) (u (e 3)) := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [hReorder,Fin.prod_univ_four]
        unfold P H
        ring
      _ = _ := sum_product_fin_four_functions _ _ e
  have h₁ : (∑ u,A u*(H u 0 1*H u 2 3))=C 0 1*C 2 3 := h (Equiv.refl _)
  have h₂ : (∑ u,A u*(H u 0 2*H u 1 3))=C 0 2*C 1 3 := h (Equiv.swap 1 2)
  have h₃ : (∑ u,A u*(H u 0 3*H u 1 2))=C 0 3*C 1 2 := h ((Equiv.swap 1 3).trans (Equiv.swap 1 2))
  unfold crossoverGaussianComplexQuarticPairing
  simp only [Complex.ofReal_add,Complex.ofReal_mul]
  change (∑ u,A u*(H u 0 1*H u 2 3+H u 0 2*H u 1 3+H u 0 3*H u 1 2))=_
  simp only [mul_add,Finset.sum_add_distrib,h₁,h₂,h₃]

end NHBandPoisson
