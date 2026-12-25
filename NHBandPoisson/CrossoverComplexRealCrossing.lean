module

public import NHBandPoisson.CrossoverPositiveCubicRankPattern
public import NHBandPoisson.CrossoverPositiveTracePairArithmetic

/-! Summing the real-coordinate choices of a crossing pairing
gives the average of the bilinear and conjugate-bilinear contractions. -/

@[expose] public noncomputable section

open scoped BigOperators ComplexConjugate

namespace NHBandPoisson

theorem complex_re_mul_re_eq_re_add_mul_conj (z w : ℂ) :
    z.re*w.re=(z*w+z*conj w).re/2 := by
  simp only [Complex.add_re,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

private def crossoverCrossingCoordinateEquiv {ι A : Type*} (σ : Equiv.Perm ι) :
    ((ι→A)×(ι→A)) ≃ (ι→A×A) where
  toFun p i := (p.1 i,p.2 (σ i))
  invFun p := (fun i ↦ (p i).1,fun i ↦ (p (σ.symm i)).2)
  left_inv p := by simp
  right_inv p := by funext i; simp

private theorem sum_crossoverComplexCrossingProduct {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A]
    (E : ι→A×A→ℂ) (σ : Equiv.Perm ι) (C : ℂ) :
    (∑ a : ι→A,∑ b : ι→A,(C*∏ i,E i (a i,b (σ i))).re)=
      (C*∏ i,∑ p : A×A,E i p).re := by
  classical
  rw [← Fintype.sum_prod_type']
  let T := crossoverCrossingCoordinateEquiv (A:=A) σ
  calc
    _ = ∑ p : ι→A×A,(C*∏ i,E i (p i)).re := by
      apply Fintype.sum_equiv T
      intro p
      rfl
    _ = _ := by rw [Fintype.prod_sum,Finset.mul_sum,Complex.re_sum]

theorem sum_crossoverComplexRealCrossing
    {ι A L : Type*} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq L]
    (f g : ι→A→ℂ) (a b : ι→A→L) (σ : Equiv.Perm ι) (C D : ℂ) :
    let E (i : ι) (p : A×A) :=
      if a i p.1=b (σ i) p.2 then f i p.1*g (σ i) p.2 else 0
    let E' (i : ι) (p : A×A) :=
      if a i p.1=b (σ i) p.2 then f i p.1*conj (g (σ i) p.2) else 0
    (∑ x : ι→A,∑ y : ι→A,if ∀ i,a i (x i)=b (σ i) (y (σ i)) then
      (C*∏ i,f i (x i)).re*(D*∏ i,g i (y i)).re else 0)=
        ((C*D*(∏ i,∑ p,E i p)).re+(C*conj D*(∏ i,∑ p,E' i p)).re)/2 := by
  classical
  intro E E'
  have h (x y : ι→A) :
      (if ∀ i,a i (x i)=b (σ i) (y (σ i)) then
        (C*∏ i,f i (x i)).re*(D*∏ i,g i (y i)).re else 0)=
        ((C*D*(∏ i,E i (x i,y (σ i)))).re+
          (C*conj D*(∏ i,E' i (x i,y (σ i)))).re)/2 := by
    by_cases hm : ∀ i,a i (x i)=b (σ i) (y (σ i))
    · rw [ite_eq_left hm,complex_re_mul_re_eq_re_add_mul_conj,Complex.add_re]
      have hg : (∏ i,g (σ i) (y (σ i)))=∏ i,g i (y i) :=
        Equiv.prod_comp σ (fun i ↦ g i (y i))
      have hE : (∏ i,E i (x i,y (σ i)))=(∏ i,f i (x i))*(∏ i,g i (y i)) := by
        rw [← Finset.prod_mul_distrib]
        have hprod (i : ι) : E i (x i,y (σ i))=f i (x i)*g (σ i) (y (σ i)) := ite_eq_left (hm i)
        simp only [hprod,Finset.prod_mul_distrib,hg]
      have hE' : (∏ i,E' i (x i,y (σ i)))=(∏ i,f i (x i))*conj (∏ i,g i (y i)) := by
        have hprod (i : ι) : E' i (x i,y (σ i))=f i (x i)*conj (g (σ i) (y (σ i))) := ite_eq_left (hm i)
        simp only [hprod,Finset.prod_mul_distrib,← map_prod,hg]
      rw [hE,hE',map_mul]
      simp only [mul_mul_mul_comm]
    · obtain ⟨i,hi⟩ := not_forall.mp hm
      have hE : (∏ j,E j (x j,y (σ j)))=0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
      have hE' : (∏ j,E' j (x j,y (σ j)))=0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
      simp only [ite_eq_right hm,hE,hE',mul_zero,Complex.zero_re,zero_add,zero_div]
  simp only [h,← Finset.sum_div,Finset.sum_add_distrib,sum_crossoverComplexCrossingProduct]

end NHBandPoisson
