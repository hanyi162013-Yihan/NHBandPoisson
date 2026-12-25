module

public import NHBandPoisson.CrossoverDefectPrecision
public import NHBandPoisson.CrossoverPositiveDefectPenalty

/-! The endpoint penalties left by the removed pairs give the
reduced Gaussian precision and a separate absolute weight at
each defect coordinate. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

def crossoverRegularScalarEdges {n : ℕ} (D : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ (finRotate n).symm i ∉ D ∧ i ∉ D)

theorem crossoverScalarDefectAction_le {n : ℕ} (D : Finset (Fin n)) (x : Fin n → ℝ)
    (q c a d : ℝ) (hc : c/2≤d) (ha : 3*a/2≤d)
    (hX : ∀ i ∉ D, |x i|≤1) (E rem : Fin n → ℝ)
    (hGood : ∀ i ∈ crossoverRegularScalarEdges D,
      E i = crossoverScalarActionQuadratic q (x ((finRotate n).symm i)) (x i)+rem i)
    (hBad : ∀ i ∉ crossoverRegularScalarEdges D,
      d*(crossoverDefectPenalty (x ((finRotate n).symm i))+crossoverDefectPenalty (x i))≤E i) :
    let y (i : Fin n) := if i ∈ D then 0 else x i
    (y ⬝ᵥ crossoverDefectPrecision q c D *ᵥ y) +
      (∑ i ∈ crossoverRegularScalarEdges D, rem i) +
        3*a*(∑ i ∈ D, crossoverDefectPenalty (x i)) ≤ ∑ i, E i := by
  intro y
  let p := (finRotate n).symm
  let I := crossoverRegularScalarEdges D
  let f (i : Fin n) := if i ∈ D then crossoverDefectPenalty (x i) else 0
  have hEndpoint (i : Fin n) :
      (if i∈D then 1/2 else c/2)*(y i)^2+(3*a/2)*f i ≤ d*crossoverDefectPenalty (x i) := by
    by_cases hi : i ∈ D
    · simp only [hi,y,f,ite_true,zero_pow (by decide : (2:ℕ)≠0),mul_zero,zero_add]
      exact mul_le_mul_of_nonneg_right ha (le_min (sq_nonneg _) (abs_nonneg _))
    · have hSq : (x i)^2 ≤ |x i| := by
        rw [← sq_abs,pow_two]
        exact mul_le_of_le_one_right (abs_nonneg _) (hX i hi)
      simp only [hi,y,f,ite_false,mul_zero,add_zero,crossoverDefectPenalty,min_eq_left hSq]
      exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)
  have hEdge (i : Fin n) :
      (y ⬝ᵥ crossoverDefectEdgePrecision q c D i *ᵥ y) +
        (if i∈I then rem i else 0)+(3*a/2)*(f (p i)+f i)≤E i := by
    by_cases hi : p i ∈ D ∨ i ∈ D
    · have hiI : i ∉ I := by
        intro he
        have h := (Finset.mem_filter.mp he).2
        exact hi.elim h.1 h.2
      have h := add_le_add (hEndpoint (p i)) (hEndpoint i)
      have hBad' := hBad i hiI
      simp only [crossoverDefectEdgePrecision,p,ite_eq_left hi,ite_eq_right hiI,add_zero,
        crossoverPairPrecision_form]
      linarith only [h,hBad']
    · have hGood' : p i ∉ D ∧ i ∉ D := not_or.mp hi
      have hiI : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hGood'⟩
      rw [hGood i hiI]
      simp only [crossoverDefectEdgePrecision,p,ite_eq_right hi,ite_eq_left hiI,
        crossoverPairPrecision_form,y,f,ite_eq_right hGood'.1,ite_eq_right hGood'.2,
        add_zero,mul_zero]
      unfold crossoverScalarActionQuadratic
      ring_nf
      exact le_rfl
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hEdge i)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at h
  have hf : (∑ i, f i) = ∑ i ∈ D, crossoverDefectPenalty (x i) := by
    simp only [f,Finset.sum_ite_mem,Finset.univ_inter]
  rw [Equiv.sum_comp p f,hf,Finset.sum_ite_mem,Finset.univ_inter] at h
  simp only [crossoverDefectPrecision,Matrix.sum_mulVec,dotProduct_sum]
  refine le_trans ?_ h
  change _ + (∑ i ∈ I, rem i) + _ ≤ _
  ring_nf
  exact le_rfl

end NHBandPoisson
