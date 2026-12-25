module

public import NHBandPoisson.CrossoverGaussianWickTriples

/-! Wick ordering commutes with expanding each entry of a cubic in
the independent innovation coordinates. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [Fintype I] in
private theorem crossoverTripleMultiplicity_val (u : Fin 3 → I) (i : I) :
    (crossoverTripleMultiplicity u i).val =
      (if u 0=i then 1 else 0)+(if u 1=i then 1 else 0)+(if u 2=i then 1 else 0) := by
  change (Finset.univ.filter fun j ↦ u j=i).card = _
  rw [Finset.card_filter, Fin.sum_univ_three]

theorem crossoverWickTriple_eq_cubic_sub (u : Fin 3 → I) (x : I → ℝ) :
    crossoverWickTriple u x = x (u 0)*x (u 1)*x (u 2)
      - ((if u 0=u 1 then x (u 2) else 0) + (if u 0=u 2 then x (u 1) else 0) +
          (if u 1=u 2 then x (u 0) else 0)) := by
  unfold crossoverWickTriple
  let S : Finset I := {u 0,u 1,u 2}
  rw [← Finset.prod_subset (Finset.subset_univ S)]
  swap
  · intro i _ hi
    have h : u 0≠i ∧ u 1≠i ∧ u 2≠i := by simpa [S,eq_comm (a := i)] using hi
    have h0 : crossoverTripleMultiplicity u i = 0 := by
      apply Fin.ext
      simp [crossoverTripleMultiplicity_val,h.1,h.2.1,h.2.2]
    simp [crossoverWickHermite,h0]
  have hH (i : I) :
      crossoverWickHermite (crossoverTripleMultiplicity u i) (x i) =
        if (crossoverTripleMultiplicity u i).val=0 then 1
        else if (crossoverTripleMultiplicity u i).val=1 then x i
        else if (crossoverTripleMultiplicity u i).val=2 then (x i)^2-1
        else (x i)^3-3*x i := by
    simp only [crossoverWickHermite,Fin.ext_iff]
    rfl
  by_cases h01 : u 0=u 1
  · by_cases h02 : u 0=u 2
    · have h12 : u 1=u 2 := h01.symm.trans h02
      simp [S,hH,crossoverTripleMultiplicity_val,h01,h12]
      ring
    · have h12 : u 1≠u 2 := h01 ▸ h02
      simp [S,hH,crossoverTripleMultiplicity_val,h01,h12,Ne.symm h12,
        Finset.prod_pair h12]
      ring
  · by_cases h02 : u 0=u 2
    · have h12 : u 1≠u 2 := h02 ▸ Ne.symm h01
      simp [S,hH,crossoverTripleMultiplicity_val,h02,h12,Ne.symm h12]
      ring
    · by_cases h12 : u 1=u 2
      · simp [S,hH,crossoverTripleMultiplicity_val,h02,h12,Ne.symm h02,
          Finset.prod_pair h02]
        ring
      · rw [show S = insert (u 0) {u 1,u 2} from rfl,Finset.prod_insert,Finset.prod_pair h12]
        · simp [hH,crossoverTripleMultiplicity_val,h01,h02,h12,Ne.symm h01,Ne.symm h02,
            Ne.symm h12,mul_assoc]
        · simp [h01,h02]

/-- The contraction of two finite linear forms in unit-variance
independent coordinates. -/
def crossoverInnovationContraction (S : Finset ℕ) (w : ℕ → ℝ)
    (u v : ℕ → I) : ℝ :=
  ∑ j ∈ S, ∑ k ∈ S, if u j = v k then w j*w k else 0

/-- Expanding the three linear forms expresses their Wick product
as the weighted sum of their coordinate Wick triples. -/
theorem sum_crossoverWickTriple_innovations (S : Finset ℕ) (w : ℕ → ℝ)
    (u v z : ℕ → I) (x : I → ℝ) :
    let U := ∑ j ∈ S, w j*x (u j)
    let V := ∑ j ∈ S, w j*x (v j)
    let Z := ∑ j ∈ S, w j*x (z j)
    (∑ j ∈ S ×ˢ (S ×ˢ S), w j.1*w j.2.1*w j.2.2 *
      crossoverWickTriple ![u j.1,v j.2.1,z j.2.2] x) =
      U*V*Z - (crossoverInnovationContraction S w u v*Z +
        crossoverInnovationContraction S w u z*V +
        crossoverInnovationContraction S w v z*U) := by
  intro U V Z
  have hP : U*V*Z = ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S,
      (w j*x (u j))*(w k*x (v k))*(w l*x (z l)) := by
    rw [mul_assoc,show U*(V*Z) = ∑ j ∈ S, (w j*x (u j))*(V*Z) from Finset.sum_mul ..]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show V*Z = ∑ k ∈ S, (w k*x (v k))*Z from Finset.sum_mul ..,Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_assoc,show Z=∑ l ∈ S, w l*x (z l) from rfl, Finset.mul_sum]
  let P (a b : I) (c d : ℕ) := if a=b then w c*w d else 0
  have hUV : crossoverInnovationContraction S w u v*Z =
      ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S, P (u j) (v k) j k*(w l*x (z l)) := by
    change (∑ j ∈ S, ∑ k ∈ S, P (u j) (v k) j k)*(∑ l ∈ S, w l*x (z l)) = _
    simp_rw [Finset.sum_mul,Finset.mul_sum]
  have hUZ : crossoverInnovationContraction S w u z*V =
      ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S, P (u j) (z l) j l*(w k*x (v k)) := by
    change (∑ j ∈ S, ∑ l ∈ S, P (u j) (z l) j l)*(∑ k ∈ S, w k*x (v k)) = _
    simp_rw [Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_comm]
  have hVZ : crossoverInnovationContraction S w v z*U =
      ∑ j ∈ S, ∑ k ∈ S, ∑ l ∈ S, P (v k) (z l) k l*(w j*x (u j)) := by
    change (∑ k ∈ S, ∑ l ∈ S, P (v k) (z l) k l)*(∑ j ∈ S, w j*x (u j)) = _
    rw [mul_comm]
    simp_rw [Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hP,hUV,hUZ,hVZ]
  simp only [Finset.sum_product,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
    Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [crossoverWickTriple_eq_cubic_sub,show (![u j,v k,z l] : Fin 3 → I) 0=u j from rfl,
    show (![u j,v k,z l] : Fin 3 → I) 1=v k from rfl,
    show (![u j,v k,z l] : Fin 3 → I) 2=z l from rfl,P]
  split_ifs <;> ring

end NHBandPoisson
