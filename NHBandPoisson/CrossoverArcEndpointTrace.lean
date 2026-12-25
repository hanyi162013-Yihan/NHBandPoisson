module

public import NHBandPoisson.CrossoverArcRestrictionDiagonalCofactor

/-! At zero source the cofactor trace is linear in its mark. The two
interpolation endpoints are the traces of the pencils on the two supports. -/

@[expose] public noncomputable section

open Matrix Polynomial
open scoped BigOperators

namespace NHBandPoisson

variable {W L : ℕ}
local notation "I" => Site W L
local notation "M" => BandMatrix W L

def crossoverArcSiteIndicator (S : Finset I) (i : I) : ℂ :=
  if i∈S then 1 else 0

theorem crossoverArcRestrictionWeight_zero (U V : Finset I) (hVU : V⊆U) (i : I) :
    crossoverArcRestrictionWeight U V 0 i=crossoverArcSiteIndicator U i := by
  by_cases hi : i∈V
  · simp [crossoverArcRestrictionWeight,crossoverArcSiteIndicator,hi,hVU hi]
  · simp [crossoverArcRestrictionWeight,crossoverArcSiteIndicator,hi]

theorem crossoverArcRestrictionWeight_one (U V : Finset I) (i : I) :
    crossoverArcRestrictionWeight U V 1 i=crossoverArcSiteIndicator V i := by
  by_cases hi : i∈V <;> by_cases hj : i∈U <;>
    simp [crossoverArcRestrictionWeight,crossoverArcSiteIndicator,hi,hj]

/-- Read the cofactor trace of the pencil restricted to a single support. -/
def crossoverArcEndpointTrace (U : Finset I) (A : M) (H η : I → ℂ)
    (ε : ℂ) (f : ℂ → ℂ) : ℂ :=
  crossoverArcRestrictionTrace U U A H η ε 0 f 0

theorem crossoverArcRestrictionTrace_congr_weight
    (U V U' V' : Finset I) (hVU : V⊆U) (hVU' : V'⊆U') (A : M)
    (H η : I→ℂ) (ε σ s t : ℂ) (f : ℂ→ℂ)
    (hG : ∀ i,crossoverArcRestrictionWeight U V s i=crossoverArcRestrictionWeight U' V' t i) :
    crossoverArcRestrictionTrace U V A H η ε σ f s=
      crossoverArcRestrictionTrace U' V' A H η ε σ f t := by
  have hP (z : ℂ) :
      crossoverArcRestrictionPencilPolynomial U V A H η ε s z=
        crossoverArcRestrictionPencilPolynomial U' V' A H η ε t z := by
    apply Polynomial.funext
    intro u
    rw [eval_crossoverArcRestrictionPencilPolynomial U V hVU,
      eval_crossoverArcRestrictionPencilPolynomial U' V' hVU']
    simp only [crossoverArcRestrictionMatrix,hG]
  simp only [crossoverArcRestrictionTrace,crossoverArcRestrictionRootWeight,hP]

theorem crossoverArcEndpointTrace_congr_profile
    (U : Finset I) (A : M) (H H' : I→ℂ) (hH : ∀ i∈U,H i=H' i)
    (η : I→ℂ) (ε : ℂ) (f : ℂ→ℂ) :
    crossoverArcEndpointTrace U A H η ε f=crossoverArcEndpointTrace U A H' η ε f := by
  have hP (z : ℂ) :
      crossoverArcRestrictionPencilPolynomial U U A H η ε 0 z=
        crossoverArcRestrictionPencilPolynomial U U A H' η ε 0 z := by
    apply Polynomial.funext
    intro u
    rw [eval_crossoverArcRestrictionPencilPolynomial U U (Finset.Subset.refl _),
      eval_crossoverArcRestrictionPencilPolynomial U U (Finset.Subset.refl _)]
    unfold crossoverArcRestrictionMatrix
    congr 3
    funext i
    rw [crossoverArcRestrictionWeight_zero U U (Finset.Subset.refl _)]
    by_cases hi : i∈U
    · rw [hH i hi]
    · simp [crossoverArcSiteIndicator,hi]
  simp only [crossoverArcEndpointTrace,crossoverArcRestrictionTrace,crossoverArcRestrictionRootWeight,hP]

theorem crossoverArcRestrictionTrace_zero_eq_endpoint
    (U V : Finset I) (hVU : V⊆U) (A : M) (H η : I→ℂ) (ε : ℂ) (f : ℂ→ℂ) :
    crossoverArcRestrictionTrace U V A H η ε 0 f 0=crossoverArcEndpointTrace U A H η ε f := by
  apply crossoverArcRestrictionTrace_congr_weight U V U U hVU (Finset.Subset.refl _)
  intro i
  rw [crossoverArcRestrictionWeight_zero U V hVU,crossoverArcRestrictionWeight_zero U U (Finset.Subset.refl _)]

theorem crossoverArcRestrictionTrace_one_eq_endpoint
    (U V : Finset I) (hVU : V⊆U) (A : M) (H η : I→ℂ) (ε : ℂ) (f : ℂ→ℂ) :
    crossoverArcRestrictionTrace U V A H η ε 0 f 1=crossoverArcEndpointTrace V A H η ε f := by
  apply crossoverArcRestrictionTrace_congr_weight U V V V hVU (Finset.Subset.refl _)
  intro i
  rw [crossoverArcRestrictionWeight_one U V,crossoverArcRestrictionWeight_zero V V (Finset.Subset.refl _)]

theorem crossoverArcRestrictionMatrix_at_zeroSource
    (U V : Finset I) (A : M) (H η : I→ℂ) (ε s u : ℂ) :
    crossoverArcRestrictionMatrix U V A H η ε s 0 u=crossoverArcRestrictionMatrix U V A H 0 ε s 0 u := by
  simp [crossoverArcRestrictionMatrix]

theorem crossoverArcRestrictionPencilPolynomial_at_zeroSource
    (U V : Finset I) (hVU : V⊆U) (A : M) (H η : I→ℂ) (ε s : ℂ) :
    crossoverArcRestrictionPencilPolynomial U V A H η ε s 0=
      crossoverArcRestrictionPencilPolynomial U V A H 0 ε s 0 := by
  apply Polynomial.funext
  intro u
  rw [eval_crossoverArcRestrictionPencilPolynomial U V hVU,
    eval_crossoverArcRestrictionPencilPolynomial U V hVU,crossoverArcRestrictionMatrix_at_zeroSource]

theorem crossoverArcRestrictionRootWeight_sum_marks
    {J : Type*} [Fintype J] (U V : Finset I) (hVU : V⊆U) (A : M) (H : I→ℂ)
    (η : J→I→ℂ) (ε s u : ℂ) :
    crossoverArcRestrictionRootWeight U V A H (fun i ↦ ∑ j,η j i) ε s 0 u=
      ∑ j,crossoverArcRestrictionRootWeight U V A H (η j) ε s 0 u := by
  let Y := crossoverArcRestrictionMatrix U V A H 0 ε s 0 u
  let p := crossoverArcRestrictionPencilPolynomial U V A H 0 ε s 0
  have hD (η' : I→ℂ) : crossoverArcRestrictionRootWeight U V A H η' ε s 0 u=
      -(∑ i,(ε*η' i)*(principalMinor Y i).det)/p.derivative.eval u := by
    unfold crossoverArcRestrictionRootWeight
    rw [(crossoverArcRestrictionPencil_diagonalCofactors U V hVU A H η' ε s 0 u).2.1,
      crossoverArcRestrictionMatrix_at_zeroSource,crossoverArcRestrictionPencilPolynomial_at_zeroSource U V hVU]
  simp only [hD,Finset.mul_sum,Finset.sum_mul,← Finset.sum_neg_distrib,← Finset.sum_div]
  congr 2
  exact Finset.sum_comm

theorem crossoverArcEndpointTrace_sum_marks
    {J : Type*} [Fintype J] (U : Finset I) (A : M) (H : I→ℂ)
    (η : J→I→ℂ) (ε : ℂ) (f : ℂ→ℂ) :
    crossoverArcEndpointTrace U A H (fun i ↦ ∑ j,η j i) ε f=
      ∑ j,crossoverArcEndpointTrace U A H (η j) ε f := by
  unfold crossoverArcEndpointTrace crossoverArcRestrictionTrace
  have hP (η' : I→ℂ) := crossoverArcRestrictionPencilPolynomial_at_zeroSource U U (Finset.Subset.refl _) A H η' ε 0
  simp only [hP,crossoverArcRestrictionRootWeight_sum_marks U U (Finset.Subset.refl _),Finset.sum_mul]
  exact Finset.sum_comm

theorem crossoverArcEndpointTrace_indicator
    (U : Finset I) (A : M) (H : I→ℂ) (ε : ℂ) (f : ℂ→ℂ)
    (hSep : (crossoverArcRestrictionPencilPolynomial U U A H 0 ε 0 0).Separable) :
    crossoverArcEndpointTrace U A H (crossoverArcSiteIndicator U) ε f=
      ∑ u∈(crossoverArcRestrictionPencilPolynomial U U A H 0 ε 0 0).roots.toFinset,f u := by
  classical
  let η := crossoverArcSiteIndicator U
  let p := crossoverArcRestrictionPencilPolynomial U U A H 0 ε 0 0
  have hP : crossoverArcRestrictionPencilPolynomial U U A H η ε 0 0=p :=
    crossoverArcRestrictionPencilPolynomial_at_zeroSource U U (Finset.Subset.refl _) A H η ε 0
  unfold crossoverArcEndpointTrace crossoverArcRestrictionTrace
  change (∑ u∈(crossoverArcRestrictionPencilPolynomial U U A H η ε 0 0).roots.toFinset,
    crossoverArcRestrictionRootWeight U U A H η ε 0 0 u*f u)=_
  rw [hP]
  apply Finset.sum_congr rfl
  intro u hu
  have hN : p.derivative.eval u≠0 :=
    eval_derivative_ne_zero_of_root_separable hSep (Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp hu))
  have hC := crossoverArcRestrictionPencil_diagonalCofactors U U (Finset.Subset.refl _) A H η ε 0 0 u
  have hDer : deriv (fun t ↦ (crossoverArcRestrictionPencilPolynomial U U A H η ε 0 t).eval u) 0=
      -p.derivative.eval u := by
    rw [hC.2.1,← hP,hC.1]
    simp only [← Finset.sum_neg_distrib,crossoverArcRestrictionWeight_zero U U (Finset.Subset.refl _),
      neg_mul,neg_neg,η]
  rw [crossoverArcRestrictionRootWeight,hDer,neg_neg,hP,div_self hN,one_mul]

end NHBandPoisson
