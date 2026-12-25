module

public import NHBandPoisson.CrossoverArcRestrictionDiagonalCofactor

/-! The ordinary spectral derivative on the restriction surface is
the evaluation of a second polynomial in the pencil parameter. -/

@[expose] public noncomputable section

open Matrix Polynomial
open scoped BigOperators

namespace NHBandPoisson

variable {W l : ℕ}
local notation "I" => Site W l
local notation "M" => BandMatrix W l

def crossoverWeightedPencilOrdinaryCofactorPolynomial {K : Type*} [CommRing K]
    (S : Finset I) (A : Matrix I I K) (v : I→K) : K[X] :=
  ∑ i, crossoverWeightedPencilPolynomial (Finset.univ.filter (fun j : DeletedSite i ↦ j.val∈S))
    (A.submatrix (Subtype.val : DeletedSite i→I) Subtype.val) (fun j ↦ v j.val)

theorem map_crossoverWeightedPencilOrdinaryCofactorPolynomial
    {K K' : Type*} [CommRing K] [CommRing K'] (f : K→+*K')
    (S : Finset I) (A : Matrix I I K) (v : I→K) :
    (crossoverWeightedPencilOrdinaryCofactorPolynomial S A v).map f=
      crossoverWeightedPencilOrdinaryCofactorPolynomial S (A.map f) (fun i ↦ f (v i)) := by
  change Polynomial.mapRingHom f (crossoverWeightedPencilOrdinaryCofactorPolynomial S A v)=_
  rw [crossoverWeightedPencilOrdinaryCofactorPolynomial,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (crossoverWeightedPencilPolynomial _ _ _).map f=crossoverWeightedPencilPolynomial _ _ _
  rw [map_crossoverWeightedPencilPolynomial]
  rfl

theorem natDegree_crossoverWeightedPencilOrdinaryCofactorPolynomial_le
    {K : Type*} [CommRing K] (S : Finset I) (A : Matrix I I K) (v : I→K) :
    (crossoverWeightedPencilOrdinaryCofactorPolynomial S A v).natDegree≤S.card := by
  unfold crossoverWeightedPencilOrdinaryCofactorPolynomial
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  refine (natDegree_crossoverWeightedPencilPolynomial_le _ _ _).trans ?_
  exact Finset.card_le_card_of_injOn Subtype.val
    (fun j hj ↦ (Finset.mem_filter.mp hj).2) Subtype.val_injective.injOn

theorem eval_crossoverWeightedPencilOrdinaryCofactorPolynomial
    (S : Finset I) (A : M) (v : I→ℂ) (u : ℂ) :
    (crossoverWeightedPencilOrdinaryCofactorPolynomial S A v).eval u=
      ∑ i,(principalMinor (A+Matrix.diagonal (fun j ↦ if j∈S then v j*u else 0)) i).det := by
  change Polynomial.evalRingHom u (crossoverWeightedPencilOrdinaryCofactorPolynomial S A v)=_
  rw [crossoverWeightedPencilOrdinaryCofactorPolynomial,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (crossoverWeightedPencilPolynomial _ _ _).eval u=_
  rw [eval_crossoverWeightedPencilPolynomial]
  apply congrArg Matrix.det
  ext j k
  by_cases hjk : j=k
  · subst k
    simp [principalMinor,Matrix.submatrix_apply]
  · have h : j.val≠k.val := fun he ↦ hjk (Subtype.ext he)
    simp [principalMinor,Matrix.submatrix_apply,Matrix.diagonal_apply_ne _ hjk,
      Matrix.diagonal_apply_ne _ h]

theorem crossoverArcCharpoly_derivative_zero_ne_of_cofactor_sum (Y : M)
    (h : (∑ i,(principalMinor Y i).det)≠0) : Y.charpoly.derivative.eval 0≠0 := by
  let z := ∑ i,(principalMinor Y i).det
  let B : M := Matrix.diagonal (fun _ ↦ (-1:ℂ))
  let detLine (t : ℂ) := (Y+t • B).det
  have hD : HasDerivAt detLine (-z) 0 := by
    simpa only [detLine,B,z,sub_zero,neg_one_mul,Finset.sum_neg_distrib] using
      hasDerivAt_crossoverArc_det_diagonalCurve Y (fun _ ↦ (-1:ℂ)) 0
  have he (t : ℂ) : Y.charpoly.eval t=(-1:ℂ)^(Fintype.card I)*detLine t := by
    rw [Matrix.eval_charpoly]
    have hM : Matrix.scalar I t-Y=-(Y+t • B) := by
      ext i j
      by_cases hij : i=j
      · subst j
        simp [Matrix.scalar_apply,Matrix.smul_apply,B]
        ring
      · simp [Matrix.scalar_apply,Matrix.smul_apply,B,Matrix.diagonal_apply_ne _ hij]
    rw [hM,Matrix.det_neg]
  have hd := ((hD.const_mul ((-1:ℂ)^(Fintype.card I))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall he))
  rw [((Y.charpoly).hasDerivAt 0).unique hd]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (neg_ne_zero.mpr h)

end NHBandPoisson
