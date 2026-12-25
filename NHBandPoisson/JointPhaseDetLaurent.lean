module

public import NHBandPoisson.JointPhaseRowFactoring
public import NHBandPoisson.TiltedCirclePrefixMultiplier
public import Mathlib.Data.Fintype.Powerset

/-! The squared determinant after row factoring is a Laurent polynomial
whose exponent in each relative bond phase is at most two. -/

@[expose] public section

open scoped Matrix NNReal ComplexConjugate

namespace NHBandPoisson

variable {n : ℕ} {J : Type*} [Fintype J] [DecidableEq J]

def pathPhaseSubsetExponent (s : Finset (Fin n)) (e : Fin n) : ℤ :=
  if e∈s then 1 else 0

def pathPhasePairExponent (s : Finset (Fin n) × Finset (Fin n)) (e : Fin n) : ℤ :=
  pathPhaseSubsetExponent s.1 e+pathPhaseSubsetExponent s.2 e

theorem pathPhasePairExponent_bounds (s : Finset (Fin n) × Finset (Fin n)) (e : Fin n) :
    0≤pathPhasePairExponent s e ∧ pathPhasePairExponent s e≤2 := by
  unfold pathPhasePairExponent pathPhaseSubsetExponent
  split_ifs <;> decide

theorem prod_pathPhaseSubsetExponent (x : Fin n → ℂ) (s : Finset (Fin n)) :
    (∏ e, x e^pathPhaseSubsetExponent s e)=(∏ e∈s, x e) := by
  have h (e : Fin n) : x e^pathPhaseSubsetExponent s e=if e∈s then x e else 1 := by
    by_cases he : e∈s <;> simp [pathPhaseSubsetExponent,he]
  simp only [h,Finset.prod_ite_mem,Finset.univ_inter]

theorem norm_pathPhaseEdgeRowFactor (ε : Fin (n+1) → ℂ) (hε : ∀ j, ‖ε j‖₊=1)
    (p : Fin (n+1) ⊕ J) : ‖pathPhaseEdgeRowFactor ε p‖=1 := by
  rcases p with p | p
  · refine Fin.lastCases ?_ (fun e ↦ ?_) p
    · simp [pathPhaseEdgeRowFactor]
    · simpa only [pathPhaseEdgeRowFactor,Sum.elim_inl,Fin.lastCases_castSucc,coe_nnnorm,NNReal.coe_one] using
        congrArg NNReal.toReal (hε e.castSucc)
  · simp [pathPhaseEdgeRowFactor]

theorem exists_pathPhaseRotatedBlocks_detLaurent (β : J → Fin (n+1)) (y : Fin n → ℂ) (anchor : ℂ)
    (E : Matrix (Fin (n+1)) J ℂ) (F : Matrix J (Fin (n+1)) ℂ) (Z : Matrix J J ℂ)
    (hLast : ∀ j, E (Fin.last n) j=0)
    (hNear : ∀ (e : Fin n) j, E e.castSucc j≠0 → β j=e.castSucc ∨ β j=e.succ) :
    ∃ c : (Finset (Fin n) × Finset (Fin n)) → ℂ,
      ∀ (ε : Fin (n+1) → ℂ), (∀ j, ‖ε j‖₊=1) → ∀ θ : Fin n → PhaseAngleCircle,
        (∀ e, pathPhaseRelative ε e=phaseOnAngle (θ e)) →
        ‖(pathPhaseRotatedBlocks β y anchor E F Z ε).det‖^4=
          ‖phaseCircleLaurentPolynomial c pathPhasePairExponent θ‖^2 := by
  let A := pathPhaseFactoredBase β y anchor E F Z
  let u (e : Fin n) : Fin (n+1) ⊕ J → ℂ := pathPhaseEdgeMatrixRow e
  let v := pathPhaseEdgeMatrixRight β E
  obtain ⟨b,hb⟩ := exists_det_rankOne_multiaffine u v (Finset.univ : Finset (Fin n))
  refine ⟨fun s ↦ b s.1 A*b s.2 A,fun ε hε θ hθ ↦ ?_⟩
  rw [pathPhaseRotatedBlocks_factor β y anchor E F Z hLast hNear ε hε,Matrix.det_mul,Matrix.det_diagonal]
  simp only [norm_mul,norm_prod,norm_pathPhaseEdgeRowFactor ε hε,Finset.prod_const_one,one_mul]
  change ‖(A+∑ e, pathPhaseRelative ε e • Matrix.vecMulVec (u e) (v e)).det‖^4=_
  rw [hb A,Finset.powerset_univ]
  simp only [hθ]
  let x (s : Finset (Fin n)) := (∏ e∈s, phaseOnAngle (θ e))*b s A
  have hPoly :
      phaseCircleLaurentPolynomial (fun s ↦ b s.1 A*b s.2 A) pathPhasePairExponent θ=(∑ s, x s)^2 := by
    rw [phaseCircleLaurentPolynomial,Fintype.sum_prod_type,pow_two,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    have h (e : Fin n) : phaseOnAngle (θ e)^(pathPhasePairExponent (s,t) e)=
        phaseOnAngle (θ e)^pathPhaseSubsetExponent s e*phaseOnAngle (θ e)^pathPhaseSubsetExponent t e := by
      unfold pathPhasePairExponent
      exact zpow_add₀ (by intro h; simpa [h] using norm_phaseOnAngle (θ e)) _ _
    simp only [h,Finset.prod_mul_distrib,prod_pathPhaseSubsetExponent,x]
    ring
  rw [hPoly,norm_pow,← pow_mul]

end NHBandPoisson
