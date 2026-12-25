module

public import NHBandPoisson.JointPhaseGroupGram

/-! The phase-dependent part of the potential is exactly a sum of
independent relative bond phase tilts. -/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace NHBandPoisson

variable {n : ℕ}

theorem phaseQuadraticEnergy_tridiagonal_unit (B : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (hB : B.IsHermitian) (hS : ∀ i j, ¬OpenAdjacent i j → B i j=0)
    (ε : Fin (n+1) → ℂ) (hε : ∀ j, ‖ε j‖=1) :
    phaseQuadraticEnergy B ε=(∑ i, (B i i).re)+
      2*(∑ e : Fin n, (B e.castSucc e.succ*pathPhaseRelative ε e).re) := by
  let F (i j : Fin (n+1)) := conj (ε i)*B i j*ε j
  have he : phaseQuadraticEnergy B ε=(∑ i, ∑ j, F i j).re := by
    simp only [phaseQuadraticEnergy,dotProduct,Matrix.mulVec,Pi.star_apply,Complex.star_def,
      Finset.mul_sum,F,mul_assoc]
  rw [he,sum_openTridiagonal_eq F (fun i j hij ↦ by simp [F,hS i j hij])]
  have hD (i : Fin (n+1)) : F i i=B i i := by
    have hU : conj (ε i)*ε i=1 := by
      rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,hε i,one_pow,Complex.ofReal_one]
    unfold F
    rw [show conj (ε i)*B i i*ε i=(conj (ε i)*ε i)*B i i by ring,hU,one_mul]
  have hUp (e : Fin n) : F e.castSucc e.succ=B e.castSucc e.succ*pathPhaseRelative ε e := by
    unfold F pathPhaseRelative
    ring
  have hPair (e : Fin n) : (F e.succ e.castSucc).re=(F e.castSucc e.succ).re := by
    have h := congrArg (fun A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ ↦ A e.succ e.castSucc) hB.eq
    change conj (B e.castSucc e.succ)=B e.succ e.castSucc at h
    have hc : F e.succ e.castSucc=conj (F e.castSucc e.succ) := by
      simp only [F,← h,map_mul,Complex.conj_conj]
      ring
    rw [hc,Complex.conj_re]
  simp only [Complex.add_re,Complex.re_sum,hD,hPair,hUp]
  ring

noncomputable def pathPhasePotentialBase (A : Matrix (Fin (2*n+1)) (Fin (2*n+1)) ℂ) (κ : ℝ)
    (g : Fin (2*n+1) → ℂ) : ℝ :=
  (∑ j, (pathPhaseGroupedQuadratic A g j j).re)+
    κ*(∑ i∈pathPhaseVertexMask n, phaseRadialRemainder (‖g i‖^2))

noncomputable def pathPhaseBondTilt (A : Matrix (Fin (2*n+1)) (Fin (2*n+1)) ℂ) (W : ℝ)
    (g : Fin (2*n+1) → ℂ) (e : Fin n) : ℂ :=
  ((-2*W:ℝ):ℂ)*pathPhaseGroupedQuadratic A g e.castSucc e.succ

theorem phaseGibbsEnergy_pathPhaseRotateCoordinates
    (A : Matrix (Fin (2*n+1)) (Fin (2*n+1)) ℂ) (hA : A.IsHermitian)
    (hS : ∀ i j, A i j≠0 → openBlockDistance i j≤2)
    (κ : ℝ) (g : Fin (2*n+1) → ℂ) (ε : Fin (n+1) → ℂ) (hε : ∀ j, ‖ε j‖=1) :
    phaseGibbsEnergy A (pathPhaseVertexMask n) κ (pathPhaseRotateCoordinates ε g)=
      pathPhasePotentialBase A κ g+
        2*(∑ e : Fin n, (pathPhaseGroupedQuadratic A g e.castSucc e.succ*pathPhaseRelative ε e).re) := by
  have hNorm (i : Fin (2*n+1)) : ‖pathPhaseRotateCoordinates ε g i‖=‖g i‖ := by
    simp only [pathPhaseRotateCoordinates,norm_mul,hε,one_mul]
  rw [phaseGibbsEnergy,phaseQuadraticEnergy_pathPhaseRotateCoordinates,
    phaseQuadraticEnergy_tridiagonal_unit _ (isHermitian_pathPhaseGroupedQuadratic A hA g)
      (pathPhaseGroupedQuadratic_supported A hS g) ε hε]
  simp only [hNorm,pathPhasePotentialBase]
  ring

theorem exp_phaseGibbsEnergy_prefix_factor
    (A : Matrix (Fin (2*n+1)) (Fin (2*n+1)) ℂ) (hA : A.IsHermitian)
    (hS : ∀ i j, A i j≠0 → openBlockDistance i j≤2)
    (κ W : ℝ) (g : Fin (2*n+1) → ℂ) (θ : Fin n → PhaseAngleCircle) :
    Real.exp (-W*phaseGibbsEnergy A (pathPhaseVertexMask n) κ
      (pathPhaseRotateCoordinates (pathPhasePrefixUnit θ) g))=
      Real.exp (-W*pathPhasePotentialBase A κ g)*
        ∏ e, Real.exp (pathPhaseBondTilt A W g e*phaseOnAngle (θ e)).re := by
  rw [phaseGibbsEnergy_pathPhaseRotateCoordinates A hA hS κ g _ (norm_pathPhasePrefixUnit θ),← Real.exp_sum,
    ← Real.exp_add]
  congr 1
  simp only [pathPhaseRelative_prefixUnit,pathPhaseBondTilt,mul_assoc,Complex.re_ofReal_mul,← Finset.mul_sum]
  ring

end NHBandPoisson
