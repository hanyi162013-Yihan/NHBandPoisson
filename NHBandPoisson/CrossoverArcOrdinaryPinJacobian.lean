module

public import NHBandPoisson.CrossoverArcOrdinaryPinRegularity
public import NHBandPoisson.CrossoverArcRestrictionFirstMoment

/-! Shifting the matrix at a restriction root gives the ordinary
spectral pin. The ratio of the two scalar Jacobians cancels the
canonical velocity denominators in both restriction marks. -/

@[expose] public noncomputable section

open Matrix Polynomial MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

variable {W l : ℕ}
local notation "I" => Site W l
local notation "M" => BandMatrix W l

def crossoverArcOrdinaryPinOffset (U V : Finset I) (H η : I→ℂ) (ε s σ u : ℂ) (i : I) : ℂ :=
  ε*(H i*crossoverArcRestrictionWeight U V s i+σ*η i+
    u*(1-crossoverArcRestrictionWeight U V s i))

def crossoverArcOrdinaryPinMatrix (U V : Finset I) (A : M) (H η : I→ℂ) (ε s σ u : ℂ) : M :=
  A+Matrix.diagonal (crossoverArcOrdinaryPinOffset U V H η ε s σ u)

theorem crossoverArcOrdinaryPinMatrix_sub_eq (U V : Finset I) (A : M) (H η : I→ℂ) (ε s σ u : ℂ) :
    crossoverArcOrdinaryPinMatrix U V A H η ε s σ u-(ε*u) • (1:M)=
      crossoverArcRestrictionMatrix U V A H η ε s σ u := by
  ext i j
  by_cases h : i=j
  · subst j
    simp [crossoverArcOrdinaryPinMatrix,crossoverArcOrdinaryPinOffset,crossoverArcRestrictionMatrix,
      Matrix.smul_apply]
    ring
  · simp [crossoverArcOrdinaryPinMatrix,crossoverArcRestrictionMatrix,Matrix.smul_apply,
      Matrix.diagonal_apply_ne _ h,Matrix.one_apply_ne h]

theorem crossoverArcOrdinaryPin_pencilMatrix_eq
    (U V : Finset I) (A : M) (H η : I→ℂ) (ε s σ u : ℂ) :
    crossoverArcRestrictionMatrix Finset.univ Finset.univ
      (crossoverArcOrdinaryPinMatrix U V A H η ε s σ u) (fun _ ↦ 0) (fun _ ↦ 0) ε 0 0 u=
      crossoverArcRestrictionMatrix U V A H η ε s σ u := by
  rw [← crossoverArcOrdinaryPinMatrix_sub_eq U V A H η ε s σ u]
  ext i j
  by_cases h : i=j
  · subst j
    simp [crossoverArcRestrictionMatrix,crossoverArcRestrictionWeight,Matrix.smul_apply,sub_eq_add_neg]
  · simp [crossoverArcRestrictionMatrix,Matrix.diagonal_apply_ne _ h,
      Matrix.smul_apply,Matrix.one_apply_ne h]

def crossoverArcOrdinaryPencil (ε : ℂ) (A : M) : ℂ[X] :=
  crossoverArcRestrictionPencilPolynomial Finset.univ Finset.univ A (fun _ ↦ 0) (fun _ ↦ 0) ε 0 0

theorem crossoverArcOrdinaryPinPencil_eval_eq (U V : Finset I) (hVU : V⊆U)
    (A : M) (H η : I→ℂ) (ε s σ u : ℂ) :
    (crossoverArcOrdinaryPencil ε (crossoverArcOrdinaryPinMatrix U V A H η ε s σ u)).eval u=
      (crossoverArcRestrictionPencilPolynomial U V A H η ε s σ).eval u := by
  unfold crossoverArcOrdinaryPencil
  rw [eval_crossoverArcRestrictionPencilPolynomial _ _ (Finset.Subset.refl _),
    crossoverArcOrdinaryPin_pencilMatrix_eq,eval_crossoverArcRestrictionPencilPolynomial U V hVU]

theorem crossoverArcOrdinaryPinPencil_derivative_eval (U V : Finset I)
    (A : M) (H η : I→ℂ) (ε s σ u : ℂ) :
    (crossoverArcOrdinaryPencil ε (crossoverArcOrdinaryPinMatrix U V A H η ε s σ u)).derivative.eval u=
      -ε*∑ i,(principalMinor (crossoverArcRestrictionMatrix U V A H η ε s σ u) i).det := by
  let B := crossoverArcOrdinaryPinMatrix U V A H η ε s σ u
  have h := (crossoverArcRestrictionPencil_diagonalCofactors Finset.univ Finset.univ
    (Finset.Subset.refl _) B (fun _ ↦ 0) (fun _ ↦ 0) ε 0 0 u).1
  change (crossoverArcOrdinaryPencil ε B).derivative.eval u=_ at h
  rw [h,show crossoverArcRestrictionMatrix Finset.univ Finset.univ B
    (fun _ ↦ 0) (fun _ ↦ 0) ε 0 0 u=crossoverArcRestrictionMatrix U V A H η ε s σ u from
      crossoverArcOrdinaryPin_pencilMatrix_eq U V A H η ε s σ u,Finset.mul_sum]
  simp [crossoverArcRestrictionWeight]

theorem ae_crossoverArcRestrictionPencil_ordinaryDerivative_ne
    (hW : 0<W) (U V : Finset I) (hVU : V⊆U) (H η : I→ℂ)
    {ε : ℂ} (hε : ε≠0) (s σ : ℂ) :
    ∀ᵐ A ∂matrixLaw W l,∀ u : ℂ,
      (crossoverArcRestrictionPencilPolynomial U V A H η ε s σ).eval u=0 →
      (crossoverArcOrdinaryPencil ε
        (crossoverArcOrdinaryPinMatrix U V A H η ε s σ u)).derivative.eval u≠0 :=
  (ae_crossoverArcRestrictionPencil_ordinaryCofactor_sum_ne hW U V hVU H η hε s σ).mono
    (fun A hA u hu ↦ by
      rw [crossoverArcOrdinaryPinPencil_derivative_eval]
      exact mul_ne_zero (neg_ne_zero.mpr hε) (hA u hu))

private theorem norm_mul_crossoverArcRatio_cancel (a b c : ℂ) (hc : c≠0) :
    ‖c/b‖*‖a/c‖=‖a/b‖ := by
  by_cases hb : b=0
  · simp [hb]
  · rw [← norm_mul]
    congr 1
    field_simp [hb,hc]

set_option maxHeartbeats 2700000 in
theorem crossoverArcRestriction_marks_mul_ordinaryJacobian
    (U V : Finset I) (hVU : V⊆U) (A : M) (H η : I→ℂ) {ε : ℂ} (hε : ε≠0)
    (s σ u : ℂ) (f : ℂ→ℂ) :
    let Y := crossoverArcRestrictionMatrix U V A H η ε s σ u
    let B := crossoverArcOrdinaryPinMatrix U V A H η ε s σ u
    let S (b : I→ℂ) := ∑ i,b i*(principalMinor Y i).det
    let G := crossoverArcRestrictionWeight U V s
    let v (i : I) := (H i-u)*crossoverArcRestrictionWeightSlope U V i
    let ordinary := crossoverArcRestrictionPencilPolynomial Finset.univ Finset.univ B
      (fun _ ↦ 0) (fun _ ↦ 0) ε 0 0
    let p := crossoverArcRestrictionPencilPolynomial U V A H η ε s σ
    let J := ENNReal.ofReal (‖p.derivative.eval u/ordinary.derivative.eval u‖^2)
    S G≠0 →
      J*ENNReal.ofReal ‖crossoverArcRestrictionRootWeight U V A H η ε s σ u*f u‖=
        ENNReal.ofReal (‖S η/S (fun _ ↦ 1)‖*‖S G/S (fun _ ↦ 1)‖*‖f u‖) ∧
      J*crossoverArcRestrictionRootVelocityMark U V A H η ε s σ f u=
        ENNReal.ofReal (‖S η/S (fun _ ↦ 1)‖*‖S v/S (fun _ ↦ 1)‖*‖crossoverWirtingerBar f u‖) := by
  intro Y B S G v ordinary p J hG
  have hP := crossoverArcRestrictionPencil_diagonalCofactors U V hVU A H η ε s σ u
  have h₁ : p.derivative.eval u=-ε*S G := by
    unfold S
    rw [hP.1,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_assoc]
  have h₂ : deriv (fun t ↦ (crossoverArcRestrictionPencilPolynomial U V A H η ε s t).eval u) σ=ε*S η := by
    unfold S
    rw [hP.2.1,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_assoc]
  have h₃ : deriv (fun t ↦ (crossoverArcRestrictionPencilPolynomial U V A H η ε t σ).eval u) s=ε*S v := by
    unfold S
    rw [hP.2.2,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [v]; ring
  have h₄ : ordinary.derivative.eval u=-ε*S (fun _ ↦ 1) := by
    change (crossoverArcOrdinaryPencil ε B).derivative.eval u=_
    unfold S
    simpa only [one_mul] using crossoverArcOrdinaryPinPencil_derivative_eval U V A H η ε s σ u
  have hJac : J=ENNReal.ofReal (‖S G/S (fun _ ↦ 1)‖^2) := by
    unfold J
    rw [h₁,h₄,mul_div_mul_left _ _ (neg_ne_zero.mpr hε)]
  have hWeight : crossoverArcRestrictionRootWeight U V A H η ε s σ u=S η/S G := by
    unfold crossoverArcRestrictionRootWeight
    rw [h₂,show (crossoverArcRestrictionPencilPolynomial U V A H η ε s σ).derivative.eval u=-ε*S G from h₁,
      ← neg_mul,mul_div_mul_left _ _ (neg_ne_zero.mpr hε)]
  have hVelocity : crossoverArcRestrictionInterpolationVelocity U V A H η ε s σ u=S v/S G := by
    unfold crossoverArcRestrictionInterpolationVelocity
    rw [h₃,show (crossoverArcRestrictionPencilPolynomial U V A H η ε s σ).derivative.eval u=-ε*S G from h₁,
      ← neg_mul,mul_div_mul_left _ _ (neg_ne_zero.mpr hε)]
  constructor
  · rw [hJac,hWeight,← ENNReal.ofReal_mul (sq_nonneg _),norm_mul]
    congr 1
    rw [show ‖S G/S (fun _ ↦ 1)‖^2*(‖S η/S G‖*‖f u‖)=
        (‖S G/S (fun _ ↦ 1)‖*‖S η/S G‖)*‖S G/S (fun _ ↦ 1)‖*‖f u‖ by ring,
      norm_mul_crossoverArcRatio_cancel _ _ _ hG]
  · unfold crossoverArcRestrictionRootVelocityMark
    rw [hJac,hWeight,hVelocity,← ENNReal.ofReal_mul (sq_nonneg _),norm_mul,norm_mul,norm_star]
    congr 1
    rw [show ‖S G/S (fun _ ↦ 1)‖^2*(‖S η/S G‖*‖S v/S G‖*‖crossoverWirtingerBar f u‖)=
      (‖S G/S (fun _ ↦ 1)‖*‖S η/S G‖)*(‖S G/S (fun _ ↦ 1)‖*‖S v/S G‖)*
        ‖crossoverWirtingerBar f u‖ by ring,
      norm_mul_crossoverArcRatio_cancel _ _ _ hG,norm_mul_crossoverArcRatio_cancel _ _ _ hG]

end NHBandPoisson
