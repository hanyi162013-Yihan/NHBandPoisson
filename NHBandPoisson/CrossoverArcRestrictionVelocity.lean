module

public import NHBandPoisson.CrossoverArcRestrictionPencil
public import NHBandPoisson.CrossoverArcPencilVelocity
public import NHBandPoisson.PinSpectralBranches

/-! Specialization of the finite cofactor velocities to the two
parameters of the actual restriction pencil. -/

@[expose] public noncomputable section

open Matrix Polynomial Filter
open scoped Topology

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "M" => Matrix I I ℂ

def crossoverArcRestrictionWeightSlope (U V : Finset I) (i : I) : ℂ :=
  if i∈U ∧ i∉V then -1 else 0

omit [Fintype I] in
theorem crossoverArcRestrictionWeight_add (U V : Finset I) (s t : ℂ) (i : I) :
    crossoverArcRestrictionWeight U V (s+t) i=crossoverArcRestrictionWeight U V s i+
      t*crossoverArcRestrictionWeightSlope U V i := by
  by_cases hj : i∈V
  · simp [crossoverArcRestrictionWeight,crossoverArcRestrictionWeightSlope,hj]
  · by_cases hi : i∈U
    · simp [crossoverArcRestrictionWeight,crossoverArcRestrictionWeightSlope,hi,hj]
      ring
    · simp [crossoverArcRestrictionWeight,crossoverArcRestrictionWeightSlope,hi,hj]

def crossoverArcRestrictionMatrix (U V : Finset I) (A : M)
    (H η : I→ℂ) (ε s σ u : ℂ) : M :=
  A+Matrix.diagonal (fun i ↦ ε*((H i-u)*crossoverArcRestrictionWeight U V s i+σ*η i))

theorem eval_crossoverArcRestrictionPencilPolynomial (U V : Finset I) (hVU : V⊆U)
    (A : M) (H η : I→ℂ) (ε s σ u : ℂ) :
    (crossoverArcRestrictionPencilPolynomial U V A H η ε s σ).eval u=
      (crossoverArcRestrictionMatrix U V A H η ε s σ u).det := by
  unfold crossoverArcRestrictionPencilPolynomial
  rw [eval_crossoverWeightedPencilPolynomial]
  congr 1
  ext i j
  by_cases hij : i=j
  · subst j
    by_cases hi : i∈U
    · simp [crossoverArcRestrictionMatrix,hi]
      ring
    · have hj : i∉V := fun h ↦ hi (hVU h)
      simp [crossoverArcRestrictionMatrix,crossoverArcRestrictionWeight,hi,hj]
  · simp [crossoverArcRestrictionMatrix,Matrix.diagonal_apply_ne _ hij]

set_option maxHeartbeats 600000 in
theorem eval_crossoverArcRestrictionPencilPolynomial_curve
    (U V : Finset I) (hVU : V⊆U) (A : M) (H η : I→ℂ)
    (ε s σ α β : ℂ) (u : ℂ→ℂ) (t : ℂ) :
    let Y := crossoverArcRestrictionMatrix U V A H η ε s σ (u 0)
    let G := Matrix.diagonal (crossoverArcRestrictionWeight U V s)
    let B := Matrix.diagonal (fun i ↦ α*(H i-u 0)*crossoverArcRestrictionWeightSlope U V i+β*η i)
    let C := Matrix.diagonal (fun i ↦ α*crossoverArcRestrictionWeightSlope U V i)
    (crossoverArcRestrictionPencilPolynomial U V A H η ε (s+α*t) (σ+β*t)).eval (u t)=
      (crossoverArcPinnedCurve Y (ε • B) (ε • G) (ε • C) u t).det := by
  intro Y G B C
  rw [eval_crossoverArcRestrictionPencilPolynomial U V hVU]
  congr 1
  ext i j
  simp only [crossoverArcRestrictionMatrix,crossoverArcPinnedCurve,Y,G,B,C,Matrix.add_apply,
    Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  by_cases hij : i=j
  · subst j
    simp only [Matrix.diagonal_apply_eq,crossoverArcRestrictionWeight_add]
    ring
  · simp [Matrix.diagonal_apply_ne _ hij]

set_option maxHeartbeats 850000 in
theorem crossoverArcRestrictionPencil_velocity
    (U V : Finset I) (hVU : V⊆U) (A Q : M) (H η : I→ℂ) (j : I)
    (ε s σ α β : ℂ) (u : ℂ→ℂ) (v : ℂ) (hε : ε≠0) (hQ : Q.det=1) (hu : HasDerivAt u v 0) :
    let Y := crossoverArcRestrictionMatrix U V A H η ε s σ (u 0)
    let G := Matrix.diagonal (crossoverArcRestrictionWeight U V s)
    let B := Matrix.diagonal (fun i ↦ α*(H i-u 0)*crossoverArcRestrictionWeightSlope U V i+β*η i)
    (∀ i, (Y*Q) i j=0) →
    (crossoverArcRestrictionPencilPolynomial U V A H η ε s σ).Separable →
    (∀ᶠ t in 𝓝 (0:ℂ),
      (crossoverArcRestrictionPencilPolynomial U V A H η ε (s+α*t) (σ+β*t)).eval (u t)=0) →
    v=crossoverArcPinnedCofactor Y Q B j/crossoverArcPinnedCofactor Y Q G j := by
  intro Y G B hPin hSep hRoot
  let p := crossoverArcRestrictionPencilPolynomial U V A H η ε s σ
  let C := Matrix.diagonal (fun i ↦ α*crossoverArcRestrictionWeightSlope U V i)
  have hp₀ : p.eval (u 0)=0 := by
    simpa only [mul_zero,add_zero,p] using hRoot.self_of_nhds
  have hp' : p.derivative.eval (u 0)≠0 :=
    eval_derivative_ne_zero_of_root_separable hSep hp₀
  let a (t : ℂ) := u 0+t
  have ha : HasDerivAt a 1 0 := (hasDerivAt_id (0:ℂ)).const_add (u 0)
  have he (t : ℂ) : p.eval (a t)=
      (crossoverArcPinnedCurve Y 0 (ε • G) 0 a t).det := by
    have h := eval_crossoverArcRestrictionPencilPolynomial_curve U V hVU A H η ε s σ 0 0 a t
    simpa [a,Y,G,p,Matrix.diagonal_zero] using h
  have h₁ : HasDerivAt (fun t ↦ p.eval (a t)) (p.derivative.eval (u 0)) 0 := by
    have h := (p.hasDerivAt (a 0)).comp 0 ha
    simpa only [Function.comp_def,mul_one,a,add_zero] using h
  have h₂ := hasDerivAt_det_crossoverArcPinnedCurve Y Q 0 (ε • G) 0 j a 1 hQ hPin ha
  have hEq := h₁.unique (h₂.congr_of_eventuallyEq (Eventually.of_forall he))
  have hDen : crossoverArcPinnedCofactor Y Q (ε • G) j≠0 := by
    intro h
    exact hp' (by simpa only [h,crossoverArcPinnedCofactor_zero,mul_zero,sub_zero] using hEq)
  have hRoot' : ∀ᶠ t in 𝓝 (0:ℂ), (crossoverArcPinnedCurve Y (ε • B) (ε • G) (ε • C) u t).det=0 := by
    filter_upwards [hRoot] with t ht
    exact (eval_crossoverArcRestrictionPencilPolynomial_curve U V hVU A H η ε s σ α β u t).symm.trans ht
  have hvel := crossoverArcPinnedCurve_velocity Y Q (ε • B) (ε • G) (ε • C) j u v hQ hPin hu hRoot' hDen
  rw [crossoverArcPinnedCofactor_smul,crossoverArcPinnedCofactor_smul] at hvel
  exact hvel.trans (mul_div_mul_left _ _ hε)

end NHBandPoisson
