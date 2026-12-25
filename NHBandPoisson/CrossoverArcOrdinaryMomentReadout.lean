module

public import NHBandPoisson.CrossoverArcOrdinaryPalmComparison

/-! The two moments in the restriction comparison are ordinary
Palm cofactor products with the diagonal Gaussian likelihood. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Polynomial
open scoped ENNReal

namespace NHBandPoisson

variable {W l : ℕ}
local notation "I" => Site W l
local notation "M" => BandMatrix W l

def crossoverArcOrdinaryPinCofactorSum (Y : M) (b : I→ℂ) : ℂ :=
  ∑ i,b i*(principalMinor Y i).det

def crossoverArcOrdinaryPinCofactorRatio (Y : M) (b : I→ℂ) : ℂ :=
  crossoverArcOrdinaryPinCofactorSum Y b/crossoverArcOrdinaryPinCofactorSum Y (fun _ ↦ 1)

def crossoverArcRestrictionOrdinaryFirstReadout
    (U V : Finset I) (X : M) (H η : I→ℂ) (ε s σ u : ℂ) (f : ℂ→ℂ) : ℝ≥0∞ :=
  let Y := X-(ε*u) • (1:M)
  let G := crossoverArcRestrictionWeight U V s
  crossoverArcOrdinaryPinLikelihood (crossoverArcOrdinaryPinOffset U V H η ε s σ u) X*
    ENNReal.ofReal (‖crossoverArcOrdinaryPinCofactorRatio Y η‖*
      ‖crossoverArcOrdinaryPinCofactorRatio Y G‖*‖f u‖)

def crossoverArcRestrictionOrdinaryVelocityReadout
    (U V : Finset I) (X : M) (H η : I→ℂ) (ε s σ u : ℂ) (f : ℂ→ℂ) : ℝ≥0∞ :=
  let Y := X-(ε*u) • (1:M)
  let v (i : I) := (H i-u)*crossoverArcRestrictionWeightSlope U V i
  crossoverArcOrdinaryPinLikelihood (crossoverArcOrdinaryPinOffset U V H η ε s σ u) X*
    ENNReal.ofReal (‖crossoverArcOrdinaryPinCofactorRatio Y η‖*
      ‖crossoverArcOrdinaryPinCofactorRatio Y v‖*‖crossoverWirtingerBar f u‖)

set_option maxHeartbeats 3500000 in
theorem crossoverArcRestrictionOrdinaryMark_eq_readouts
    (U V : Finset I) (hVU : V⊆U) (X : M) (H η : I→ℂ) {ε : ℂ} (hε : ε≠0)
    (s σ u : ℂ) (f : ℂ→ℂ) :
    let g₁ (x : M × ℂ) := ENNReal.ofReal ‖crossoverArcRestrictionRootWeight U V x.1 H η ε s σ x.2*f x.2‖
    let g₂ (x : M × ℂ) := crossoverArcRestrictionRootVelocityMark U V x.1 H η ε s σ f x.2
    let G := crossoverArcRestrictionWeight U V s
    let Y := X-(ε*u) • (1:M)
    crossoverArcRestrictionOrdinaryMark U V H η ε s σ g₁ (X,u)=
      crossoverArcRestrictionOrdinaryFirstReadout U V X H η ε s σ u f ∧
    crossoverArcRestrictionOrdinaryMark U V H η ε s σ g₂ (X,u)=
      if crossoverArcOrdinaryPinCofactorSum Y G≠0 then
        crossoverArcRestrictionOrdinaryVelocityReadout U V X H η ε s σ u f else 0 := by
  intro g₁ g₂ G Y
  let δ := crossoverArcOrdinaryPinOffset U V H η ε s σ u
  let A := X-Matrix.diagonal δ
  let L := crossoverArcOrdinaryPinLikelihood δ X
  let p := crossoverArcRestrictionPencilPolynomial U V A H η ε s σ
  let q := crossoverArcOrdinaryPencil ε X
  let J := ENNReal.ofReal (‖p.derivative.eval u/q.derivative.eval u‖^2)
  let C (b : I→ℂ) := crossoverArcOrdinaryPinCofactorRatio Y b
  let v (i : I) := (H i-u)*crossoverArcRestrictionWeightSlope U V i
  have hX : crossoverArcOrdinaryPinMatrix U V A H η ε s σ u=X := by
    unfold crossoverArcOrdinaryPinMatrix A
    exact sub_add_cancel _ _
  have hMat : crossoverArcRestrictionMatrix U V A H η ε s σ u=Y := by
    rw [← crossoverArcOrdinaryPinMatrix_sub_eq U V A H η ε s σ u,hX]
  by_cases hG : crossoverArcOrdinaryPinCofactorSum Y G≠0
  · have hG' : (∑ i,G i*(principalMinor (crossoverArcRestrictionMatrix U V A H η ε s σ u) i).det)≠0 := by
      rw [hMat]
      exact hG
    have h := crossoverArcRestriction_marks_mul_ordinaryJacobian U V hVU A H η hε s σ u f hG'
    dsimp only at h
    rw [hX,hMat] at h
    refine ⟨?_,?_⟩
    · change L*(J*g₁ (A,u))=L*ENNReal.ofReal (‖C η‖*‖C G‖*‖f u‖)
      exact congrArg (fun x : ℝ≥0∞ ↦ L*x) h.1
    · rw [ite_eq_left hG]
      change L*(J*g₂ (A,u))=L*ENNReal.ofReal (‖C η‖*‖C v‖*‖crossoverWirtingerBar f u‖)
      exact congrArg (fun x : ℝ≥0∞ ↦ L*x) h.2
  · have hp' : p.derivative.eval u=0 := by
      have h := (crossoverArcRestrictionPencil_diagonalCofactors U V hVU A H η ε s σ u).1
      dsimp only at h
      rw [hMat] at h
      change p.derivative.eval u=_ at h
      have he : p.derivative.eval u=-ε*crossoverArcOrdinaryPinCofactorSum Y G := by
        rw [h,crossoverArcOrdinaryPinCofactorSum,Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_assoc]
      rw [he,not_ne_iff.mp hG,mul_zero]
    have hJ : J=0 := by simp [J,hp']
    have hC : C G=0 := by simp [C,crossoverArcOrdinaryPinCofactorRatio,not_ne_iff.mp hG]
    refine ⟨?_,?_⟩
    · change L*(J*g₁ (A,u))=L*ENNReal.ofReal (‖C η‖*‖C G‖*‖f u‖)
      simp [hC,hJ]
    · rw [ite_eq_right hG]
      change L*(J*g₂ (A,u))=0
      simp [hJ]

set_option maxHeartbeats 3100000 in
theorem lintegral_crossoverArcRestriction_moments_eq_ordinaryReadouts
    (hW : 0<W) (U V : Finset I) (hVU : V⊆U) (H η : I→ℂ)
    {ε : ℂ} (hε : ε≠0) (s σ : ℂ) {f : ℂ→ℂ} (hf : ContDiff ℝ 1 f) :
    let R (X : M) := crossoverArcSimpleRoots (crossoverArcOrdinaryPencil ε X)
    let G := crossoverArcRestrictionWeight U V s
    (∫⁻ A,crossoverArcRestrictionTraceAbsoluteRootSum U V A H η ε s σ f ∂matrixLaw W l)=
      (∫⁻ X,(∑' u : R X,crossoverArcRestrictionOrdinaryFirstReadout U V X H η ε s σ u f) ∂matrixLaw W l) ∧
    (∫⁻ A,(∑' u : crossoverArcSimpleRoots (crossoverArcRestrictionPencilPolynomial U V A H η ε s σ),
      crossoverArcRestrictionRootVelocityMark U V A H η ε s σ f u) ∂matrixLaw W l)=
      ∫⁻ X,(∑' u : R X,if crossoverArcOrdinaryPinCofactorSum (X-(ε*(u:ℂ)) • (1:M)) G≠0 then
        crossoverArcRestrictionOrdinaryVelocityReadout U V X H η ε s σ u f else 0) ∂matrixLaw W l := by
  intro R G
  let T (x : M × ℂ) : ℂ × (M × (ℂ × ℂ)) := (x.2,(x.1,(s,σ)))
  have hT : Measurable T := measurable_snd.prodMk (measurable_fst.prodMk measurable_const)
  obtain ⟨hWgt,hVel⟩ := measurable_crossoverArcRestriction_joint_rootVelocities U V hVU H η ε
  let g₁ (x : M × ℂ) := ENNReal.ofReal ‖crossoverArcRestrictionRootWeight U V x.1 H η ε s σ x.2*f x.2‖
  let g₂ (x : M × ℂ) := crossoverArcRestrictionRootVelocityMark U V x.1 H η ε s σ f x.2
  have hg₁ : Measurable g₁ :=
    ((hWgt.comp hT).mul (hf.continuous.measurable.comp measurable_snd)).norm.ennreal_ofReal
  have hg₂ : Measurable g₂ := by
    unfold g₂ crossoverArcRestrictionRootVelocityMark
    exact ((((hWgt.comp hT).mul (Complex.continuous_conj.measurable.comp (hVel.comp hT))).mul
      ((crossoverWirtingerBar_continuous hf).measurable.comp measurable_snd)).norm).ennreal_ofReal
  constructor
  · refine (lintegral_crossoverArcRestriction_rootSum_eq_ordinaryPalm hW U V hVU H η hε s σ g₁ hg₁).trans ?_
    apply lintegral_congr
    intro X
    apply tsum_congr
    intro u
    exact (crossoverArcRestrictionOrdinaryMark_eq_readouts U V hVU X H η hε s σ u f).1
  · refine (lintegral_crossoverArcRestriction_rootSum_eq_ordinaryPalm hW U V hVU H η hε s σ g₂ hg₂).trans ?_
    apply lintegral_congr
    intro X
    apply tsum_congr
    intro u
    exact (crossoverArcRestrictionOrdinaryMark_eq_readouts U V hVU X H η hε s σ u f).2

end NHBandPoisson
