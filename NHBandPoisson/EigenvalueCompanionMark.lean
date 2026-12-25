module

public import NHBandPoisson.BandPencilFullPreimages

/-! A Borel mark for the number of distinct eigenvalues near a pin. -/

@[expose] public section

open MeasureTheory Metric Set
open scoped ENNReal Polynomial

namespace NHBandPoisson

variable {W ℓ : ℕ} {J : Type*} [Fintype J]

noncomputable def eigenvalueCompanionMark (r : ℝ) (q : ℂ × BandMatrix W ℓ) : ℝ≥0∞ :=
  (({u : ℂ | u∈ball (0:ℂ) (2*r) ∧ u≠0 ∧
    (shiftedDetPolynomial q.2).eval (q.1+u)=0}:Set ℂ).encard:ℝ≥0∞)

theorem measurable_eigenvalueCompanionMark (r : ℝ) :
    Measurable (eigenvalueCompanionMark (W := W) (ℓ := ℓ) r) := by
  let X := ℂ × BandMatrix W ℓ
  let T (p : X × ℂ) : BandMatrix W ℓ × ℂ := (p.1.2,p.1.1+p.2)
  let F (p : X × ℂ) := (shiftedDetPolynomial (T p).1).eval (T p).2
  let G (p : X × ℂ) := min (2*r-‖p.2‖) ‖p.2‖
  have hT : Continuous T := by
    change Continuous (fun p : (ℂ × BandMatrix W ℓ) × ℂ ↦ (p.1.2,p.1.1+p.2))
    fun_prop
  have hF : Continuous F := continuous_eval_shiftedDetPolynomial.comp hT
  have hG : Continuous G := (continuous_const.sub continuous_snd.norm).min continuous_snd.norm
  have hE := measurable_encard_of_continuous_equation (closedBall (0:ℂ) (2*r))
    (isCompact_closedBall 0 _) hF hG
  have hs (q : X) : {u : ℂ | u∈closedBall (0:ℂ) (2*r) ∧ F (q,u)=0 ∧ 0<G (q,u)} =
      {u : ℂ | u∈ball (0:ℂ) (2*r) ∧ u≠0 ∧ (shiftedDetPolynomial q.2).eval (q.1+u)=0} := by
    ext u
    simp only [mem_setOf_eq,F,T,G,lt_min_iff,sub_pos,norm_pos_iff,mem_ball,dist_zero_right,mem_closedBall]
    constructor
    · rintro ⟨_,hEq,hR,hN⟩
      exact ⟨hR,hN,hEq⟩
    · rintro ⟨hR,hN,hEq⟩
      exact ⟨hR.le,hEq,hR,hN⟩
  simp_rw [hs] at hE
  exact (Measurable.of_discrete (f := ENat.toENNReal)).comp hE

theorem bandPencilFullRootCount_one_eq_eigenvalueCompanionMark
    (A : BandMatrix W ℓ) (i : Site W ℓ) (e : J ↪ Site W ℓ) (x : J → ℂ) (z : ℂ) (r : ℝ) :
    bandPencilFullRootCount A i e z z (2*r) (1,x)=
      eigenvalueCompanionMark r (z,addGaussianRow A i e x) := by
  let S : Set ℂ := {w | w∈ball z (2*r) ∧ w≠z ∧ bandPencilValue A i e 1 x w=0}
  let T : Set ℂ := {u | u∈ball (0:ℂ) (2*r) ∧ u≠0 ∧
    (shiftedDetPolynomial (addGaussianRow A i e x)).eval (z+u)=0}
  have hEq : (fun u : ℂ ↦ z+u) '' T=S := by
    ext w
    constructor
    · rintro ⟨u,hu,rfl⟩
      refine ⟨?_,?_,?_⟩
      · simpa only [mem_ball,dist_eq_norm,add_sub_cancel_left,sub_zero] using hu.1
      · intro he
        apply hu.2.1
        exact add_left_cancel (show z+u=z+0 by simpa only [add_zero] using he)
      · rw [bandPencilValue_one,← eval_shiftedDetPolynomial]
        exact hu.2.2
    · intro hw
      have he : z+(w-z)=w := by abel
      refine ⟨w-z,⟨?_,sub_ne_zero.mpr hw.2.1,?_⟩,he⟩
      · simpa only [mem_ball,dist_eq_norm,sub_zero] using hw.1
      · rw [he,eval_shiftedDetPolynomial,← bandPencilValue_one]
        exact hw.2.2
  change (S.encard:ℝ≥0∞)=(T.encard:ℝ≥0∞)
  rw [← hEq,(add_right_injective z).encard_image]

end NHBandPoisson
