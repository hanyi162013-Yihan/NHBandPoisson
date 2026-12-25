module

public import NHBandPoisson.BandPencilPoles
public import NHBandPoisson.CompanionAnalyticEstimate

/-! Use polynomial equations to express the companion count of a
Gaussian row pencil as a measurable function of the matrix and row. -/

@[expose] public section

open MeasureTheory Filter Metric Set MeromorphicOn
open scoped Polynomial Matrix ENNReal BigOperators

namespace NHBandPoisson

variable {W ℓ : ℕ}

noncomputable def bandPencilCompanionCount (A : BandMatrix W ℓ) (i : Site W ℓ)
    (b : BandVector W ℓ) (x : ℂ) (r : ℝ) : ℕ :=
  {u : ℂ | u∈closedBall (0:ℂ) (2*r) ∧ (rowResolventPencil A i b x).IsRoot (x+u) ∧
    0<‖u‖*‖(shiftedDetPolynomial A).eval (x+u)‖}.ncard

theorem continuous_eval_shiftedDetPolynomial :
    Continuous (fun p : BandMatrix W ℓ × ℂ ↦ (shiftedDetPolynomial p.1).eval p.2) := by
  simp_rw [eval_shiftedDetPolynomial]
  exact (continuous_fst.sub (continuous_snd.smul continuous_const)).matrix_det

theorem continuous_eval_rowReplacementDetPolynomial (i : Site W ℓ) :
    Continuous (fun p : (BandMatrix W ℓ × BandVector W ℓ) × ℂ ↦
      (rowReplacementDetPolynomial p.1.1 i p.1.2).eval p.2) := by
  simp_rw [eval_rowReplacementDetPolynomial]
  apply Continuous.matrix_det
  apply continuous_matrix
  intro a b
  by_cases h : a=i
  · subst a
    simp only [Matrix.updateRow_self]
    change Continuous ((fun y : BandVector W ℓ ↦ y b) ∘ Prod.snd ∘ Prod.fst)
    exact (continuous_apply b).comp (continuous_snd.comp continuous_fst)
  · simp only [Matrix.updateRow_ne h]
    have hS : Continuous (fun p : (BandMatrix W ℓ × BandVector W ℓ) × ℂ ↦
        shiftedBandMatrix p.1.1 p.2) :=
      (continuous_fst.comp continuous_fst).sub (continuous_snd.smul continuous_const)
    change Continuous ((fun M : BandMatrix W ℓ ↦ M a b) ∘ (fun p : (BandMatrix W ℓ × BandVector W ℓ) × ℂ ↦ shiftedBandMatrix p.1.1 p.2))
    exact ((continuous_apply b).comp (continuous_apply a)).comp hS

theorem measurable_rowResolventQuotient_joint (i : Site W ℓ) :
    Measurable (fun p : (BandMatrix W ℓ × BandVector W ℓ) × ℂ ↦
      rowResolventQuotient p.1.1 i p.1.2 p.2) := by
  have h : Continuous (fun p : (BandMatrix W ℓ × BandVector W ℓ) × ℂ ↦
      (shiftedDetPolynomial p.1.1).eval p.2) :=
    continuous_eval_shiftedDetPolynomial.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  exact (continuous_eval_rowReplacementDetPolynomial i).measurable.div h.measurable

set_option maxHeartbeats 1400000 in
theorem measurable_bandPencilCompanionCount (i : Site W ℓ) (r : ℝ) :
    Measurable (fun p : (BandMatrix W ℓ × BandVector W ℓ) × ℂ ↦
      bandPencilCompanionCount p.1.1 i p.1.2 p.2 r) := by
  let X := (BandMatrix W ℓ × BandVector W ℓ) × ℂ
  let Q (p : X) := (shiftedDetPolynomial p.1.1).eval p.2
  let P (p : X) := (rowReplacementDetPolynomial p.1.1 i p.1.2).eval p.2
  let T (p : X × ℂ) : X := (p.1.1,p.1.2+p.2)
  let F (p : X × ℂ) := P p.1*Q (T p)-Q p.1*P (T p)
  let G (p : X × ℂ) := ‖p.2‖*‖Q (T p)‖
  have hP : Continuous P := continuous_eval_rowReplacementDetPolynomial i
  have hQ : Continuous Q :=
    continuous_eval_shiftedDetPolynomial.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have hT : Continuous T := by
    change Continuous (fun p : ((BandMatrix W ℓ × BandVector W ℓ) × ℂ) × ℂ ↦
      (p.1.1,p.1.2+p.2))
    fun_prop
  have hF : Continuous F := ((hP.comp continuous_fst).mul (hQ.comp hT)).sub
    ((hQ.comp continuous_fst).mul (hP.comp hT))
  have hG : Continuous G := continuous_snd.norm.mul (hQ.comp hT).norm
  have hE : Measurable (fun p : X ↦ ({u : ℂ | u∈closedBall (0:ℂ) (2*r) ∧
      F (p,u)=0 ∧ 0<G (p,u)} : Set ℂ).encard) :=
    measurable_encard_of_continuous_equation _ (isCompact_closedBall 0 _) hF hG
  have hEq (p : X) : bandPencilCompanionCount p.1.1 i p.1.2 p.2 r =
      ({u : ℂ | u∈closedBall (0:ℂ) (2*r) ∧ F (p,u)=0 ∧ 0<G (p,u)} : Set ℂ).encard.toNat := by
    unfold bandPencilCompanionCount Set.ncard
    congr 2
    ext u
    simp [F,G,P,Q,T,Polynomial.IsRoot,rowResolventPencil]
  simp_rw [hEq]
  exact (Measurable.of_discrete (f := ENat.toNat)).comp hE

theorem bandPencilCompanionCount_le (A : BandMatrix W ℓ) (i : Site W ℓ) (b : BandVector W ℓ)
    (x : ℂ) {r : ℝ} (hr : 0<r)
    (hx : (shiftedDetPolynomial A).eval x≠0) (hd : deriv (rowResolventQuotient A i b) x≠0) :
    bandPencilCompanionCount A i b x r≤
      {w : ℂ | w∈closedBall x (2*r) ∧ w≠x ∧ AnalyticAt ℂ (rowResolventQuotient A i b) w ∧
        rowResolventQuotient A i b w=rowResolventQuotient A i b x}.ncard := by
  let F := rowResolventQuotient A i b
  have hM := meromorphic_rowResolventQuotient A i b
  have hA := analyticAt_rowResolventQuotient_of_eval_ne_zero A i b hx
  unfold bandPencilCompanionCount
  apply Set.ncard_le_ncard_of_injOn (fun u : ℂ ↦ x+u) _ (add_right_injective x).injOn
    (regularPreimages_mul_log_two_le hM hA hd hr).1
  intro u hu
  obtain ⟨huBall,hRoot,hGuard⟩ := hu
  have huN : u≠0 := by intro h; simpa [h] using hGuard
  have hQ : (shiftedDetPolynomial A).eval (x+u)≠0 := by intro h; simpa [h] using hGuard
  refine ⟨?_,?_,analyticAt_rowResolventQuotient_of_eval_ne_zero A i b hQ,
    (rowResolventPencil_isRoot_iff_quotient_eq A i b x (x+u) hx hQ).mp hRoot⟩
  · simpa only [mem_closedBall,dist_eq_norm,add_sub_cancel_left,sub_zero] using huBall
  · intro he
    apply huN
    exact add_left_cancel (show x+u=x+0 by simpa only [add_zero] using he)

end NHBandPoisson
