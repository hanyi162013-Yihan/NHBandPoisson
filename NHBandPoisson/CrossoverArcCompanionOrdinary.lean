module

public import NHBandPoisson.CrossoverArcCompanionFrame
public import NHBandPoisson.CrossoverArcActualJensen
public import NHBandPoisson.CrossoverArcOrdinaryPalmComparison

/-! The tilted companion root moment transfers to ordinary Palm roots.
The raw polynomial quotient remains after the Jacobian cancels. -/

@[expose] public noncomputable section

open Matrix Polynomial MeasureTheory
open scoped ENNReal ComplexConjugate

namespace NHBandPoisson

variable {W l : ℕ}
local notation "I" => Site W l
local notation "M" => BandMatrix W l

def crossoverRingArcOrdinaryOffset (A : Finset (Fin l)) (a : Fin l→ℂ) (ε u : ℂ) (i : I) : ℂ :=
  ε*((if i.1∈A then 0 else u)-a i.1)

theorem crossoverRingArcPencil_eq_restriction (A : Finset (Fin l)) (X : M)
    (a : Fin l→ℂ) (ε : ℂ) :
    let S := A.product (Finset.univ : Finset (Fin W))
    crossoverRingArcPencilPolynomial A X a ε=
      crossoverArcRestrictionPencilPolynomial S S X (fun _ ↦ 0) (fun i ↦ -a i.1) ε 0 1 := by
  intro S
  apply Polynomial.funext
  intro z
  rw [eval_crossoverRingArcPencilPolynomial,
    eval_crossoverArcRestrictionPencilPolynomial S S (Finset.Subset.refl _)]
  congr 1
  ext i j
  by_cases hij : i=j
  · subst j
    by_cases hi : i.1∈A <;>
      simp [crossoverArcRestrictionMatrix,crossoverArcRestrictionWeight,S,hi,Matrix.sub_apply] <;> ring
  · simp [crossoverArcRestrictionMatrix,Matrix.sub_apply,Matrix.diagonal_apply_ne _ hij]

theorem crossoverRingArcOrdinaryOffset_eq_restriction (A : Finset (Fin l)) (a : Fin l→ℂ) (ε u : ℂ) :
    let S := A.product (Finset.univ : Finset (Fin W))
    crossoverRingArcOrdinaryOffset (W:=W) A a ε u=
      crossoverArcOrdinaryPinOffset S S (fun _ ↦ 0) (fun i ↦ -a i.1) ε 0 1 u := by
  intro S
  funext i
  by_cases hi : i.1∈A <;>
    simp [crossoverRingArcOrdinaryOffset,crossoverArcOrdinaryPinOffset,crossoverArcRestrictionWeight,S,hi,
      sub_eq_add_neg,add_comm]

def crossoverRingArcCompanionQuotient (A : Finset (Fin l)) (X : M)
    (a : Fin l→ℂ) (ε u w : ℂ) : ℂ :=
  ((crossoverRingArcPencilPolynomial A X a ε).comp (Polynomial.X+Polynomial.C u)).divX.eval w

theorem crossoverRingArcCompanionQuotient_eval_zero (A : Finset (Fin l)) (X : M)
    (a : Fin l→ℂ) (ε u : ℂ) :
    crossoverRingArcCompanionQuotient A X a ε u 0=(crossoverRingArcPencilPolynomial A X a ε).derivative.eval u := by
  let p := crossoverRingArcPencilPolynomial A X a ε
  let q := p.comp (Polynomial.X+Polynomial.C u)
  have hD : q.derivative.eval 0=p.derivative.eval u := by simp [q,Polynomial.derivative_comp]
  rw [← Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_derivative] at hD
  change q.divX.eval 0=_
  rw [← Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_divX,zero_add]
  simpa using hD

theorem measurable_crossoverRingArcCompanionQuotient (A : Finset (Fin l)) (a : Fin l→ℂ) (ε w : ℂ) :
    Measurable (fun x : M × ℂ ↦ crossoverRingArcCompanionQuotient A x.1 a ε x.2 w) := by
  by_cases hw : w=0
  · subst w
    simp only [crossoverRingArcCompanionQuotient_eval_zero]
    exact (continuous_eval_derivative_crossoverRingArcPencil A a ε).measurable.comp measurable_swap
  · have h (X : M) (u : ℂ) : crossoverRingArcCompanionQuotient A X a ε u w=
        ((crossoverRingArcPencilPolynomial A X a ε).eval (u+w)-(crossoverRingArcPencilPolynomial A X a ε).eval u)/w := by
      let p := crossoverRingArcPencilPolynomial A X a ε
      have he := congrArg (Polynomial.eval w) (p.comp (Polynomial.X+Polynomial.C u)).divX_mul_X_add
      simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,
        Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_comp,zero_add] at he
      apply (eq_div_iff hw).mpr
      rw [add_comm w u] at he
      exact eq_sub_of_add_eq he
    simp only [h]
    have hA := (continuous_eval_crossoverRingArcPencil (W:=W) A a ε).measurable
    exact ((hA.comp (measurable_fst.prodMk (measurable_snd.add_const w))).sub hA).div_const w

def crossoverRingArcGaugedCompanionMark (A : Finset (Fin l)) (a : Fin l→ℂ)
    (ε w : ℂ) (b : ℂ→ℂ) (ψ : ℂ→ℝ≥0∞) (x : M × ℂ) : ℝ≥0∞ :=
  ψ x.2*ENNReal.ofReal (‖Complex.exp (-w*conj (b x.2))*
    (crossoverArcPinnedCompanionPolynomial (crossoverRingArcPencilPolynomial A x.1 a ε) x.2).eval w‖^2)

theorem measurable_crossoverRingArcGaugedCompanionMark (A : Finset (Fin l)) (a : Fin l→ℂ)
    (ε w : ℂ) (b : ℂ→ℂ) (hb : Measurable b) (ψ : ℂ→ℝ≥0∞) (hψ : Measurable ψ) :
    Measurable (crossoverRingArcGaugedCompanionMark (W:=W) A a ε w b ψ) := by
  have hD : Measurable (fun x : M × ℂ ↦ (crossoverRingArcPencilPolynomial A x.1 a ε).derivative.eval x.2) :=
    (continuous_eval_derivative_crossoverRingArcPencil A a ε).measurable.comp measurable_swap
  have hA := measurable_crossoverRingArcCompanionQuotient (W:=W) A a ε w
  have hE : Measurable (fun x : M × ℂ ↦ Complex.exp (-w*conj (b x.2))) :=
    Complex.continuous_exp.measurable.comp
      ((Complex.continuous_conj.measurable.comp (hb.comp measurable_snd)).const_mul _)
  unfold crossoverRingArcGaugedCompanionMark crossoverArcPinnedCompanionPolynomial
  simp only [Polynomial.eval_mul,Polynomial.eval_C]
  exact (hψ.comp measurable_snd).mul ((hE.mul (hD.inv.mul hA)).norm.pow_const 2).ennreal_ofReal

def crossoverRingArcOrdinaryCompanionReadout (A : Finset (Fin l)) (a : Fin l→ℂ)
    (ε w : ℂ) (b : ℂ→ℂ) (ψ : ℂ→ℝ≥0∞) (x : M × ℂ) : ℝ≥0∞ :=
  let Y := x.1-Matrix.diagonal (crossoverRingArcOrdinaryOffset A a ε x.2)
  let p := crossoverRingArcPencilPolynomial A Y a ε
  if p.derivative.eval x.2=0 then 0 else
    ψ x.2*ENNReal.ofReal (‖Complex.exp (-w*conj (b x.2))*
      (crossoverRingArcCompanionQuotient A Y a ε x.2 w/(crossoverArcOrdinaryPencil ε x.1).derivative.eval x.2)‖^2)

set_option maxHeartbeats 2200000 in
theorem lintegral_crossoverRingArcGaugedCompanion_eq_ordinary
    (hW : 0<W) (A : Finset (Fin l)) (a : Fin l→ℂ) {ε : ℂ} (hε : ε≠0) (w : ℂ)
    (b : ℂ→ℂ) (hb : Measurable b) (ψ : ℂ→ℝ≥0∞) (hψ : Measurable ψ) :
    (∫⁻ X,(∑' z : crossoverArcSimpleRoots (crossoverRingArcPencilPolynomial A X a ε),
      crossoverRingArcGaugedCompanionMark A a ε w b ψ (X,z)) ∂matrixLaw W l)=
    ∫⁻ X,(∑' z : crossoverArcSimpleRoots (crossoverArcOrdinaryPencil ε X),
      crossoverArcOrdinaryPinLikelihood (crossoverRingArcOrdinaryOffset A a ε z) X*
        crossoverRingArcOrdinaryCompanionReadout A a ε w b ψ (X,z)) ∂matrixLaw W l := by
  let S := A.product (Finset.univ : Finset (Fin W))
  let F := crossoverRingArcGaugedCompanionMark (W:=W) A a ε w b ψ
  have hF := measurable_crossoverRingArcGaugedCompanionMark (W:=W) A a ε w b hb ψ hψ
  have hT := lintegral_crossoverArcRestriction_rootSum_eq_ordinaryPalm hW S S
    (Finset.Subset.refl _) (fun _ ↦ 0) (fun i ↦ -a i.1) hε 0 1 F hF
  have hP (X : M) : crossoverRingArcPencilPolynomial A X a ε=
      crossoverArcRestrictionPencilPolynomial S S X (fun _ ↦ 0) (fun i ↦ -a i.1) ε 0 1 :=
    crossoverRingArcPencil_eq_restriction A X a ε
  have hδ (z : ℂ) : crossoverRingArcOrdinaryOffset (W:=W) A a ε z=
      crossoverArcOrdinaryPinOffset S S (fun _ ↦ 0) (fun i ↦ -a i.1) ε 0 1 z :=
    crossoverRingArcOrdinaryOffset_eq_restriction (W:=W) A a ε z
  have hSource : (∫⁻ X,(∑' z : crossoverArcSimpleRoots (crossoverRingArcPencilPolynomial A X a ε),
      F (X,z)) ∂matrixLaw W l)=
      ∫⁻ X,(∑' z : crossoverArcSimpleRoots (crossoverArcRestrictionPencilPolynomial S S X
        (fun _ ↦ 0) (fun i ↦ -a i.1) ε 0 1),F (X,z)) ∂matrixLaw W l := by
    apply lintegral_congr
    intro X
    rw [hP X]
  refine hSource.trans ?_
  refine hT.trans ?_
  apply lintegral_congr
  intro X
  apply tsum_congr
  intro root
  unfold crossoverArcRestrictionOrdinaryMark
  simp only [← hδ,← hP,F,crossoverRingArcGaugedCompanionMark,crossoverRingArcOrdinaryCompanionReadout]
  let z : ℂ := root
  let Y := X-Matrix.diagonal (crossoverRingArcOrdinaryOffset A a ε z)
  let p := crossoverRingArcPencilPolynomial A Y a ε
  let q := crossoverArcOrdinaryPencil ε X
  let E := Complex.exp (-w*conj (b z))
  apply congrArg (fun v : ℝ≥0∞ ↦ crossoverArcOrdinaryPinLikelihood
    (crossoverRingArcOrdinaryOffset A a ε z) X * v)
  change ENNReal.ofReal (‖p.derivative.eval z/q.derivative.eval z‖^2)*
    (ψ z*ENNReal.ofReal (‖E*(crossoverArcPinnedCompanionPolynomial p z).eval w‖^2))=
    if p.derivative.eval z=0 then 0 else
      ψ z*ENNReal.ofReal (‖E*(crossoverRingArcCompanionQuotient A Y a ε z w/q.derivative.eval z)‖^2)
  by_cases hn : p.derivative.eval z=0
  · simp [hn]
  · rw [ite_eq_right hn]
    have hQ := derivative_mul_eval_crossoverArcPinnedCompanionPolynomial p z w hn
    change p.derivative.eval z*(crossoverArcPinnedCompanionPolynomial p z).eval w=
      crossoverRingArcCompanionQuotient A Y a ε z w at hQ
    rw [mul_left_comm (ENNReal.ofReal _),← ENNReal.ofReal_mul (sq_nonneg _),← hQ]
    congr 2
    simp only [norm_mul,mul_pow,div_eq_mul_inv]
    ring

end NHBandPoisson
