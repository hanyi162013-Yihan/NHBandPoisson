module

public import NHBandPoisson.CrossoverArcActualJensen
public import NHBandPoisson.CrossoverArcCompanionOrdinary
public import NHBandPoisson.SpectralRotation

/-! Simultaneous rotation of the Gaussian matrix, spatial profile and
microscopic coordinates preserves the normalized companion root moment. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Polynomial
open scoped ENNReal NNReal ComplexConjugate Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {W l : ℕ}
local notation "M" => BandMatrix W l

theorem crossoverRingArcPencilPolynomial_smul (A : Finset (Fin l)) (X : M)
    (a : Fin l→ℂ) (ε : ℂ) {c : ℂ} (hc : c≠0) :
    (crossoverRingArcPencilPolynomial A (c • X) (fun i ↦ c*a i) ε)=
      Polynomial.C (c^Fintype.card (Site W l))*
        (crossoverRingArcPencilPolynomial A X a ε).comp (Polynomial.C c⁻¹*Polynomial.X) := by
  apply Polynomial.funext
  intro z
  simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_comp,Polynomial.eval_X,
    eval_crossoverRingArcPencilPolynomial]
  rw [← Matrix.det_smul,smul_sub]
  congr 2
  ext i j
  by_cases h : i=j
  · subst j
    simp only [Matrix.smul_apply,Matrix.diagonal_apply_eq,smul_eq_mul]
    by_cases hi : i.1∈A
    · simp only [hi,ite_true,mul_add,← mul_assoc]
      rw [mul_assoc c ε c⁻¹,mul_comm ε c⁻¹,← mul_assoc,mul_inv_cancel₀ hc,one_mul]
      ring
    · simp [hi]
      ring
  · simp [Matrix.diagonal_apply_ne _ h]

theorem eval_derivative_crossoverRingArcPencilPolynomial_smul
    (A : Finset (Fin l)) (X : M) (a : Fin l→ℂ) (ε z : ℂ) {c : ℂ} (hc : c≠0) :
    (crossoverRingArcPencilPolynomial A (c • X) (fun i ↦ c*a i) ε).derivative.eval (c*z)=
      (c^Fintype.card (Site W l)*c⁻¹)*(crossoverRingArcPencilPolynomial A X a ε).derivative.eval z := by
  rw [crossoverRingArcPencilPolynomial_smul A X a ε hc]
  simp only [Polynomial.derivative_mul,Polynomial.derivative_C,zero_mul,zero_add,
    Polynomial.derivative_comp,Polynomial.derivative_X,mul_one,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_comp,Polynomial.eval_X,← mul_assoc c⁻¹ c z,
    inv_mul_cancel₀ hc,one_mul]
  ring

theorem crossoverArcSimpleRootRotationEquiv (A : Finset (Fin l)) (X : M)
    (a : Fin l→ℂ) (ε : ℂ) {c : ℂ} (hc : c≠0) :
    ∀ z : ℂ,z∈crossoverArcSimpleRoots (crossoverRingArcPencilPolynomial A X a ε) ↔
      c*z∈crossoverArcSimpleRoots (crossoverRingArcPencilPolynomial A (c • X) (fun i ↦ c*a i) ε) := by
  intro z
  have hpow : c^Fintype.card (Site W l)≠0 := pow_ne_zero _ hc
  have hEval := congrArg (Polynomial.eval (c*z)) (crossoverRingArcPencilPolynomial_smul A X a ε hc)
  simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_comp,Polynomial.eval_X,
    ← mul_assoc c⁻¹ c z,inv_mul_cancel₀ hc,one_mul] at hEval
  have hNonzero (t : ℂ) : c ^ Fintype.card (Site W l) * c⁻¹ * t ≠ 0 ↔ t ≠ 0 :=
    mul_ne_zero_iff_left (mul_ne_zero hpow (inv_ne_zero hc))
  simp only [crossoverArcSimpleRoots,Set.mem_ofPred_eq,hEval,
    eval_derivative_crossoverRingArcPencilPolynomial_smul A X a ε z hc,
    hNonzero,mul_eq_zero,hpow,false_or]

theorem eval_crossoverArcPinnedCompanionPolynomial_rotate (A : Finset (Fin l)) (X : M)
    (a : Fin l→ℂ) (ε z w : ℂ) {c : ℂ} (hc : c≠0)
    (hz : z∈crossoverArcSimpleRoots (crossoverRingArcPencilPolynomial A X a ε)) :
    (crossoverArcPinnedCompanionPolynomial
      (crossoverRingArcPencilPolynomial A (c • X) (fun i ↦ c*a i) ε) (c*z)).eval (c*w)=
      (crossoverArcPinnedCompanionPolynomial (crossoverRingArcPencilPolynomial A X a ε) z).eval w := by
  let p := crossoverRingArcPencilPolynomial A X a ε
  let q := crossoverRingArcPencilPolynomial A (c • X) (fun i ↦ c*a i) ε
  have hq := (crossoverArcSimpleRootRotationEquiv A X a ε hc z).mp hz
  by_cases hw : w=0
  · subst w
    rw [mul_zero,eval_zero_crossoverArcPinnedCompanionPolynomial _ _ hq.2,
      eval_zero_crossoverArcPinnedCompanionPolynomial _ _ hz.2]
  have hE (u : ℂ) : q.eval (c*u)=c^Fintype.card (Site W l)*p.eval u := by
    unfold q
    rw [crossoverRingArcPencilPolynomial_smul A X a ε hc]
    simp [p,hc]
  have hD : q.derivative.eval (c*z)=(c^Fintype.card (Site W l)*c⁻¹)*p.derivative.eval z :=
    eval_derivative_crossoverRingArcPencilPolynomial_smul A X a ε z hc
  change (crossoverArcPinnedCompanionPolynomial q (c*z)).eval (c*w)=
    (crossoverArcPinnedCompanionPolynomial p z).eval w
  rw [eval_crossoverArcPinnedCompanionPolynomial_eq_sub_div _ _ _ (mul_ne_zero hc hw),
    eval_crossoverArcPinnedCompanionPolynomial_eq_sub_div _ _ _ hw,← mul_add,hE,hE,hD]
  have hC : c^Fintype.card (Site W l)≠0 := pow_ne_zero _ hc
  have hDen : c*w*((c^Fintype.card (Site W l)*c⁻¹)*p.derivative.eval z)=
      c^Fintype.card (Site W l)*(w*p.derivative.eval z) := by
    calc
      _ = (c*c⁻¹)*(c^Fintype.card (Site W l)*(w*p.derivative.eval z)) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hc,one_mul]
  rw [hDen,← mul_sub,mul_div_mul_left _ _ hC]

theorem lintegral_crossoverRingArcGaugedCompanion_rotate
    (A : Finset (Fin l)) (a : Fin l→ℂ) (ε w : ℂ) {c : ℂ} (hc : ‖c‖₊=1)
    (b : ℂ→ℂ) (hb : Measurable b) (ψ : ℂ→ℝ≥0∞) (hψ : Measurable ψ) :
    let a' (i : Fin l) := c*a i
    let b' (z : ℂ) := c*b (c⁻¹*z)
    let ψ' (z : ℂ) := ψ (c⁻¹*z)
    (∫⁻ X : M,(∑' z : crossoverArcSimpleRoots (crossoverRingArcPencilPolynomial A X a' ε),
      crossoverRingArcGaugedCompanionMark A a' ε (c*w) b' ψ' (X,z)) ∂matrixLaw W l)=
    ∫⁻ X : M,(∑' z : crossoverArcSimpleRoots (crossoverRingArcPencilPolynomial A X a ε),
      crossoverRingArcGaugedCompanionMark A a ε w b ψ (X,z)) ∂matrixLaw W l := by
  intro a' b' ψ'
  have hc₀ : c≠0 := by
    intro h
    simp [h] at hc
  have hc₁ : ‖c‖=1 := congrArg NNReal.toReal hc
  have hGauge : c*conj c=1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hc₁]
    norm_num
  have hm : Measurable (fun z : ℂ ↦ c⁻¹*z) := measurable_id.const_mul _
  have hb' : Measurable b' := (hb.comp hm).const_mul _
  have hψ' : Measurable ψ' := hψ.comp hm
  let F := crossoverRingArcGaugedCompanionMark (W:=W) A a' ε (c*w) b' ψ'
  let G (X : M) := ∑' z : crossoverArcSimpleRoots (crossoverRingArcPencilPolynomial A X a' ε), F (X,z)
  have hF := measurable_crossoverRingArcGaugedCompanionMark (W:=W) A a' ε (c*w) b' hb' ψ' hψ'
  let hBorel : BorelSpace M := inferInstanceAs (BorelSpace (Site W l→Site W l→ℂ))
  have hG : Measurable G := @measurable_crossoverArcSimpleRootSum M _ _ _ _ _ _ hBorel _
    (analyticAt_eval_crossoverRingArcPencil_joint A a' ε) (F ∘ Prod.swap) (hF.comp measurable_swap)
  have hs : Measurable (fun X : M ↦ c • X) :=
    ((continuous_const (y := c) : Continuous (fun _ : M ↦ c)).smul continuous_id).measurable
  change (∫⁻ X,G X ∂matrixLaw W l)=_
  rw [← matrixLaw_map_smul_unit W l c hc,lintegral_map hG hs]
  rw [matrixLaw_map_smul_unit W l c hc]
  apply lintegral_congr
  intro X
  let p := crossoverRingArcPencilPolynomial A X a ε
  let q := crossoverRingArcPencilPolynomial A (c • X) a' ε
  let e : crossoverArcSimpleRoots p ≃ crossoverArcSimpleRoots q :=
    (Equiv.mulLeft₀ c hc₀).subtypeEquiv (crossoverArcSimpleRootRotationEquiv A X a ε hc₀)
  change (∑' z : crossoverArcSimpleRoots q,F (c • X,z))=_
  rw [← e.tsum_eq]
  apply tsum_congr
  intro z
  have hQ : (e z:ℂ)=c*(z:ℂ) := rfl
  have hcz : c⁻¹*(c*(z:ℂ))=z := by rw [← mul_assoc,inv_mul_cancel₀ hc₀,one_mul]
  have hExp : -(c*w)*conj (c*b z) = -w*conj (b z) := by
    rw [map_mul]
    calc
      _ = (c*conj c)*(-w*conj (b z)) := by ring
      _ = _ := by rw [hGauge,one_mul]
  simp only [F,crossoverRingArcGaugedCompanionMark,hQ,a',ψ',b',hcz,hExp,
    eval_crossoverArcPinnedCompanionPolynomial_rotate A X a ε z w hc₀ z.property]

end NHBandPoisson
