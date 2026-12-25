module

public import NHBandPoisson.GinibreCyclicAngularAction
public import NHBandPoisson.GinibreCayleyMeasurable

/-! The ordinary cyclic angular action is a measurable complex observable. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped BigOperators

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

private theorem ginibre_measurable_complex_log : Measurable Complex.log := by
  have hr := Complex.continuous_re.measurable
  have hi := Complex.continuous_im.measurable
  have hn : Measurable (fun z : ℂ ↦ ‖z‖) := continuous_norm.measurable
  have hA : Measurable Complex.arg := by
    unfold Complex.arg
    let f (z : ℂ) := Real.arcsin (z.im/‖z‖)
    let g (z : ℂ) := Real.arcsin ((-z).im/‖z‖)
    have hf : Measurable f := Real.continuous_arcsin.measurable.comp (hi.div hn)
    have hg : Measurable g := Real.continuous_arcsin.measurable.comp ((hi.comp measurable_neg).div hn)
    exact Measurable.ite (measurableSet_le measurable_const hr) hf
      (Measurable.ite (measurableSet_le measurable_const hi) (hg.add measurable_const) (hg.sub measurable_const))
  unfold Complex.log
  exact (Complex.continuous_ofReal.measurable.comp (Real.measurable_log.comp hn)).add
    ((Complex.continuous_ofReal.measurable.comp hA).mul measurable_const)

open scoped Matrix.Norms.Operator in
private theorem continuous_ginibreMatrixExponential_for_log :
    Continuous (ginibreMatrixExponential (k:=k)) := NormedSpace.exp_continuous

theorem measurable_ginibreOrdinaryAngularLog (q : ℝ) :
    Measurable (fun z : M × M ↦ ginibreOrdinaryAngularLog q z.1 z.2) := by
  let : BorelSpace (M × M) :=
    inferInstanceAs (BorelSpace ((Fin k → Fin k → ℂ) × (Fin k → Fin k → ℂ)))
  let Γ (z : M × M) := (1:M)+ginibreAngularExponentialDeviation z.1 z.2
  have hExp : Continuous (ginibreMatrixExponential (k:=k)) := continuous_ginibreMatrixExponential_for_log
  have hΓ : Continuous Γ := by
    unfold Γ ginibreAngularExponentialDeviation
    exact continuous_const.add (((((hExp.comp (continuous_fst.const_smul Complex.I)).sub continuous_const).add
      ((hExp.comp (continuous_snd.const_smul (-Complex.I))).sub continuous_const))).const_smul (1/3:ℂ))
  have hInv : Measurable (fun z : M × M ↦ (Γ z)⁻¹) := ginibreMeasurable_matrix_inv_of_continuous hΓ
  have hDet : Measurable (fun z : M × M ↦ (Γ z).det) := hΓ.matrix_det.measurable
  have hTr : Measurable (fun z : M × M ↦ ((Γ z)⁻¹-1).trace) :=
    Finset.measurable_sum _ fun i _ ↦
      (hInv.eval_matrix (i:=i) (j:=i)).sub measurable_const
  exact (ginibre_measurable_complex_log.comp hDet).add (hTr.const_mul (q:ℂ))

set_option maxHeartbeats 1000000 in
theorem measurable_ginibreCyclicOrdinaryAngularAction {J : Type*} [Fintype J]
    (p : J ≃ J) (W q : ℝ) :
    Measurable (ginibreCyclicOrdinaryAngularAction (k:=k) p W q) := by
  have hSum (a : ℝ) : Measurable (fun ξ : J → M ↦
      ∑ i, ginibreOrdinaryAngularLog a (ξ (p i)) (ξ i)) := by
    apply Finset.measurable_sum
    intro i _
    have hPair : Measurable (fun ξ : J → M ↦ (ξ (p i),ξ i)) :=
      (measurable_pi_apply (p i)).prodMk (measurable_pi_apply i)
    change Measurable ((fun z : M × M ↦ ginibreOrdinaryAngularLog a z.1 z.2) ∘
      (fun ξ : J → M ↦ (ξ (p i),ξ i)))
    exact (measurable_ginibreOrdinaryAngularLog (k:=k) a).comp hPair
  unfold ginibreCyclicOrdinaryAngularAction
  change Measurable (fun ξ : J → M ↦
    (W:ℂ)*(∑ i, ginibreOrdinaryAngularLog q (ξ (p i)) (ξ i))-
      (k:ℂ)*(∑ i, ginibreOrdinaryAngularLog 0 (ξ (p i)) (ξ i)))
  exact ((hSum q).const_mul (W:ℂ)).sub ((hSum 0).const_mul (k:ℂ))

end NHBandPoisson
