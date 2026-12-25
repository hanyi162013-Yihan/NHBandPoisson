module

public import NHBandPoisson.GinibreCyclicAngularAction
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Topology.Instances.Matrix

/-! The ordinary angular site factor is continuous near the identity
and its exponential is the determinant times the trace weight. -/

@[expose] public noncomputable section

open Filter Matrix Set
open scoped BigOperators Topology Matrix.Norms.Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

def ginibreOrdinaryAngularSiteMatrix (X Y : M) : M :=
  1+ginibreAngularExponentialDeviation X Y

theorem continuous_ginibreOrdinaryAngularSiteMatrix :
    Continuous (fun z : M × M ↦ ginibreOrdinaryAngularSiteMatrix z.1 z.2) := by
  have hExp : Continuous (ginibreMatrixExponential (k:=k)) := NormedSpace.exp_continuous
  unfold ginibreOrdinaryAngularSiteMatrix ginibreAngularExponentialDeviation
  exact continuous_const.add (((((hExp.comp (continuous_fst.const_smul Complex.I)).sub continuous_const).add
    ((hExp.comp (continuous_snd.const_smul (-Complex.I))).sub continuous_const))).const_smul (1/3:ℂ))

private theorem exists_ginibreOrdinaryAngularSite_det_mem_slitPlane :
    ∃ r : ℝ, 0<r ∧ ∀ X Y : M, ‖X‖≤r → ‖Y‖≤r →
      (ginibreOrdinaryAngularSiteMatrix X Y).det∈Complex.slitPlane := by
  let F (z : M × M) := (ginibreOrdinaryAngularSiteMatrix z.1 z.2).det
  have hF : Continuous F := continuous_ginibreOrdinaryAngularSiteMatrix.matrix_det
  have hOne : F 0=1 := by
    simp [F,ginibreOrdinaryAngularSiteMatrix,ginibreAngularExponentialDeviation,ginibreMatrixExponential]
  have hT : Tendsto F (𝓝 (0:M × M)) (𝓝 (1:ℂ)) := hOne ▸ hF.continuousAt
  obtain ⟨r,hr,hBall⟩ := Metric.eventually_nhds_iff_ball.mp
    (hT.eventually (Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane))
  refine ⟨r/2,half_pos hr,fun X Y hX hY ↦ hBall (X,Y) ?_⟩
  rw [Metric.mem_ball,dist_zero_right,Prod.norm_def]
  have hr' : r/2<r := by linarith
  exact max_lt (hX.trans_lt hr') (hY.trans_lt hr')

set_option maxHeartbeats 3300000 in
theorem exists_continuousAt_ginibreCyclicOrdinaryAngularAction (k₀ : ℕ) :
    ∃ r : ℝ, 0<r ∧ ∀ {I : Type} [Fintype I] (p : I ≃ I) (W q : ℝ)
      (ξ : I → Matrix (Fin k₀) (Fin k₀) ℂ), (∀ i, ‖ξ i‖≤r) →
      ContinuousAt (ginibreCyclicOrdinaryAngularAction p W q) ξ := by
  obtain ⟨r,hr,hDet⟩ := exists_ginibreOrdinaryAngularSite_det_mem_slitPlane (k:=k₀)
  refine ⟨r,hr,?_⟩
  intro I _ p W q ξ hξ
  classical
  have hSite (q₀ : ℝ) (i : I) : ContinuousAt
      (fun x : I → Matrix (Fin k₀) (Fin k₀) ℂ ↦ ginibreOrdinaryAngularLog q₀ (x (p i)) (x i)) ξ := by
    let Γ (x : I → Matrix (Fin k₀) (Fin k₀) ℂ) := ginibreOrdinaryAngularSiteMatrix (x (p i)) (x i)
    have hPair : Continuous (fun x : I → Matrix (Fin k₀) (Fin k₀) ℂ ↦ (x (p i),x i)) :=
      (continuous_apply (p i)).prodMk (continuous_apply i)
    have hC : Continuous Γ := continuous_ginibreOrdinaryAngularSiteMatrix.comp hPair
    have hD := hDet (ξ (p i)) (ξ i) (hξ _) (hξ _)
    have hD' : (Γ ξ).det≠0 := Complex.slitPlane_ne_zero hD
    have hg : ContinuousAt Complex.log ((Γ ξ).det) := (analyticAt_clog hD).continuousAt
    have hInv : ContinuousAt (fun x ↦ (Γ x)⁻¹) ξ := by
      apply (continuousAt_matrix_inv (Γ ξ) ?_).comp hC.continuousAt
      have he : (Ring.inverse : ℂ → ℂ)=Inv.inv := funext Ring.inverse_eq_inv
      rw [he]
      exact continuousAt_inv₀ hD'
    have ht : ContinuousAt (fun x ↦ ((Γ x)⁻¹-1).trace) ξ :=
      continuous_id.matrix_trace.continuousAt.comp (hInv.sub continuousAt_const)
    have hDetC : ContinuousAt (fun x ↦ (Γ x).det) ξ := hC.matrix_det.continuousAt
    have hLogC : ContinuousAt (fun x ↦ Complex.log (Γ x).det) ξ :=
      ContinuousAt.comp (f:=fun x : I → Matrix (Fin k₀) (Fin k₀) ℂ ↦ (Γ x).det) hg hDetC
    have htC : ContinuousAt (fun x ↦ (q₀:ℂ)*((Γ x)⁻¹-1).trace) ξ := ht.const_mul _
    exact hLogC.add htC
  have hSum (a : ℝ) (s : Finset I) :
      ContinuousAt (fun x ↦ ∑ i ∈ s, ginibreOrdinaryAngularLog a (x (p i)) (x i)) ξ := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (continuousAt_const (y:=(0:ℂ)))
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hSite a i).add ih
  exact (continuousAt_const.mul (hSum q Finset.univ)).sub (continuousAt_const.mul (hSum 0 Finset.univ))

set_option maxHeartbeats 2200000 in
theorem exists_exp_ginibreCyclicOrdinaryAngularAction_eq (k₀ : ℕ) :
    ∃ r : ℝ, 0<r ∧ ∀ {I : Type} [Fintype I] (p : I ≃ I) (W : ℕ) (_hW : k₀≤W) (q : ℝ)
      (ξ : I → Matrix (Fin k₀) (Fin k₀) ℂ), (∀ i, ‖ξ i‖≤r) →
      Complex.exp (ginibreCyclicOrdinaryAngularAction p W q ξ)=
        ∏ i, ((ginibreOrdinaryAngularSiteMatrix (ξ (p i)) (ξ i)).det^(W-k₀)*
          Complex.exp ((W:ℂ)*(q:ℂ)*((ginibreOrdinaryAngularSiteMatrix (ξ (p i)) (ξ i))⁻¹-1).trace)) := by
  obtain ⟨r,hr,hDet⟩ := exists_ginibreOrdinaryAngularSite_det_mem_slitPlane (k:=k₀)
  refine ⟨r,hr,?_⟩
  intro I _ p W hW q ξ hξ
  let Γ (i : I) := ginibreOrdinaryAngularSiteMatrix (ξ (p i)) (ξ i)
  have hSum : ginibreCyclicOrdinaryAngularAction p W q ξ =
      ∑ i, (((W-k₀:ℕ):ℂ)*Complex.log (Γ i).det+
        (W:ℂ)*(q:ℂ)*((Γ i)⁻¹-1).trace) := by
    unfold ginibreCyclicOrdinaryAngularAction
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change (W:ℂ)*(Complex.log (Γ i).det+(q:ℂ)*((Γ i)⁻¹-1).trace)-
      (k₀:ℂ)*(Complex.log (Γ i).det+(0:ℂ)*((Γ i)⁻¹-1).trace)=_
    simp only [zero_mul,add_zero,Nat.cast_sub hW]
    ring
  rw [hSum,Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  have hN : (Γ i).det≠0 := Complex.slitPlane_ne_zero (hDet (ξ (p i)) (ξ i) (hξ _) (hξ _))
  rw [Complex.exp_add,Complex.exp_nat_mul,Complex.exp_log hN]

end NHBandPoisson
