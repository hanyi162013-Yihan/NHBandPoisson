module

public import NHBandPoisson.GinibreBCHLogDerivative
public import NHBandPoisson.GinibreAngularBCHTrace
public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-! The derivative of the Hermitian angular transfer has commutator blocks and quadratic error. -/

@[expose] public noncomputable section

open Matrix NormedSpace Filter
open scoped Matrix.Norms.Operator Topology

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "operatorTopology" =>
  Matrix.linftyOpNormedAddCommGroup.toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

theorem eventually_ginibreMatrixLogNear_differentiableAt_real :
    letI : TopologicalSpace M := operatorTopology
    ∀ᶠ Z : M in 𝓝 (1:M), DifferentiableAt ℝ (ginibreMatrixLogNear (k:=k)) Z := by
  have h : ContDiffAt ℂ 1 (ginibreMatrixLogNear (k:=k)) (1:M) :=
    ginibreMatrixLogNear_contDiffAt.of_le le_top
  exact (h.eventually (by norm_num)).mono fun _ hZ ↦
    (hZ.differentiableAt (by norm_num)).restrictScalars ℝ

theorem exists_norm_ginibreMatrixLogProduct_fderiv_sub_BCH_le (hk : 0<k) :
    ∃ C δ : ℝ, 0<C ∧ 0<δ ∧
      ∀ X Y H K : M, ∀ r : ℝ, ‖X‖<r → ‖Y‖<r → r≤δ →
        ‖fderiv ℝ (fun p : M × M ↦ ginibreMatrixLogNear
          (ginibreMatrixExponential p.1*ginibreMatrixExponential p.2)) (X,Y) (H,K)-
          ginibreBCHDerivativeLinearPart X Y H K‖≤C*r^2*(‖H‖+‖K‖) := by
  let : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  refine exists_norm_ginibreLogProduct_fderiv_sub_BCH_le ginibreMatrixLogNear
    eventually_ginibreMatrixLogNear_differentiableAt_real eventually_ginibreMatrixExponential_logNear ?_
  obtain ⟨A,d,hA,hd,hBch⟩ := exists_norm_ginibreLogProduct_sub_BCH_le
    (ginibreMatrixLogNear_hasStrictFDerivAt (k:=k)) (eventually_ginibreMatrixLogNear_exp (k:=k))
  refine ⟨A+1,min d 1,by positivity,lt_min hd zero_lt_one,fun X Y r hX hY hr ↦ ?_⟩
  have h := hBch X Y r hX hY (hr.trans (min_le_left _ _))
  have hQ : ‖ginibreBCHQuadratic X Y-(X+Y)‖≤r^2 := by
    rw [ginibreBCHQuadratic,add_sub_cancel_left]
    exact norm_ginibreBCHCommutator_le X Y hX hY
  calc
    _ ≤ ‖ginibreMatrixLogNear (exp X*exp Y)-ginibreBCHQuadratic X Y‖+
          ‖ginibreBCHQuadratic X Y-(X+Y)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ A*r^3+r^2 := add_le_add h hQ
    _ ≤ _ := by
      rw [pow_succ]
      nlinarith [mul_nonneg (mul_nonneg hA.le (sq_nonneg r))
        (sub_nonneg.mpr (hr.trans (min_le_right _ _)))]

theorem ginibreAngularBCHDerivativeLinearPart_eq (X Y H K : M) :
    (-Complex.I) • ginibreBCHDerivativeLinearPart
        (Complex.I • X) (Complex.I • Y) (Complex.I • H) (Complex.I • K) =
      H+K+ginibreAngularBCHCommutator H Y+ginibreAngularBCHCommutator X K := by
  have hProd (A B : M) : (Complex.I • A)*(Complex.I • B)=-(A*B) := by
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,Complex.I_mul_I,neg_one_smul]
  have hScalar : (-Complex.I)*Complex.I=1 := by rw [neg_mul,Complex.I_mul_I,neg_neg]
  have hForm : (Complex.I • H)*(Complex.I • Y)+(Complex.I • X)*(Complex.I • K)-
      (Complex.I • K)*(Complex.I • X)-(Complex.I • Y)*(Complex.I • H)=
        -((H*Y-Y*H)+(X*K-K*X)) := by
    simp only [hProd]
    abel
  rw [ginibreBCHDerivativeLinearPart,hForm,smul_add,smul_add,smul_smul,smul_smul,hScalar,one_smul,one_smul,
    smul_comm (-Complex.I) (1/2:ℝ),smul_neg,← neg_smul,neg_neg]
  simp only [ginibreAngularBCHCommutator_eq_scaled,smul_add,add_assoc]

theorem exists_ginibreMatrixLogProduct_differentiableAt_real :
    ∃ e>0, ∀ p : M × M, ‖p‖<e → DifferentiableAt ℝ
      (fun p : M × M ↦ ginibreMatrixLogNear
        (ginibreMatrixExponential p.1*ginibreMatrixExponential p.2)) p := by
  let : TopologicalSpace M := operatorTopology
  let f (p : M × M) := ginibreMatrixExponential p.1*ginibreMatrixExponential p.2
  have hExp : Continuous (ginibreMatrixExponential (k:=k)) := exp_continuous
  have hF : Continuous f := (hExp.comp continuous_fst).mul (hExp.comp continuous_snd)
  have h0 : f 0=1 := by simp [f,ginibreMatrixExponential]
  have hT : Tendsto f (𝓝 (0:M × M)) (𝓝 (1:M)) := by rw [← h0]; exact hF.continuousAt
  obtain ⟨e,he,h⟩ := Metric.eventually_nhds_iff_ball.mp
    (hT.eventually (eventually_ginibreMatrixLogNear_differentiableAt_real (k:=k)))
  refine ⟨e,he,fun p hp ↦ ?_⟩
  have hp' : p ∈ Metric.ball (0:M × M) e := by
    simpa only [Metric.mem_ball,dist_zero_right] using hp
  have dx : DifferentiableAt ℝ (ginibreMatrixExponential (k:=k)) p.1 :=
    (exp_analytic (𝕂:=ℝ) _).differentiableAt
  have dy : DifferentiableAt ℝ (ginibreMatrixExponential (k:=k)) p.2 :=
    (exp_analytic (𝕂:=ℝ) _).differentiableAt
  exact (h _ hp').comp p ((dx.comp p differentiableAt_fst).mul (dy.comp p differentiableAt_snd))

theorem exists_ginibreHermitianLogProduct_differentiableAt_real :
    ∃ e>0, ∀ p : M × M, ‖p‖<e → DifferentiableAt ℝ
      (fun p : M × M ↦ ginibreHermitianLogProduct p.1 p.2) p := by
  obtain ⟨e,he,h⟩ := exists_ginibreMatrixLogProduct_differentiableAt_real (k:=k)
  let Iₗ : M →L[ℝ] M := (Complex.I • (1 : M →L[ℂ] M)).restrictScalars ℝ
  let Nₗ : M →L[ℝ] M := ((-Complex.I) • (1 : M →L[ℂ] M)).restrictScalars ℝ
  let S := Iₗ.prodMap Iₗ
  refine ⟨e,he,fun p hp ↦ ?_⟩
  have hp' : ‖S p‖<e := by
    change ‖(Complex.I • p.1,Complex.I • p.2)‖<e
    simpa only [Prod.norm_def,norm_smul,Complex.norm_I,one_mul] using hp
  exact Nₗ.differentiableAt.comp p ((h (S p) hp').comp p S.differentiableAt)

theorem exists_norm_ginibreHermitianLogProduct_fderiv_sub_BCH_le (hk : 0<k) :
    ∃ C δ : ℝ, 0<C ∧ 0<δ ∧
      ∀ X Y H K : M, ∀ r : ℝ, ‖X‖<r → ‖Y‖<r → r≤δ →
        ‖fderiv ℝ (fun p : M × M ↦ ginibreHermitianLogProduct p.1 p.2) (X,Y) (H,K)-
          (H+K+ginibreAngularBCHCommutator H Y+ginibreAngularBCHCommutator X K)‖≤
          C*r^2*(‖H‖+‖K‖) := by
  obtain ⟨C,d,hC,hd,h⟩ := exists_norm_ginibreMatrixLogProduct_fderiv_sub_BCH_le (k:=k) hk
  let f (p : M × M) := ginibreMatrixExponential p.1*ginibreMatrixExponential p.2
  let g (p : M × M) := ginibreMatrixLogNear (f p)
  let Iₗ : M →L[ℝ] M := (Complex.I • (1 : M →L[ℂ] M)).restrictScalars ℝ
  let Nₗ : M →L[ℝ] M := ((-Complex.I) • (1 : M →L[ℂ] M)).restrictScalars ℝ
  let S := Iₗ.prodMap Iₗ
  obtain ⟨e,he,hBall⟩ := exists_ginibreMatrixLogProduct_differentiableAt_real (k:=k)
  refine ⟨C,min d e,hC,lt_min hd he,fun X Y H K r hX hY hr ↦ ?_⟩
  have hIX : ‖Complex.I • X‖<r := by simpa only [norm_smul,Complex.norm_I,one_mul] using hX
  have hIY : ‖Complex.I • Y‖<r := by simpa only [norm_smul,Complex.norm_I,one_mul] using hY
  have hp : ‖(Complex.I • X,Complex.I • Y)‖<e := by
    rw [Prod.norm_def]
    exact max_lt (hIX.trans_le (hr.trans (min_le_right _ _))) (hIY.trans_le (hr.trans (min_le_right _ _)))
  have hg : DifferentiableAt ℝ g (S (X,Y)) := hBall _ hp
  have hf' := Nₗ.hasFDerivAt.comp (X,Y) (hg.hasFDerivAt.comp (X,Y) S.hasFDerivAt)
  have hChain := congrArg (fun D : M × M →L[ℝ] M ↦ D (H,K)) hf'.fderiv
  change fderiv ℝ (fun p : M × M ↦ ginibreHermitianLogProduct p.1 p.2) (X,Y) (H,K) =
    (-Complex.I) • fderiv ℝ g (Complex.I • X,Complex.I • Y) (Complex.I • H,Complex.I • K) at hChain
  rw [hChain,← ginibreAngularBCHDerivativeLinearPart_eq,← smul_sub,norm_smul,norm_neg,Complex.norm_I,one_mul]
  have h' := h (Complex.I • X) (Complex.I • Y) (Complex.I • H) (Complex.I • K) r hIX hIY
    (hr.trans (min_le_left _ _))
  simpa only [norm_smul,Complex.norm_I,one_mul] using h'

end NHBandPoisson
