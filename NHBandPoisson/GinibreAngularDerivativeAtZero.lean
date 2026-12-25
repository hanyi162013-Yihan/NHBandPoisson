module

public import NHBandPoisson.GinibreAngularBCHDerivative

/-! The derivative estimate also holds for closed balls, including radius zero. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

theorem ginibreHermitianLogProduct_fderiv_zero (H K : M) :
    fderiv ℝ (fun p : M × M ↦ ginibreHermitianLogProduct p.1 p.2) 0 (H,K)=H+K := by
  have h := ginibreLogProduct_hasStrictFDerivAt (ginibreMatrixLogNear_hasStrictFDerivAt (k:=k))
  have g := congrArg (fun L : M × M →L[ℝ] M ↦ L (H,K)) (h.hasFDerivAt.restrictScalars ℝ).fderiv
  exact g

theorem exists_norm_ginibreHermitianLogProduct_fderiv_sub_BCH_le_closed (hk : 0<k) :
    ∃ C δ : ℝ, 0<C ∧ 0<δ ∧
      ∀ X Y H K : M, ∀ r : ℝ, ‖X‖≤r → ‖Y‖≤r → r≤δ →
        ‖fderiv ℝ (fun p : M × M ↦ ginibreHermitianLogProduct p.1 p.2) (X,Y) (H,K)-
          (H+K+ginibreAngularBCHCommutator H Y+ginibreAngularBCHCommutator X K)‖≤
          C*r^2*(‖H‖+‖K‖) := by
  obtain ⟨C,d,hC,hd,h⟩ := exists_norm_ginibreHermitianLogProduct_fderiv_sub_BCH_le (k:=k) hk
  refine ⟨4*C,d/2,by positivity,by positivity,fun X Y H K r hX hY hr ↦ ?_⟩
  have hr₀ : 0≤r := (norm_nonneg X).trans hX
  rcases hr₀.eq_or_lt with hrE|hrP
  · have hX' : X=0 := norm_le_zero_iff.mp (hX.trans hrE.ge)
    have hY' : Y=0 := norm_le_zero_iff.mp (hY.trans hrE.ge)
    subst X
    subst Y
    have h0 := ginibreHermitianLogProduct_fderiv_zero H K
    change fderiv ℝ (fun p : M × M ↦ ginibreHermitianLogProduct p.1 p.2) (0,0) (H,K)=H+K at h0
    rw [h0]
    simp [ginibreAngularBCHCommutator,← hrE]
  · have h' := h X Y H K (2*r) (hX.trans_lt (by linarith)) (hY.trans_lt (by linarith)) (by linarith)
    exact h'.trans_eq (by ring)

end NHBandPoisson
