module

public import NHBandPoisson.GinibreBCHExponential
public import NHBandPoisson.GinibreLogProductDerivative

/-! The local product logarithm has the quadratic commutator term. -/

@[expose] public noncomputable section

open Filter NormedSpace Matrix
open scoped Topology Matrix.Norms.Operator

namespace NHBandPoisson

theorem exists_norm_ginibreLogProduct_sub_BCH_le {A : Type*} [NormedRing A]
    [NormOneClass A] [NormedAlgebra ℂ A] [CompleteSpace A] {L : A → A}
    (hL : HasStrictFDerivAt L (1 : A →L[ℂ] A) 1)
    (hInv : ∀ᶠ X : A in 𝓝 0, L (exp X)=X) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ X Y : A, ∀ r : ℝ, ‖X‖≤r → ‖Y‖≤r → r≤δ →
        ‖L (exp X*exp Y)-ginibreBCHQuadratic X Y‖≤C*r^3 := by
  obtain ⟨C,hC,hBch⟩ := exists_norm_ginibreExp_mul_sub_expBCH_le (A:=A)
  obtain ⟨K,s,hs,hLip⟩ := hL.exists_lipschitzOnWith
  let Z (p : A × A) := ginibreBCHQuadratic p.1 p.2
  let f (p : A × A) := exp p.1*exp p.2
  let g (p : A × A) := exp (Z p)
  have hZ : Continuous Z := by
    unfold Z ginibreBCHQuadratic
    fun_prop
  have hExp : Continuous (exp : A → A) :=
    continuous_iff_continuousAt.mpr fun x ↦ (exp_analytic (𝕂:=ℂ) x).continuousAt
  have hF : Continuous f := (hExp.comp continuous_fst).mul (hExp.comp continuous_snd)
  have hG : Continuous g := hExp.comp hZ
  have hZ0 : Z 0 = 0 := by simp [Z,ginibreBCHQuadratic]
  have hf0 : f 0 = 1 := by simp [f]
  have hg0 : g 0 = 1 := by change exp (Z 0) = 1; rw [hZ0,exp_zero]
  have hFt : Tendsto f (𝓝 (0 : A × A)) (𝓝 (1:A)) := hf0 ▸ hF.continuousAt
  have hGt : Tendsto g (𝓝 (0 : A × A)) (𝓝 (1:A)) := hg0 ▸ hG.continuousAt
  have hZt : Tendsto Z (𝓝 (0 : A × A)) (𝓝 (0:A)) := hZ0 ▸ hZ.continuousAt
  obtain ⟨d,hd,hBall⟩ := Metric.eventually_nhds_iff_ball.mp
    ((hFt.eventually hs).and ((hGt.eventually hs).and (hZt.eventually hInv)))
  let δ := min (d/2) (1/3)
  refine ⟨((K:ℝ)+1)*C,δ,by positivity,lt_min (by positivity) (by norm_num),fun X Y r hX hY hr ↦ ?_⟩
  have hp : (X,Y) ∈ Metric.ball (0 : A × A) d := by
    rw [Metric.mem_ball,dist_zero_right,Prod.norm_def]
    have hr' : r < d := ((hr.trans (min_le_left _ _)).trans_lt (by linarith))
    exact max_lt (hX.trans_lt hr') (hY.trans_lt hr')
  obtain ⟨hsF,hsG,hLG⟩ := hBall _ hp
  have hDiff : ‖f (X,Y)-g (X,Y)‖≤C*r^3 := hBch X Y r hX hY (hr.trans (min_le_right _ _))
  have hR := (lipschitzOnWith_iff_norm_sub_le.mp hLip) hsF hsG
  change L (g (X,Y)) = Z (X,Y) at hLG
  change ‖L (f (X,Y))-Z (X,Y)‖ ≤ _
  rw [← hLG]
  exact hR.trans ((mul_le_mul_of_nonneg_left hDiff K.coe_nonneg).trans (by
    have hr₀ := (norm_nonneg X).trans hX
    nlinarith [mul_nonneg hC.le (pow_nonneg hr₀ 3)]))

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

theorem exists_norm_ginibreHermitianLogProduct_sub_BCH_le (hk : 0 < k) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ X Y : M, ∀ r : ℝ, ‖X‖≤r → ‖Y‖≤r → r≤δ →
        ‖ginibreHermitianLogProduct X Y -
          (-Complex.I) • ginibreBCHQuadratic (Complex.I • X) (Complex.I • Y)‖≤C*r^3 := by
  let : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  obtain ⟨C,δ,hC,hδ,h⟩ := exists_norm_ginibreLogProduct_sub_BCH_le
    (ginibreMatrixLogNear_hasStrictFDerivAt (k:=k)) (eventually_ginibreMatrixLogNear_exp (k:=k))
  refine ⟨C,δ,hC,hδ,fun X Y r hX hY hr ↦ ?_⟩
  have hIX : ‖Complex.I • X‖≤r := by simpa only [norm_smul,Complex.norm_I,one_mul] using hX
  have hIY : ‖Complex.I • Y‖≤r := by simpa only [norm_smul,Complex.norm_I,one_mul] using hY
  unfold ginibreHermitianLogProduct ginibreHermitianLogNear ginibreMatrixExponential
  rw [← smul_sub,norm_smul,norm_neg,Complex.norm_I,one_mul]
  exact h _ _ r hIX hIY hr

end NHBandPoisson
