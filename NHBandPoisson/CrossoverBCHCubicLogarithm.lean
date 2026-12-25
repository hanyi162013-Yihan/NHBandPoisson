module

public import NHBandPoisson.CrossoverBCHCubicExponential
public import NHBandPoisson.CrossoverCompactBCHQuartic

/-! The cubic BCH approximation is valid for the local Hermitian
logarithm of the product, with a fourth-order norm remainder. -/

@[expose] public noncomputable section

open Filter NormedSpace Matrix
open scoped Topology Matrix.Norms.Operator

namespace NHBandPoisson

theorem exists_norm_logProduct_sub_crossoverBCHCubic_le
    {A : Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (L : A→A) (hL : HasStrictFDerivAt L (1:A→L[ℂ] A) 1)
    (hInv : ∀ᶠ X : A in 𝓝 0,L (exp X)=X) :
    ∃ C δ : ℝ,0<C ∧ 0<δ ∧ ∀ X Y : A,∀ r : ℝ,
      ‖X‖≤r → ‖Y‖≤r → r≤δ → ‖L (exp X*exp Y)-crossoverBCHCubic X Y‖≤C*r^4 := by
  obtain ⟨C,hC,hExpCompare⟩ := exists_norm_exp_mul_sub_exp_crossoverBCHCubic_le (A:=A)
  obtain ⟨K,s,hs,hLip⟩ := hL.exists_lipschitzOnWith
  let Z (p : A×A) := crossoverBCHCubic p.1 p.2
  let f (p : A×A) := exp p.1*exp p.2
  let g (p : A×A) := exp (Z p)
  have hZ : Continuous Z := by unfold Z crossoverBCHCubic ginibreBCHQuadratic; fun_prop
  have hExp : Continuous (exp : A→A) :=
    continuous_iff_continuousAt.mpr fun x ↦ (exp_analytic (𝕂:=ℂ) x).continuousAt
  have hf : Continuous f := (hExp.comp continuous_fst).mul (hExp.comp continuous_snd)
  have hg : Continuous g := hExp.comp hZ
  have hZ₀ : Z 0=0 := by simp [Z,crossoverBCHCubic,ginibreBCHQuadratic]
  have hf₀ : f 0=1 := by simp [f]
  have hg₀ : g 0=1 := by change exp (Z 0)=1; rw [hZ₀,exp_zero]
  have hfT : Tendsto f (𝓝 (0:A×A)) (𝓝 (1:A)) := hf₀ ▸ hf.continuousAt
  have hgT : Tendsto g (𝓝 (0:A×A)) (𝓝 (1:A)) := hg₀ ▸ hg.continuousAt
  have hZT : Tendsto Z (𝓝 (0:A×A)) (𝓝 (0:A)) := hZ₀ ▸ hZ.continuousAt
  obtain ⟨d,hd,hBall⟩ := Metric.eventually_nhds_iff_ball.mp
    ((hfT.eventually hs).and ((hgT.eventually hs).and (hZT.eventually hInv)))
  let δ := min (d/2) (1/4)
  refine ⟨((K:ℝ)+1)*C,δ,by positivity,lt_min (half_pos hd) (by norm_num),?_⟩
  intro X Y r hX hY hr
  have hp : (X,Y)∈Metric.ball (0:A×A) d := by
    rw [Metric.mem_ball,dist_zero_right,Prod.norm_def]
    have hd' := (hr.trans (min_le_left _ _)).trans_lt (half_lt_self hd)
    exact max_lt (hX.trans_lt hd') (hY.trans_lt hd')
  obtain ⟨hfS,hgS,hLG⟩ := hBall _ hp
  have hDiff : ‖f (X,Y)-g (X,Y)‖≤C*r^4 :=
    hExpCompare X Y r hX hY (hr.trans (min_le_right _ _))
  have hBound := (lipschitzOnWith_iff_norm_sub_le.mp hLip) hfS hgS
  change L (g (X,Y))=Z (X,Y) at hLG
  change ‖L (f (X,Y))-Z (X,Y)‖≤_
  rw [← hLG]
  calc
    _ ≤ (K:ℝ)*(C*r^4) := hBound.trans (mul_le_mul_of_nonneg_left hDiff K.coe_nonneg)
    _ = ((K:ℝ)*C)*r^4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hC.le) (by positivity)

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

theorem crossoverHermitianBCHCubic_eq [Nonempty (Fin k)] (X Y : M) :
    (-Complex.I) • crossoverBCHCubic (Complex.I • X) (Complex.I • Y) =
      X+Y+ginibreAngularBCHCommutator X Y+crossoverAngularBCHCubicTerm X Y := by
  let K := X*Y-Y*X
  let D := X*K-K*X-(Y*K-K*Y)
  have hProduct (A B : M) : (Complex.I • A)*(Complex.I • B)= -(A*B) := by
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,Complex.I_mul_I,neg_one_smul]
  have hK : (Complex.I • X)*(Complex.I • Y)-(Complex.I • Y)*(Complex.I • X)= -K := by
    rw [hProduct,hProduct]
    dsimp only [K]
    abel
  have hD : (Complex.I • X)*(-K)-(-K)*(Complex.I • X)-
      ((Complex.I • Y)*(-K)-(-K)*(Complex.I • Y))=(-Complex.I) • D := by
    dsimp only [D]
    simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_neg,Matrix.neg_mul,smul_neg,neg_smul,smul_sub]
  rw [crossoverBCHCubic,smul_add,ginibreHermitianBCHQuadratic_eq,hK,hD]
  rw [smul_comm (-Complex.I) (1/12:ℝ),smul_smul,neg_mul_neg,Complex.I_mul_I,neg_one_smul,smul_neg,
    ← neg_smul]
  congr 1
  change ((-(1/12:ℝ):ℝ):ℂ) • D = (-(1/12):ℂ) • D
  push_cast
  rfl

theorem exists_norm_ginibreHermitianLogProduct_sub_crossoverBCHCubic_le (hk : 0<k) :
    ∃ C δ : ℝ,0<C ∧ 0<δ ∧ ∀ X Y : M,∀ r : ℝ,‖X‖≤r → ‖Y‖≤r → r≤δ →
      ‖ginibreHermitianLogProduct X Y-
        (X+Y+ginibreAngularBCHCommutator X Y+crossoverAngularBCHCubicTerm X Y)‖≤C*r^4 := by
  let : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  obtain ⟨C,δ,hC,hδ,hBCH⟩ := exists_norm_logProduct_sub_crossoverBCHCubic_le _
    (ginibreMatrixLogNear_hasStrictFDerivAt (k:=k)) (eventually_ginibreMatrixLogNear_exp (k:=k))
  refine ⟨C,δ,hC,hδ,?_⟩
  intro X Y r hX hY hr
  have hi (Z : M) : ‖Complex.I • Z‖=‖Z‖ := by rw [norm_smul,Complex.norm_I,one_mul]
  have h := hBCH (Complex.I • X) (Complex.I • Y) r
    ((hi X).trans_le hX) ((hi Y).trans_le hY) hr
  rw [← crossoverHermitianBCHCubic_eq]
  unfold ginibreHermitianLogProduct ginibreHermitianLogNear ginibreMatrixExponential
  rw [← smul_sub,norm_smul,norm_neg,Complex.norm_I,one_mul]
  exact h

end NHBandPoisson
