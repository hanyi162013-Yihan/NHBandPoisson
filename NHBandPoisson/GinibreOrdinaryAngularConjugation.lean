module

public import NHBandPoisson.GinibreUnitaryEntryConj
public import NHBandPoisson.GinibreOrdinaryAngularWeight

/-! Entrywise conjugation of the unitary steps conjugates the
ordinary determinant and trace weight. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "C" => ginibreMatrixEntryConj k

theorem ginibreMatrixEntryConj_smul (c : ℂ) (X : M) :
    C (c • X)=star c • C X := by
  ext i j
  simp [Matrix.smul_apply,smul_eq_mul]

theorem ginibreMatrixEntryConj_real_smul (c : ℝ) (X : M) :
    C (c • X)=c • C X := by
  simp only [← Complex.coe_smul,ginibreMatrixEntryConj_smul,Complex.star_def,Complex.conj_ofReal]

theorem ginibreMatrixEntryConj_det (X : M) : (C X).det=star X.det :=
  ((starRingEnd ℂ).map_det X).symm

theorem ginibreMatrixEntryConj_trace (X : M) : (C X).trace=star X.trace :=
  (AddMonoidHom.map_trace (starRingEnd ℂ) X).symm

theorem ginibreMatrixEntryConj_nonsing_inv (X : M) : C X⁻¹=(C X)⁻¹ := by
  have hAdj : C X.adjugate=(C X).adjugate := (starRingEnd ℂ).map_adjugate X
  rw [Matrix.inv_def,Matrix.inv_def,Ring.inverse_eq_inv,Ring.inverse_eq_inv,
    ginibreMatrixEntryConj_smul,hAdj,ginibreMatrixEntryConj_det]
  exact congrArg (fun c : ℂ ↦ c • (C X).adjugate) (map_inv₀ (starRingEnd ℂ) X.det)

theorem ginibreMatrixEntryConj_exp_imaginary (X : M) :
    ginibreMatrixExponential (Complex.I • (-C X))=C (ginibreMatrixExponential (Complex.I • X)) := by
  rw [ginibreMatrixEntryConj_exp,ginibreMatrixEntryConj_smul,
    Complex.star_def,Complex.conj_I,smul_neg,neg_smul]

theorem ginibreMatrixEntryConj_exp_neg_imaginary (X : M) :
    ginibreMatrixExponential ((-Complex.I) • (-C X))=
      C (ginibreMatrixExponential ((-Complex.I) • X)) := by
  rw [ginibreMatrixEntryConj_exp,ginibreMatrixEntryConj_smul,
    star_neg,Complex.star_def,Complex.conj_I,neg_neg,smul_neg,neg_smul,neg_neg]

theorem ginibreOrdinaryAngularSiteMatrix_entryConj (X Y : M) :
    ginibreOrdinaryAngularSiteMatrix (-C X) (-C Y)=C (ginibreOrdinaryAngularSiteMatrix X Y) := by
  unfold ginibreOrdinaryAngularSiteMatrix ginibreAngularExponentialDeviation
  rw [ginibreMatrixEntryConj_exp_imaginary,ginibreMatrixEntryConj_exp_neg_imaginary,
    map_add,map_one,ginibreMatrixEntryConj_smul,map_add,map_sub,map_sub,map_one]
  rw [show star (1/3:ℂ)=(1/3:ℂ) by
    rw [show (1/3:ℂ)=((1/3:ℝ):ℂ) by push_cast; rfl]
    exact Complex.conj_ofReal _]

set_option maxHeartbeats 5500000 in
theorem exists_exp_ginibreCyclicOrdinaryAngularAction_entryConj (k₀ : ℕ) :
    ∃ r : ℝ, 0<r ∧ ∀ {I : Type} [Fintype I] (p : I ≃ I) (W : ℕ) (_ : k₀≤W) (q : ℝ)
      (ξ : I → Matrix (Fin k₀) (Fin k₀) ℂ), (∀ i, ‖ξ i‖≤r) →
      Complex.exp (ginibreCyclicOrdinaryAngularAction p W q (fun i ↦ -ginibreMatrixEntryConj k₀ (ξ i)))=
        star (Complex.exp (ginibreCyclicOrdinaryAngularAction p W q ξ)) := by
  obtain ⟨r,hr,hSite⟩ := exists_exp_ginibreCyclicOrdinaryAngularAction_eq k₀
  refine ⟨r,hr,?_⟩
  intro I _ p W hW q ξ hξ
  let y (i : I) := -ginibreMatrixEntryConj k₀ (ξ i)
  have hy (i : I) : ‖y i‖≤r := by
    simpa only [y,norm_neg,norm_ginibreMatrixEntryConj] using hξ i
  rw [show (fun i ↦ -ginibreMatrixEntryConj k₀ (ξ i))=y from rfl,
    hSite p W hW q y hy,hSite p W hW q ξ hξ]
  change (∏ i, _)=(starRingEnd ℂ) (∏ i, _)
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i _
  let Γ := ginibreOrdinaryAngularSiteMatrix (ξ (p i)) (ξ i)
  have hΓ : ginibreOrdinaryAngularSiteMatrix (y (p i)) (y i)=ginibreMatrixEntryConj k₀ Γ :=
    ginibreOrdinaryAngularSiteMatrix_entryConj (ξ (p i)) (ξ i)
  have hTr : (((ginibreMatrixEntryConj k₀ Γ)⁻¹)-1).trace=star (Γ⁻¹-1).trace := by
    rw [show (ginibreMatrixEntryConj k₀ Γ)⁻¹-1=ginibreMatrixEntryConj k₀ (Γ⁻¹-1) by
      rw [map_sub,map_one,ginibreMatrixEntryConj_nonsing_inv],ginibreMatrixEntryConj_trace]
  rw [hΓ,map_mul,map_pow,ginibreMatrixEntryConj_det,hTr,← Complex.exp_conj]
  congr 2
  change (W:ℂ)*(q:ℂ)*star (Γ⁻¹-1).trace =
    (starRingEnd ℂ) ((W:ℂ)*(q:ℂ)*(Γ⁻¹-1).trace)
  simp only [map_mul,map_natCast,Complex.star_def,Complex.conj_ofReal]

end NHBandPoisson
