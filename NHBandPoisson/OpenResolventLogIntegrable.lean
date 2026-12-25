module

public import NHBandPoisson.OpenResolventEntryWitness
public import NHBandPoisson.GaussianPolynomialLog

/-! Every scalar entry of an open-chain resolvent is almost surely
nonzero and its log modulus is integrable at a fixed spectral point. -/

@[expose] public section

open MeasureTheory
open scoped Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem openResolventEntry_polynomial_representation (hW : 0<W) (z : ℂ) (i j : Site W ℓ) :
    ∃ P Q : MvPolynomial (OpenDirectedEntry W ℓ) ℂ, P≠0 ∧ Q≠0 ∧
      ∀ x, (shiftedBandMatrix (assembleOpen x) z)⁻¹ i j =
        MvPolynomial.eval x P / MvPolynomial.eval x Q := by
  let Ξ := MvPolynomial (OpenDirectedEntry W ℓ) ℂ
  let T : Matrix (Site W ℓ) (Site W ℓ) Ξ := symbolicOpenMatrix W ℓ-(MvPolynomial.C z : Ξ) • 1
  let P := T.adjugate i j
  let Q := T.det
  have hT (x : OpenDirectedEntry W ℓ → ℂ) : (MvPolynomial.eval x).mapMatrix T=shiftedBandMatrix (assembleOpen x) z := by
    ext u v
    have hE := congrArg (fun A : BandMatrix W ℓ ↦ A u v) (symbolicOpenMatrix_map_eval x)
    change MvPolynomial.eval x (symbolicOpenMatrix W ℓ u v)=assembleOpen x u v at hE
    change MvPolynomial.eval x (symbolicOpenMatrix W ℓ u v-MvPolynomial.C z*(1 : Matrix (Site W ℓ) (Site W ℓ) Ξ) u v)=_
    rw [map_sub,map_mul,MvPolynomial.eval_C,hE]
    by_cases h : u=v <;> simp [Matrix.one_apply,h,shiftedBandMatrix]
  have hP (x : OpenDirectedEntry W ℓ → ℂ) :
      MvPolynomial.eval x P=(shiftedBandMatrix (assembleOpen x) z).adjugate i j := by
    have h := congrArg (fun A : BandMatrix W ℓ ↦ A i j) ((MvPolynomial.eval x).map_adjugate T)
    rw [hT] at h
    exact h
  have hQ (x : OpenDirectedEntry W ℓ → ℂ) :
      MvPolynomial.eval x Q=(shiftedBandMatrix (assembleOpen x) z).det := by
    unfold Q
    rw [RingHom.map_det,hT]
  have hRat (x : OpenDirectedEntry W ℓ → ℂ) :
      (shiftedBandMatrix (assembleOpen x) z)⁻¹ i j=MvPolynomial.eval x P/MvPolynomial.eval x Q := by
    rw [hP,hQ,Matrix.inv_def,Matrix.smul_apply,smul_eq_mul,Ring.inverse_eq_inv,div_eq_mul_inv,mul_comm]
  obtain ⟨x,hDet,hNonzero⟩ := exists_openResolventEntry_nonzero hW z i j
  refine ⟨P,Q,?_,?_,hRat⟩
  · intro hp
    exact hNonzero (by rw [hRat,hp,map_zero,zero_div])
  · intro hq
    refine hDet ?_
    rw [← hQ,hq,map_zero]

theorem ae_openResolventEntry_ne_zero (hW : 0<W) (z : ℂ) (i j : Site W ℓ) :
    ∀ᵐ A ∂openMatrixLaw W ℓ, (shiftedBandMatrix A z)⁻¹ i j≠0 := by
  obtain ⟨P,Q,hP,hQ,h⟩ := openResolventEntry_polynomial_representation hW z i j
  let := entryLaw_nullSingletonClass hW
  rw [openMatrixLaw,(measurableEmbedding_assembleOpen W ℓ).ae_map_iff]
  filter_upwards [ae_eval_ne_zero_pi (entryLaw W) P hP,ae_eval_ne_zero_pi (entryLaw W) Q hQ] with x hp hq
  rw [h]
  exact div_ne_zero hp hq

theorem integrable_log_openResolventEntry (hW : 0<W) (z : ℂ) (i j : Site W ℓ) :
    Integrable (fun A ↦ Real.log ‖(shiftedBandMatrix A z)⁻¹ i j‖) (openMatrixLaw W ℓ) := by
  obtain ⟨P,Q,hP,hQ,h⟩ := openResolventEntry_polynomial_representation hW z i j
  let F (A : BandMatrix W ℓ) := Real.log ‖(shiftedBandMatrix A z)⁻¹ i j‖
  have hF : Measurable F := Real.measurable_log.comp
    ((((measurable_complexMatrixInverse.comp (continuous_shiftedBandMatrix z).measurable)).eval_matrix
      (i := i) (j := j)).norm)
  unfold openMatrixLaw
  apply (integrable_map_measure hF.aestronglyMeasurable (continuous_assembleOpen W ℓ).measurable.aemeasurable).mpr
  refine (integrable_log_norm_mvPolynomial_ratio hW P Q hP hQ).congr ?_
  exact Filter.Eventually.of_forall (fun x ↦ (congrArg (fun v : ℂ ↦ Real.log ‖v‖) (h x)).symm)

end NHBandPoisson
