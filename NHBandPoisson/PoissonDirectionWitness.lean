module

public import NHBandPoisson.OpenResolventLogIntegrable
public import NHBandPoisson.SimpleSpectrum
public import NHBandPoisson.RowMassRadialTail

/-! A path sample is also realized by the periodic support after setting
the wrap entries to zero. This supplies a nonvanishing polynomial witness
for every periodic resolvent entry, including at spectral parameter zero. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem directionRing_witness (x : OpenDirectedEntry W ℓ → ℂ) :
    ∃ y : DirectedEntry W ℓ → ℂ, assemble y = assembleOpen x := by
  refine ⟨fun t ↦ assembleOpen x t.val.1 t.val.2,?_⟩
  ext i j
  by_cases h : Adjacent i.1 j.1
  · simp [assemble,h]
  · have hn : ¬OpenAdjacent i.1 j.1 := mt openAdjacent_adjacent h
    simp [assemble,h,assembleOpen,hn]

theorem ringResolventEntry_polynomial_representation (hW : 0<W) (z : ℂ) (i j : Site W ℓ) :
    ∃ P Q : MvPolynomial (DirectedEntry W ℓ) ℂ, P≠0 ∧ Q≠0 ∧
      ∀ x, (shiftedBandMatrix (assemble x) z)⁻¹ i j =
        MvPolynomial.eval x P / MvPolynomial.eval x Q := by
  let Ξ := MvPolynomial (DirectedEntry W ℓ) ℂ
  let T : Matrix (Site W ℓ) (Site W ℓ) Ξ := symbolicBandMatrix W ℓ-(MvPolynomial.C z : Ξ) • 1
  let P := T.adjugate i j
  let Q := T.det
  have hT (x : DirectedEntry W ℓ → ℂ) : (MvPolynomial.eval x).mapMatrix T=shiftedBandMatrix (assemble x) z := by
    ext u v
    have hE := congrArg (fun A : BandMatrix W ℓ ↦ A u v) (symbolicBandMatrix_map_eval x)
    change MvPolynomial.eval x (symbolicBandMatrix W ℓ u v)=assemble x u v at hE
    change MvPolynomial.eval x (symbolicBandMatrix W ℓ u v-MvPolynomial.C z*(1 : Matrix (Site W ℓ) (Site W ℓ) Ξ) u v)=_
    rw [map_sub,map_mul,MvPolynomial.eval_C,hE]
    by_cases h : u=v <;> simp [Matrix.one_apply,h,shiftedBandMatrix]
  have hP (x : DirectedEntry W ℓ → ℂ) :
      MvPolynomial.eval x P=(shiftedBandMatrix (assemble x) z).adjugate i j := by
    have h := congrArg (fun A : BandMatrix W ℓ ↦ A i j) ((MvPolynomial.eval x).map_adjugate T)
    rw [hT] at h
    exact h
  have hQ (x : DirectedEntry W ℓ → ℂ) :
      MvPolynomial.eval x Q=(shiftedBandMatrix (assemble x) z).det := by
    unfold Q
    rw [RingHom.map_det,hT]
  have hRat (x : DirectedEntry W ℓ → ℂ) :
      (shiftedBandMatrix (assemble x) z)⁻¹ i j=MvPolynomial.eval x P/MvPolynomial.eval x Q := by
    rw [hP,hQ,Matrix.inv_def,Matrix.smul_apply,smul_eq_mul,Ring.inverse_eq_inv,div_eq_mul_inv,mul_comm]
  obtain ⟨u,hDet,hNonzero⟩ := exists_openResolventEntry_nonzero hW z i j
  obtain ⟨x,hx⟩ := directionRing_witness u
  rw [← hx] at hDet hNonzero
  refine ⟨P,Q,?_,?_,hRat⟩
  · intro hp
    exact hNonzero (by rw [hRat,hp,map_zero,zero_div])
  · intro hq
    refine hDet ?_
    rw [← hQ,hq,map_zero]

theorem ae_ringResolventEntry_ne_zero (hW : 0<W) (z : ℂ) (i j : Site W ℓ) :
    ∀ᵐ A ∂matrixLaw W ℓ, (shiftedBandMatrix A z)⁻¹ i j≠0 := by
  obtain ⟨P,Q,hP,hQ,h⟩ := ringResolventEntry_polynomial_representation hW z i j
  let := entryLaw_nullSingletonClass hW
  rw [matrixLaw,(measurableEmbedding_assemble W ℓ).ae_map_iff]
  filter_upwards [ae_eval_ne_zero_pi (entryLaw W) P hP,ae_eval_ne_zero_pi (entryLaw W) Q hQ] with x hp hq
  rw [h]
  exact div_ne_zero hp hq


end NHBandPoisson

