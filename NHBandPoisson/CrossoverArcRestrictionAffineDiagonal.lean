module

public import NHBandPoisson.CrossoverArcRestrictionDiagonalMoments
public import NHBandPoisson.GaussianPinnedRowSplit
public import Mathlib.Analysis.Analytic.Polynomial

/-! In a diagonal Gaussian coordinate the actual restriction pencil
is affine with coefficient the matching principal minor. -/

@[expose] public noncomputable section

open Matrix Polynomial MeasureTheory Set
open scoped ENNReal NNReal

namespace NHBandPoisson

variable {W l : ℕ}
local notation "I" => Site W l
local notation "M" => BandMatrix W l

theorem crossoverArcRestrictionMatrix_addPinDiagonal
    (U V : Finset I) (A : M) (H η : I→ℂ) (ε s σ u : ℂ) (i : I) (d : ℂ) :
    crossoverArcRestrictionMatrix U V (addPinDiagonal A i d) H η ε s σ u=
      addPinDiagonal (crossoverArcRestrictionMatrix U V A H η ε s σ u) i d := by
  unfold addPinDiagonal crossoverArcRestrictionMatrix
  abel

theorem eval_crossoverArcRestrictionPencil_addPinDiagonal
    (U V : Finset I) (hVU : V⊆U) (A : M) (H η : I→ℂ) (ε s σ u : ℂ) (i : I) (d : ℂ) :
    (crossoverArcRestrictionPencilPolynomial U V (addPinDiagonal A i d) H η ε s σ).eval u=
      d*(principalMinor (crossoverArcRestrictionMatrix U V A H η ε s σ u) i).det+
      (crossoverArcRestrictionPencilPolynomial U V A H η ε s σ).eval u := by
  rw [eval_crossoverArcRestrictionPencilPolynomial U V hVU,
    eval_crossoverArcRestrictionPencilPolynomial U V hVU,crossoverArcRestrictionMatrix_addPinDiagonal]
  unfold addPinDiagonal
  have he : Matrix.single i i d=Matrix.diagonal (Pi.single i d) := by
    ext j k
    by_cases h : j=k
    · subst k
      by_cases hj : j=i
      · subst j
        simp
      · simp [Matrix.single_apply_of_row_ne (Ne.symm hj),Pi.single_eq_of_ne hj]
    · simp [Matrix.diagonal_apply_ne _ h,
        show ¬(i=j ∧ i=k) from fun h' ↦ h (h'.1.symm.trans h'.2)]
  rw [he,det_crossoverArc_add_singleDiagonal,add_comm]

theorem analyticOnNhd_crossoverArcRestriction_diagonalMinor
    (U V : Finset I) (hVU : V⊆U) (A : M) (H η : I→ℂ) (ε s σ : ℂ) (i : I) :
    AnalyticOnNhd ℂ
      (fun u ↦ (principalMinor (crossoverArcRestrictionMatrix U V A H η ε s σ u) i).det) univ := by
  let p (d : ℂ) := crossoverArcRestrictionPencilPolynomial U V (addPinDiagonal A i d) H η ε s σ
  let b := crossoverArcRestrictionPencilPolynomial U V A H η ε s σ
  have h (u : ℂ) : (principalMinor (crossoverArcRestrictionMatrix U V A H η ε s σ u) i).det=
      (p 1).eval u-b.eval u := by
    unfold p
    rw [eval_crossoverArcRestrictionPencil_addPinDiagonal U V hVU]
    simp [b]
  simp_rw [h]
  exact (AnalyticOnNhd.eval_polynomial (𝕜:=ℂ) (p 1)).sub (AnalyticOnNhd.eval_polynomial b)

theorem derivative_eval_crossoverArcRestrictionPencil_addPinDiagonal
    (U V : Finset I) (hVU : V⊆U) (A : M) (H η : I→ℂ) (ε s σ u : ℂ) (i : I) (d : ℂ) :
    let a (z : ℂ) := (principalMinor (crossoverArcRestrictionMatrix U V A H η ε s σ z) i).det
    let b := crossoverArcRestrictionPencilPolynomial U V A H η ε s σ
    (crossoverArcRestrictionPencilPolynomial U V (addPinDiagonal A i d) H η ε s σ).derivative.eval u=
      d*deriv a u+b.derivative.eval u := by
  intro a b
  have ha := (analyticOnNhd_crossoverArcRestriction_diagonalMinor U V hVU A H η ε s σ i u
    (mem_univ _)).differentiableAt.hasDerivAt
  have h := (ha.const_mul d).add (b.hasDerivAt u)
  exact ((crossoverArcRestrictionPencilPolynomial U V (addPinDiagonal A i d) H η ε s σ).hasDerivAt u).unique
    (h.congr_of_eventuallyEq (Filter.Eventually.of_forall
      (eval_crossoverArcRestrictionPencil_addPinDiagonal U V hVU A H η ε s σ · i d)))

def crossoverArcDiagonalCoordinate (i : I) : DirectedEntry W l := ⟨(i,i),Or.inl rfl⟩

theorem lintegral_matrixLaw_crossoverArc_pinDiagonal
    (i : I) (F : M→ℝ≥0∞) (hF : Measurable F) :
    let p := crossoverArcDiagonalCoordinate i
    let γ := entryLaw W
    (∫⁻ A,F A ∂matrixLaw W l)=
      ∫⁻ y,∫⁻ d,F (addPinDiagonal (assemble (insertPinnedRow p (y,0))) i d) ∂γ
        ∂Measure.pi (fun _ : RowOffPin p ↦ γ) := by
  intro p γ
  let μ := Measure.pi (fun _ : RowOffPin p ↦ γ)
  have hSplit : ((μ.prod γ).map (insertPinnedRow p))=sampleLaw W l := by
    unfold μ γ sampleLaw
    simp_rw [entryLaw_eq_circularGaussian]
    exact map_prod_insertPinnedRow _ p
  have hG : Measurable (fun x : DirectedEntry W l→ℂ ↦ F (assemble x)) :=
    hF.comp (continuous_assemble W l).measurable
  unfold matrixLaw
  rw [lintegral_map hF (continuous_assemble W l).measurable,← hSplit,
    lintegral_map hG (continuous_insertPinnedRow p).measurable]
  let G (x : (RowOffPin p→ℂ) × ℂ) := F (assemble (insertPinnedRow p x))
  have hM : Measurable G := hG.comp (continuous_insertPinnedRow p).measurable
  change (∫⁻ x,G x ∂μ.prod γ)=_
  rw [lintegral_prod G hM.aemeasurable]
  apply lintegral_congr
  intro y
  apply lintegral_congr
  intro d
  apply congrArg F
  ext j k
  by_cases h : Adjacent j.1 k.1
  · by_cases he : (⟨(j,k),h⟩ : DirectedEntry W l)=p
    · have hPair : (j,k)=(i,i) := congrArg Subtype.val he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hPair
      simp [assemble,h,addPinDiagonal,crossoverArcDiagonalCoordinate,p,insertPinnedRow]
    · have hjk : ¬(i=j ∧ i=k) := fun hh ↦ he (Subtype.ext
        (Prod.ext hh.1.symm hh.2.symm))
      simp [assemble,h,addPinDiagonal,Matrix.single_apply_of_ne _ _ _ _ _ hjk,insertPinnedRow,he]
  · have hjk : ¬(i=j ∧ i=k) := fun ⟨hj,hk⟩ ↦ h (hj ▸ hk ▸ Or.inl rfl)
    simp [assemble,h,addPinDiagonal,Matrix.single_apply_of_ne _ _ _ _ _ hjk]

end NHBandPoisson
