module

public import NHBandPoisson.CrossoverRankOneMatrixPalmCoarea
public import NHBandPoisson.CrossoverLogarithmicSpectrumCount

/-! Marking the pin by a count of the remaining eigenvalues is the
same as testing the spectrum of the complementary Schur block. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal NNReal

namespace NHBandPoisson

variable {l k m n : ℕ}
local notation "R" => Fin 1 ⊕ Fin m
local notation "I" => Site (1+k) (l+1)
local notation "M" => BandMatrix (1+k) (l+1)
local notation "B" => BandEigenvalueIndex (1+k) (l+1)
local notation "P" => FlagLowerEntry 1 → ℂ
local notation "U" => ComplexUnitary R

set_option maxHeartbeats 1500000 in
theorem ae_crossoverRankOneRegressedMatrix_roots (d : R≃I)
    (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d))
    (a : ℂ) (u : U)
    (hu : ∀ r, (schurFlagRowPivotBlock
      (schurFlagSupportedPivotEmbedding (schurFlagReindexedRingSupport d) q)
      (schurFlagUnitaryColumns u) r).det≠0) :
    let S := schurFlagReindexedRingSupport d
    let σ : ℝ≥0 := (6*(((1+k:ℕ):ℝ≥0)))⁻¹
    ∀ᵐ y ∂schurFlagRegressionSampleLaw S q σ,
      ((crossoverRankOneRegressedMatrix d q a u y).submatrix d.symm d.symm).charpoly.roots =
        {a} + (crossoverRankOnePinnedComplement d q a (u,y)).charpoly.roots := by
  intro S σ
  let Q := schurFlagUnitaryColumns u
  let A := schurFlagUpperOfSpectral (fun _ : Fin 1 ↦ a) (0:P)
  let f := schurFlagIntrinsicRegressionMap S q (Q,A)
  have hf : Measurable f := (measurable_schurFlagIntrinsicRegressionMap S q).comp
    (measurable_const.prodMk measurable_id)
  have hRan := ae_schurFlagRowRegression_constraints S q σ Q A hu
  rw [schurFlagRowRegression_eq_intrinsic S q σ Q A hu] at hRan
  filter_upwards [ae_of_ae_map hf.aemeasurable hRan] with y hy
  let T := crossoverRankOneRegressedMatrix d q a u y
  let D := crossoverRankOnePinnedComplement d q a (u,y)
  have hUinv : u.val⁻¹=u.valᴴ := Matrix.inv_eq_left_inv (complexUnitary_conjTranspose_mul u)
  have hUdet := Matrix.isUnit_det_of_left_inverse (complexUnitary_conjTranspose_mul u)
  have hPoly : T.charpoly=A.charpoly*D.charpoly := by
    have hT := charpoly_schurFlagAdaptedBlocks u.val T A hUdet hy
    rw [hUinv,schurFlagComplementColumns_compress] at hT
    exact hT
  have ha : A.charpoly=Polynomial.X-Polynomial.C a := by
    simp [A,schurFlagUpperOfSpectral,Matrix.charpoly_diagonal]
  have hNZ : A.charpoly*D.charpoly≠0 :=
    mul_ne_zero A.charpoly_monic.ne_zero D.charpoly_monic.ne_zero
  change (T.submatrix d.symm d.symm).charpoly.roots=_
  rw [show (T.submatrix d.symm d.symm).charpoly=T.charpoly from Matrix.charpoly_reindex d T,
    hPoly,Polynomial.roots_mul hNZ,ha,Polynomial.roots_X_sub_C]

set_option maxHeartbeats 2300000 in
/-- Finite coarea for a two-eigenvalue test vanishing on the diagonal.
The second argument on the right is an actual root of the pin complement. -/
theorem lintegral_crossoverRankOneReducedPalmCount
    (h : (l+1)*(1+k)=n+1) (hm : 1+m=n+1)
    (g : ℂ × ℂ → ℝ≥0∞) (hg : Measurable g) (hDiag : ∀ a, g (a,a)=0) :
    let d := schurFlagRingLayout h hm
    let S := schurFlagReindexedRingSupport d
    let q := schurFlagRingPivots d (by omega : 1≤1+k)
    let σ : ℝ≥0 := (6*(((1+k:ℕ):ℝ≥0)))⁻¹
    (∫⁻ A : M,∑ i : B,∑ j : B,g (orderedEigenvalues A i,orderedEigenvalues A j)
        ∂matrixLaw (1+k) (l+1)) =
      ENNReal.ofReal (schurFlagReferenceVolumeFactor (1+m) 1) *
        ∫⁻ a : ℂ,∫⁻ u : U,crossoverRankOnePinConstraint d q a u *
          ∫⁻ y,ENNReal.ofReal (‖crossoverRankOnePinnedDet d q a a (u,y)‖^2) *
            (∑ j : Fin (Fintype.card (Fin m)),g (a,orderedEigenvalues (crossoverRankOnePinnedComplement d q a (u,y)) j))
            ∂schurFlagRegressionSampleLaw S q σ
          ∂complexUnitaryHaar R := by
  intro d S q σ
  let G (p : ℂ × M) := ∑ j : B,g (p.1,orderedEigenvalues p.2 j)
  have hG : Measurable G := Finset.measurable_fun_sum _ fun j _ ↦ hg.comp
    (measurable_fst.prodMk ((measurable_orderedEigenvalues.eval (a:=j)).comp measurable_snd))
  refine (lintegral_crossoverRankOneMatrixPalmCoarea h hm G hG).trans ?_
  apply congrArg (ENNReal.ofReal (schurFlagReferenceVolumeFactor (1+m) 1) * ·)
  apply lintegral_congr
  intro a
  apply lintegral_congr_ae
  filter_upwards [ae_haarFlag_rowPivots_ne_zero (schurFlagSupportedPivotEmbedding S q)] with u hu
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_crossoverRankOneRegressedMatrix_roots d q a u hu] with y hy
  congr 1
  unfold G
  rw [sum_orderedEigenvalues_eq_sum_roots _ (fun z ↦ g (a,z)),
    sum_orderedEigenvalues_eq_sum_roots _ (fun z ↦ g (a,z)),
    hy,Multiset.map_add,Multiset.sum_add,Multiset.map_singleton,Multiset.sum_singleton,hDiag,zero_add]

end NHBandPoisson
