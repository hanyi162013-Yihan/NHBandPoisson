module

public import NHBandPoisson.CrossoverRankOneCenteredCofactor

/-! The sum of centered velocity cofactor weights agrees with the
ordinary rank-one pin weight in the unitary frame. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped BigOperators NNReal ENNReal ComplexConjugate

namespace NHBandPoisson

variable {l k m : ℕ}
local notation "R" => Fin 1 ⊕ Fin m
local notation "U" => ComplexUnitary R
variable (d : (Fin 1 ⊕ Fin m) ≃ Site (1+k) (l+1))
variable (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d))
local notation "S" => schurFlagReindexedRingSupport d
local notation "Y" => SchurFlagSplitRows S q

include d q

theorem norm_crossoverRankOneCenterBorder_unit (u : U) (x : Y) :
    ‖crossoverRankOneCenterBorder d q u (u.val.col (Sum.inl 0)) x‖ =
      ‖crossoverRankOnePinnedDet d q 0 0 (u,x)‖ := by
  let X := crossoverRankOneRegressedMatrix d q 0 u x
  let j : R := Sum.inl 0
  let B := (X*u.val).updateCol j (u.val.col j)
  let H := u.valᴴ*X*u.val
  let D := crossoverRankOnePinnedComplement d q 0 (u,x)
  have hD : H.toBlocks₂₂=D := schurFlagComplementColumns_compress u X
  have hB : u.valᴴ*B = H.updateCol j (Pi.single j 1) := by
    change u.valᴴ * (X*u.val).updateCol j (u.val.col j) = _
    rw [Matrix.mul_updateCol,← Matrix.mulVec_single_one,Matrix.mulVec_mulVec,
      complexUnitary_conjTranspose_mul,Matrix.one_mulVec,← Matrix.mul_assoc]
  have hBlock : H.updateCol j (Pi.single j 1) =
      Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℂ) H.toBlocks₁₂ 0 D := by
    ext i t
    rcases t with a|t
    · have ha : a=0 := Subsingleton.elim _ _
      subst a
      rcases i with b|i
      · have hb : b=0 := Subsingleton.elim _ _
        subst b
        simp [j]
      · simp [j]
    · rcases i with a|i
      · simp [j,Matrix.toBlocks₁₂]
      · simp [← hD,j,Matrix.toBlocks₂₂]
  have hNorm : ‖u.valᴴ.det‖=1 := by
    have hh := congrArg (fun M : Matrix R R ℂ ↦ ‖M.det‖)
      (complexUnitary_conjTranspose_mul u)
    rw [Matrix.det_mul,norm_mul,Matrix.det_one,norm_one,Matrix.det_conjTranspose,
      Complex.star_def,Complex.norm_conj] at hh
    rw [Matrix.det_conjTranspose,Complex.star_def,Complex.norm_conj]
    nlinarith [norm_nonneg u.val.det]
  change ‖B.det‖ = ‖(D- (0:ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)).det‖
  rw [zero_smul,sub_zero,← one_mul ‖B.det‖,← hNorm,← norm_mul,← Matrix.det_mul,hB,hBlock,
    Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,one_mul]

theorem integral_sq_crossoverRankOnePinnedDet_center (σ : ℝ≥0) (u : U) :
    (∫ x : Y, ‖crossoverRankOnePinnedDet d q 0 0 (u,x)‖^2
        ∂schurFlagRegressionSampleLaw S q σ) =
      ∑ i, ‖u.val i (Sum.inl 0)‖^2 * crossoverRankOneCenterCofactorWeight d q σ u i := by
  have h := integral_crossoverRankOneCenterBlockBorder_mul_conj d q σ u
    (fun _ ↦ 1) (fun _ ↦ 1)
  simp only [one_mul,map_one,Complex.mul_conj',← Complex.ofReal_pow,
    ← Complex.ofReal_sum] at h
  apply Complex.ofReal_injective
  rw [← h,integral_complex_ofReal]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x ↦ congrArg (fun v : ℝ ↦ v^2)
    (norm_crossoverRankOneCenterBorder_unit d q u x).symm

end NHBandPoisson
