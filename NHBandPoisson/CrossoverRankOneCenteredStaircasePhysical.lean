module

public import NHBandPoisson.CrossoverRankOneCenteredStaircaseMinor
public import NHBandPoisson.CrossoverRankOneMixedPhysicalBorder

/-! The rank-one projection in the actual spatial Schur source is
the normalized mass average of the physical causal staircase. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators ComplexConjugate

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "X" => Fin 1 × Fin 1
local notation "A" => (X × Fin l) ⊕ X

def crossoverRankOneCutMass (x : Fin l→ℝ) (i : J) : ℝ :=
  Real.exp (crossoverCutHeight x i)/(∑ j, Real.exp (crossoverCutHeight x j))

theorem crossoverRankOneCutMass_nonneg (x : Fin l→ℝ) (i : J) :
    0≤crossoverRankOneCutMass x i := by unfold crossoverRankOneCutMass; positivity

theorem sum_crossoverRankOneCutMass (x : Fin l→ℝ) :
    (∑ j, crossoverRankOneCutMass x j)=1 := by
  have h : 0<∑ j : J, Real.exp (crossoverCutHeight x j) :=
    Finset.sum_pos (fun j _ ↦ Real.exp_pos _) Finset.univ_nonempty
  simp only [crossoverRankOneCutMass, ← Finset.sum_div, div_self h.ne']

set_option maxHeartbeats 1800000 in
theorem crossoverRankOneModeStaircase_spatial_projected_eq_cut
    (x : Fin l→ℝ) (z : J→ℂ) :
    let b := Fin.snoc (α:=fun _ ↦ ℝ) x (-∑ j,x j)
    let e := crossoverRankOneModeSiteEquiv l
    let P := ginibreCycleFrameAdjoint l (crossoverRankOnePhysicalFrame b)*
      (ginibreCycleNormalColumns l : Matrix A X ℂ)
    let Z := Matrix.diagonal (z ∘ e)
    let S := crossoverRankOneModeStaircase b
    Z*S-Z*P*Pᴴ*S=
      (Matrix.diagonal z*crossoverRankOneCenteredCutStaircase x (crossoverRankOneCutMass x)).submatrix e e := by
  intro b e P Z S
  let H := crossoverRankOneCutScale x
  let μ := crossoverRankOneCutMass x
  let R : ℝ := ∑ j : J, Real.exp (crossoverCutHeight x j)
  have hR : 0<R := Finset.sum_pos (fun j _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hL : 0<((l+1:ℕ):ℝ) := by positivity
  have hMass (i : J) : crossoverRankOnePhysicalMass b i/((l+1:ℕ):ℝ)=μ i := by
    unfold crossoverRankOnePhysicalMass μ crossoverRankOneCutMass
    simp only [b, cyclicPrefixValues_free_eq_crossoverCutHeight]
    change Real.exp (crossoverCutHeight x i)/(R/((l+1:ℕ):ℝ))/((l+1:ℕ):ℝ)=
      Real.exp (crossoverCutHeight x i)/R
    field_simp [hL.ne', hR.ne']
  have hP (i : A) (u : X) : P i u=H (e i)/(Real.sqrt R:ℂ) := by
    have h := (crossoverRankOnePhysicalCycleNormals_apply b i u).1
    change P i u=(crossoverRankOnePositiveNormal (crossoverRankOnePhysicalMass b) (e i):ℂ) at h
    rw [h, crossoverRankOnePositiveNormal, hMass]
    unfold H crossoverRankOneCutScale μ crossoverRankOneCutMass
    rw [Real.sqrt_div (Real.exp_pos _).le, Real.exp_half, Complex.ofReal_div]
  have hPP : P*Pᴴ=(Matrix.vecMulVec H (fun j ↦ (μ j:ℂ)*(H j)⁻¹)).submatrix e e := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single ((0,0):X)]
    swap
    · intro u _ hu
      exact (hu (Subsingleton.elim _ _)).elim
    swap
    · simp
    simp only [Matrix.conjTranspose_apply, hP, Matrix.submatrix_apply, Matrix.vecMulVec_apply]
    unfold H crossoverRankOneCutScale μ crossoverRankOneCutMass
    have hSqrt : (Real.sqrt R:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hR).ne'
    have hE : (Real.exp (crossoverCutHeight x (e j)/2):ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
    have hStar :
        star ((Real.exp (crossoverCutHeight x (e j)/2):ℂ)/(Real.sqrt R:ℂ)) =
        (Real.exp (crossoverCutHeight x (e j)/2):ℂ)/(Real.sqrt R:ℂ) := by
      change conj ((Real.exp (crossoverCutHeight x (e j)/2):ℂ)/(Real.sqrt R:ℂ)) = _
      rw [← Complex.ofReal_div, Complex.conj_ofReal]
    rw [hStar, Complex.ofReal_div]
    have hSqR : (Real.sqrt R:ℂ)^2=(R:ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hR.le]
    have hSqE : (Real.exp (crossoverCutHeight x (e j)/2):ℂ)^2=
        (Real.exp (crossoverCutHeight x (e j)):ℂ) := by
      rw [← Complex.ofReal_pow, ← Real.exp_nat_mul]
      congr 2
      push_cast
      ring
    rw [← hSqE, ← hSqR]
    field_simp [hSqrt, hE]
  have hSource : S=(crossoverRankOneCutStaircase x 1).submatrix e e := by
    have h := smul_crossoverRankOneModeStaircase_eq_cut x 1
    simpa only [one_smul] using h
  have hCentered : crossoverRankOneCenteredCutStaircase x μ =
      crossoverRankOneCutStaircase x 1-
        Matrix.vecMulVec H (fun j ↦ (μ j:ℂ)*(H j)⁻¹)*crossoverRankOneCutStaircase x 1 := by
    ext i j
    simp only [H, crossoverRankOneCenteredCutStaircase, Matrix.sub_apply, Matrix.vecMulVec_apply,
      Matrix.mul_apply, Finset.mul_sum, mul_assoc]
  rw [Matrix.mul_assoc Z P Pᴴ]
  rw [hSource, hPP, hCentered, Matrix.mul_sub, Matrix.submatrix_sub]
  have hZ : Z=(Matrix.diagonal z).submatrix e e := (Matrix.submatrix_diagonal_equiv _ e).symm
  rw [hZ, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  simp only [Matrix.mul_assoc]
  ext i j
  rfl

end NHBandPoisson
