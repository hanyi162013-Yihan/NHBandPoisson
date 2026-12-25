module

public import NHBandPoisson.GinibreCountingAndreief
public import NHBandPoisson.GinibreWeylFrequencySorting
public import NHBandPoisson.GinibreUnitarySpectralHeat

/-! The spectral series times the circular Vandermonde is a determinant
of one-dimensional shifted Gaussian Fourier moments. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Classical

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "A" => AddCircle (2*Real.pi)
local notation "W" => GinibreWeylMode k
local notation "c" => ginibreWeylFrequencyCenter k
local notation "χ" => (@fourier (2*Real.pi))

def ginibreWeylHeatLatticeWeight (t : ℝ) (k : ℕ) (z : ℤ) : ℝ :=
  Real.exp (-t*((z:ℝ)-ginibreWeylFrequencyCenter k)^2/2)

def ginibreWeylHeatMomentMatrix (t : ℝ) (x : F → A) : Matrix F F ℂ :=
  Matrix.of fun i j ↦ ∑' z : ℤ, ((z:ℂ)-(c:ℂ))^i.val *
    (ginibreWeylHeatLatticeWeight t k z : ℂ) * χ z (x j)

private theorem summable_norm_ginibreHeatMoment (t : ℝ) (ht : 0<t)
    (i : ℕ) (x : A) :
    Summable fun z : ℤ ↦ ‖((z:ℂ)-(c:ℂ))^i *
      ((ginibreWeylHeatLatticeWeight t k z : ℝ):ℂ) * χ z x‖ := by
  have hS := (summable_ginibreShiftedGaussian_mul_pow i c t ht).mul_left ((1+|c|)^i)
  apply hS.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
  intro z
  have hc : (z:ℂ)-(c:ℂ) = (((z:ℝ)-c:ℝ):ℂ) := by push_cast; rfl
  have hχ : ‖χ z x‖=1 := by
    rw [fourier_apply]
    exact Circle.norm_coe _
  rw [hc,norm_mul,norm_mul,norm_pow,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (show 0 ≤ ginibreWeylHeatLatticeWeight t k z from Real.exp_nonneg _),hχ,mul_one,Real.norm_eq_abs]
  change |(z:ℝ)-c|^i * ginibreWeylHeatLatticeWeight t k z ≤
    (1+|c|)^i * ((1+|(z:ℝ)|)^i * ginibreWeylHeatLatticeWeight t k z)
  rw [← mul_assoc,← mul_pow]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
  apply pow_le_pow_left₀ (abs_nonneg _)
  calc
    _ ≤ |(z:ℝ)|+|c| := abs_sub _ _
    _ ≤ _ := by nlinarith [mul_nonneg (abs_nonneg c) (abs_nonneg (z:ℝ))]

private theorem ginibreWeylHeatEnergy_factorization (t : ℝ) (a : W) :
    Real.exp (-t*ginibreWeylModeEnergy a) =
      Real.exp (t*ginibreWeylZeroEnergy k/2) * (∏ i : F, ginibreWeylHeatLatticeWeight t k (a.val i)) := by
  let Q (i : F) : ℝ := ((a.val i:ℝ)-c)^2
  change _ = _ * (∏ i : F, Real.exp (-t*Q i/2))
  rw [← Real.exp_sum,← Real.exp_add]
  congr 1
  change -t*(((∑ i : F,Q i)-ginibreWeylZeroEnergy k)/2) =
    t*ginibreWeylZeroEnergy k/2+(∑ i : F, -t*Q i/2)
  rw [← Finset.sum_div,← Finset.mul_sum]
  ring

theorem ginibreUnitarySpectralHeat_mul_vandermonde (t : ℝ) (ht : 0<t) (x : F → A) :
    ((∏ i : F, (i.val.factorial : ℂ)) * (Matrix.vandermonde fun i ↦
      (AddCircle.toCircle (x i):ℂ)).det) *
      ginibreUnitarySpectralHeat k t (ginibreAngleDiagonalUnitary x) =
      (Real.exp (t*ginibreWeylZeroEnergy k/2) : ℂ) * (ginibreWeylHeatMomentMatrix t x).det := by
  let p (i : F) (z : ℤ) : ℂ := ((z:ℂ)-(c:ℂ))^i.val
  let w (z : ℤ) : ℂ := (ginibreWeylHeatLatticeWeight t k z:ℝ)
  let q (i : F) (z : ℤ) : ℂ := w z*χ z (x i)
  let B (a : F → ℤ) := (Matrix.of fun i j ↦ p j (a i)).det *
    (Matrix.of fun i j ↦ q j (a i)).det
  have hFG (i j : F) : Summable (fun z : ℤ ↦ ‖p i z*q j z‖) := by
    simpa only [p,q,mul_assoc,w] using summable_norm_ginibreHeatMoment (k:=k) t ht i.val (x j)
  obtain ⟨hAbs,hAnd⟩ := ginibreCountingAndreief p q hFG
  change (∑' a : F → ℤ, B a) = _ at hAnd
  have hM : (Matrix.of fun i j ↦ ∑' z, p i z*q j z) = ginibreWeylHeatMomentMatrix t x := by
    ext i j
    change (∑' z : ℤ, p i z*q j z)= _
    simp only [ginibreWeylHeatMomentMatrix,Matrix.of_apply,p,q,w,mul_assoc]
  rw [hM] at hAnd
  have hperm (a : F → ℤ) (σ : Equiv.Perm F) : B (a ∘ σ)=B a := by
    have h1 : (Matrix.of fun i j ↦ p j ((a ∘ σ) i)).det =
        ((↑(Equiv.Perm.sign σ) : ℤ) : ℂ) * (Matrix.of fun i j ↦ p j (a i)).det :=
      Matrix.det_permute σ (Matrix.of fun (i j : F) ↦ p j (a i))
    have h2 : (Matrix.of fun i j ↦ q j ((a ∘ σ) i)).det =
        ((↑(Equiv.Perm.sign σ) : ℤ) : ℂ) * (Matrix.of fun i j ↦ q j (a i)).det :=
      Matrix.det_permute σ (Matrix.of fun (i j : F) ↦ q j (a i))
    unfold B
    rw [h1,h2]
    rcases Int.isUnit_eq_one_or (Equiv.Perm.sign σ).isUnit with h|h <;> simp [h]
  have hp (a : F → ℤ) : (Matrix.of fun i j ↦ p j (a i)).det =
      (Matrix.vandermonde fun i : F ↦ (a i : ℂ)).det :=
    Matrix.det_vandermonde_sub _ _
  have hzero (a : F → ℤ) (ha : ¬Function.Injective a) : B a=0 := by
    unfold B
    rw [hp]
    have h : (Matrix.vandermonde fun i : F ↦ (a i:ℂ)).det=0 := by
      by_contra hd
      apply ha
      intro i j he
      exact (Matrix.det_vandermonde_ne_zero_iff.mp hd)
        (congrArg (fun z : ℤ ↦ (z:ℂ)) he)
    rw [h,zero_mul]
  have hSort := tsum_ginibreIntegerTuple_eq_factorial_mul_sorted B hAbs.of_norm hperm hzero
  have hfac : (k.factorial:ℂ)≠0 := by exact_mod_cast k.factorial_ne_zero
  rw [hAnd] at hSort
  have hDet : (∑' a : W, B a.val) = (ginibreWeylHeatMomentMatrix t x).det :=
    (mul_left_cancel₀ hfac hSort).symm
  let D := (Matrix.vandermonde fun i : F ↦ (AddCircle.toCircle (x i):ℂ)).det
  let N := ∏ i : F, (i.val.factorial : ℂ)
  let E := (Real.exp (t*ginibreWeylZeroEnergy k/2) : ℂ)
  have hterm (a : W) : (N*D) *
      (ginibreWeylHeatCoefficient t a * ginibreWeylModeCharacter a (ginibreAngleDiagonalUnitary x)) =
        E*B a.val := by
    have hG : (Matrix.of fun i j ↦ q j (a.val i)).det =
        ((∏ i : F, w (a.val i))*ginibreWeylAlternant a.val x) := by
      rw [show (Matrix.of fun i j ↦ q j (a.val i)) =
        Matrix.of (fun i j : F ↦ w (a.val i)*(Matrix.of fun u v : F ↦ χ (a.val u) (x v)) i j) by rfl,
        Matrix.det_mul_column]
      congr 1
      exact (Matrix.det_transpose (Matrix.of fun i j : F ↦ χ (a.val i) (x j))).symm
    have hDim : (ginibreWeylModeDimension a:ℂ)*N =
        (Matrix.vandermonde fun i : F ↦ (a.val i:ℂ)).det := by
      have hN : N≠0 := Finset.prod_ne_zero_iff.mpr (fun i _ ↦ by exact_mod_cast i.val.factorial_ne_zero)
      unfold ginibreWeylModeDimension
      push_cast
      change _ / N * N = _
      rw [div_mul_cancel₀ _ hN,Matrix.det_vandermonde]
    have hW : (Real.exp (-t*ginibreWeylModeEnergy a):ℂ) = E*(∏ i : F, w (a.val i)) := by
      rw [ginibreWeylHeatEnergy_factorization]
      simp only [E,w,Complex.ofReal_mul,Complex.ofReal_prod]
    unfold B
    rw [hp,hG,← hDim,ginibreWeylAlternant_eq_modeCharacter_mul_denominator]
    change (N*D) * (ginibreWeylHeatCoefficient t a * _) = _
    rw [ginibreWeylHeatCoefficient,Complex.ofReal_mul,hW]
    dsimp only [D]
    ac_rfl
  change (N*D) * ginibreUnitarySpectralHeat k t (ginibreAngleDiagonalUnitary x) =
    E * (ginibreWeylHeatMomentMatrix t x).det
  rw [ginibreUnitarySpectralHeat_apply _ ht, ← tsum_mul_left, ← hDet, ← tsum_mul_left]
  exact tsum_congr hterm

end NHBandPoisson
