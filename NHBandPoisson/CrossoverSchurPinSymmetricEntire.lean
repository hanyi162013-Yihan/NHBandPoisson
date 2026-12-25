module

public import NHBandPoisson.CrossoverSchurPinFlatEntire
public import Mathlib.Analysis.Calculus.Deriv.Star

/-! Symmetric averaging cancels the linear response of a squared
modulus even at nonzero base source. -/

@[expose] public noncomputable section

open Complex
open scoped ComplexConjugate

namespace NHBandPoisson

theorem abs_symmetric_normSq_sub_le_of_entire_gaussian_growth (f : ℂ → ℂ) (hd : Differentiable ℂ f)
    {M d : ℝ} (hM : 0<M) (hD : 0≤d) (hb : ∀ z, ‖f z‖^2 ≤ M*Real.exp (d*‖z‖^2)) :
    |(‖f 1‖^2+‖f (-1)‖^2)/2-‖f 0‖^2| ≤ M*(2*(Real.exp (1/2)+1)*d*Real.exp d) := by
  let g (z : ℂ) := f z*conj (f (conj z))
  have hg : Differentiable ℂ g := hd.mul (fun z ↦ differentiableAt_conj_conj_iff.mpr (hd (conj z)))
  have hG (z : ℂ) : ‖g z‖ ≤ M*Real.exp (d*‖z‖^2) := by
    change ‖f z*conj (f (conj z))‖ ≤ _
    rw [norm_mul,Complex.norm_conj]
    have h₁ := hb z
    have h₂ := hb (conj z)
    rw [Complex.norm_conj] at h₂
    nlinarith only [sq_nonneg (‖f z‖-‖f (conj z)‖),h₁,h₂]
  let H (z : ℂ) := (g z+g (-z))/2/(M:ℂ)
  have hH : Differentiable ℂ H := ((hg.add (hg.comp differentiable_neg)).div_const _).div_const _
  have he (z : ℂ) : H (-z)=H z := by simp only [H,neg_neg,add_comm]
  have hh (z : ℂ) : ‖H z‖ ≤ Real.exp (‖z‖^2*(2*d)/2) := by
    change ‖(g z+g (-z))/2/(M:ℂ)‖ ≤ _
    rw [norm_div,norm_div,Complex.norm_real,Real.norm_of_nonneg hM.le,Complex.norm_ofNat,div_le_iff₀ hM]
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    apply (norm_add_le _ _).trans
    have hn := hG (-z)
    rw [norm_neg] at hn
    have h := add_le_add (hG z) hn
    refine h.trans_eq ?_
    rw [show ‖z‖^2*(2*d)/2=d*‖z‖^2 by ring]
    ring
  have h := norm_sub_le_of_flat_entire_gaussian_growth H hH (hasDerivAt_zero_of_even_entire H hH he) (by positivity) hh
  have hgr (r : ℝ) : g (r:ℂ)=((‖f (r:ℂ)‖^2:ℝ):ℂ) := by
    simp only [g,Complex.conj_ofReal,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have h₁ : H 1-H 0 = (((((‖f 1‖^2+‖f (-1)‖^2)/2-‖f 0‖^2)/M):ℝ):ℂ) := by
    have h0 := hgr 0
    have h1 := hgr 1
    have hn := hgr (-1)
    push_cast at h0 h1 hn ⊢
    simp only [H,neg_zero,h0,h1,hn]
    ring
  rw [h₁,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos hM,div_le_iff₀ hM] at h
  have hx : Real.exp ((2*d+1)/2)=Real.exp (1/2)*Real.exp d := by rw [← Real.exp_add]; congr 1; ring
  rw [hx] at h
  apply h.trans
  have hE := Real.one_le_exp hD
  have h' := mul_le_mul_of_nonneg_left hE (mul_nonneg hM.le (mul_nonneg (by norm_num : (0:ℝ)≤2) hD))
  nlinarith only [h']


theorem norm_symmetric_sub_le_of_entire_gaussian_growth (f : ℂ → ℂ) (hd : Differentiable ℂ f)
    {M d : ℝ} (hM : 0<M) (hD : 0≤d) (hb : ∀ z, ‖f z‖^2 ≤ M*Real.exp (d*‖z‖^2)) :
    ‖(f 1+f (-1))/2-f 0‖ ≤ Real.sqrt M*((Real.exp (1/2)+1)*d*Real.exp d) := by
  let S := Real.sqrt M
  have hS : 0<S := Real.sqrt_pos.mpr hM
  have hSS : S^2=M := Real.sq_sqrt hM.le
  have hG (z : ℂ) : ‖f z‖ ≤ S*Real.exp (‖z‖^2*d/2) := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hS.le (Real.exp_nonneg _))).mp
    rw [mul_pow,hSS,← Real.exp_nat_mul,Nat.cast_ofNat,show (2:ℝ)*(‖z‖^2*d/2)=d*‖z‖^2 by ring]
    exact hb z
  let H (z : ℂ) := (f z + f (-z))/2/(S:ℂ)
  have hH : Differentiable ℂ H := ((hd.add (hd.comp differentiable_neg)).div_const _).div_const _
  have he (z : ℂ) : H (-z)=H z := by simp only [H,neg_neg,add_comm]
  have hh (z : ℂ) : ‖H z‖ ≤ Real.exp (‖z‖^2*d/2) := by
    change ‖(f z+f (-z))/2/(S:ℂ)‖ ≤ _
    rw [norm_div,norm_div,Complex.norm_real,Real.norm_of_nonneg hS.le,Complex.norm_ofNat,div_le_iff₀ hS,
      div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    apply (norm_add_le _ _).trans
    have hn := hG (-z)
    rw [norm_neg] at hn
    exact (add_le_add (hG z) hn).trans_eq (by ring)
  have h := norm_sub_le_of_flat_entire_gaussian_growth H hH (hasDerivAt_zero_of_even_entire H hH he) hD hh
  have hid : H 1-H 0=((f 1+f (-1))/2-f 0)/(S:ℂ) := by dsimp only [H]; rw [neg_zero]; ring
  rw [hid,norm_div,Complex.norm_real,Real.norm_of_nonneg hS.le,div_le_iff₀ hS] at h
  have heq : Real.exp ((d+1)/2)=Real.exp (1/2)*Real.exp (d/2) := by rw [← Real.exp_add]; congr 1; ring
  have h₁ := Real.exp_le_exp.mpr (by linarith : d/2≤d)
  have h₂ := Real.one_le_exp hD
  rw [heq] at h
  apply h.trans
  change _ ≤ S*_
  have hh₁ := mul_le_mul_of_nonneg_left h₁ (mul_nonneg (mul_nonneg hS.le hD) (Real.exp_nonneg (1/2)))
  have hh₂ := mul_le_mul_of_nonneg_left h₂ (mul_nonneg hS.le hD)
  nlinarith only [hh₁,hh₂]

end NHBandPoisson
