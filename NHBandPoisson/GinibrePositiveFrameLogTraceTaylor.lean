module

public import NHBandPoisson.BlockEntropySecondOrder
public import NHBandPoisson.GinibreFrameTangentEnergy
public import Mathlib.Analysis.Matrix.Spectrum

/-! The positive-frame logarithm and inverse trace have a uniform cubic remainder. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

theorem abs_ginibrePositiveScalarAction_sub_quadratic {q x : ℝ}
    (hq : 0≤q) (hq' : q≤1) (hx : |x|≤1/2) :
    |Real.log (1+x)+q*((1+x)⁻¹-1)-((1-q)*x+(q-1/2)*x^2)| ≤ 4*|x|^3 := by
  have hL := abs_log_one_add_sub_quadratic_le hx
  have hx' : -(1/2:ℝ)≤x := (abs_le.mp hx).1
  have hp : 0<1+x := by linarith
  have hv : (1+x)⁻¹-1+x-x^2=-x^3/(1+x) := by
    field_simp [hp.ne']
    ring
  have hV : |(1+x)⁻¹-1+x-x^2|≤2*|x|^3 := by
    rw [hv,abs_div,abs_neg,abs_pow,abs_of_pos hp]
    apply (div_le_iff₀ hp).mpr
    calc
      _ ≤ (2*(1+x))*|x|^3 := le_mul_of_one_le_left (by positivity) (by linarith)
      _ = _ := by ring
  have hE :
      Real.log (1+x)+q*((1+x)⁻¹-1)-((1-q)*x+(q-1/2)*x^2) =
        (Real.log (1+x)-(x-x^2/2))+q*((1+x)⁻¹-1+x-x^2) := by ring
  rw [hE]
  calc
    _ ≤ |Real.log (1+x)-(x-x^2/2)|+|q*((1+x)⁻¹-1+x-x^2)| := abs_add_le _ _
    _ ≤ 2*|x|^3+q*(2*|x|^3) := by
      rw [abs_mul,abs_of_nonneg hq]
      exact add_le_add hL (mul_le_mul_of_nonneg_left hV hq)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hq' (show 0≤2*|x|^3 by positivity)]

theorem abs_ginibrePositiveScalarAction_sub_cubic {q x : ℝ}
    (hq : 0≤q) (hq' : q≤1) (hx : |x|≤1/2) :
    |Real.log (1+x)+q*((1+x)⁻¹-1)-((1-q)*x+(q-1/2)*x^2+(1/3-q)*x^3)| ≤ 4*|x|^4 := by
  have hSmall : |(-x : ℝ)| < 1 := by
    rw [abs_neg]
    exact hx.trans_lt (by norm_num)
  have hL₀ := Real.abs_log_sub_add_sum_range_le hSmall 3
  have hSum :
      (∑ i ∈ Finset.range 3, (-x)^(i+1)/(i+1:ℝ)) + Real.log (1 - -x) =
        Real.log (1+x)-(x-x^2/2+x^3/3) := by
    rw [sub_neg_eq_add]
    norm_num [Finset.sum_range_succ]
    ring
  rw [hSum, abs_neg] at hL₀
  have hL : |Real.log (1+x)-(x-x^2/2+x^3/3)| ≤ 2*|x|^4 := by
    refine hL₀.trans ((div_le_iff₀ (by linarith)).mpr ?_)
    calc
      _ ≤ (2*(1-|x|))*|x|^4 := le_mul_of_one_le_left (by positivity) (by linarith)
      _ = _ := by ring
  have hx' : -(1/2:ℝ)≤x := (abs_le.mp hx).1
  have hp : 0<1+x := by linarith
  have hv : (1+x)⁻¹-1+x-x^2+x^3=x^4/(1+x) := by
    field_simp [hp.ne']
    ring
  have hV : |(1+x)⁻¹-1+x-x^2+x^3|≤2*|x|^4 := by
    rw [hv,abs_div,abs_pow,abs_of_pos hp]
    apply (div_le_iff₀ hp).mpr
    calc
      _ ≤ (2*(1+x))*|x|^4 := le_mul_of_one_le_left (by positivity) (by linarith)
      _ = _ := by ring
  have hE :
      Real.log (1+x)+q*((1+x)⁻¹-1)-((1-q)*x+(q-1/2)*x^2+(1/3-q)*x^3) =
        (Real.log (1+x)-(x-x^2/2+x^3/3))+q*((1+x)⁻¹-1+x-x^2+x^3) := by ring
  rw [hE]
  calc
    _ ≤ |Real.log (1+x)-(x-x^2/2+x^3/3)|+|q*((1+x)⁻¹-1+x-x^2+x^3)| := abs_add_le _ _
    _ ≤ 2*|x|^4+q*(2*|x|^4) := by
      rw [abs_mul,abs_of_nonneg hq]
      exact add_le_add hL (mul_le_mul_of_nonneg_left hV hq)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hq' (show 0≤2*|x|^4 by positivity)]

variable {k : ℕ}
local notation "I" => Fin k
local notation "M" => Matrix I I ℂ

private theorem ginibrePositiveLogTrace_spectral (H : M) (hH : H.IsHermitian)
    (hs : ∀ i, |hH.eigenvalues i|≤1/2) :
    let x := hH.eigenvalues
    Real.log ((1:M)+H).det.re = (∑ i, Real.log (1+x i)) ∧
    (((1:M)+H)⁻¹-1).trace.re = (∑ i, ((1+x i)⁻¹-1)) ∧
    H.trace.re = (∑ i, x i) ∧ (H*H).trace.re = (∑ i, x i^2) ∧
    (H*H*H).trace.re = (∑ i, x i^3) := by
  classical
  let x := hH.eigenvalues
  let U := hH.eigenvectorUnitary
  let Q (v : I → ℝ) := U.val*Matrix.diagonal (fun i ↦ Complex.ofReal (v i))*U.valᴴ
  have hQ : Q x=H := by
    exact hH.spectral_theorem.symm
  have hProd (a b : I → ℝ) : Q a*Q b=Q (fun i ↦ a i*b i) := by
    unfold Q
    calc
      _ = U.val*Matrix.diagonal (fun i ↦ Complex.ofReal (a i))*(U.valᴴ*U.val)*
          Matrix.diagonal (fun i ↦ Complex.ofReal (b i))*U.valᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [complexUnitary_conjTranspose_mul U,Matrix.mul_one,
          Matrix.mul_assoc U.val (Matrix.diagonal _),Matrix.diagonal_mul_diagonal]
        simp only [Complex.ofReal_mul]
  have hAdd (a b : I → ℝ) : Q (fun i ↦ a i+b i)=Q a+Q b := by
    unfold Q
    simp only [Complex.ofReal_add]
    rw [← Matrix.diagonal_add,Matrix.mul_add,Matrix.add_mul]
  have hOne : Q (fun _ ↦ 1)=1 := by
    unfold Q
    simp only [Complex.ofReal_one,Matrix.diagonal_one,Matrix.mul_one,complexUnitary_mul_conjTranspose U]
  have hTrace (v : I → ℝ) : (Q v).trace.re=∑ i, v i := by
    unfold Q
    rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,complexUnitary_conjTranspose_mul U,Matrix.one_mul,
      Matrix.trace_diagonal,← Complex.ofReal_sum,Complex.ofReal_re]
  have hDet (v : I → ℝ) : (Q v).det.re=∏ i, v i := by
    have hU := congrArg Matrix.det (complexUnitary_conjTranspose_mul U)
    rw [Matrix.det_mul,Matrix.det_one] at hU
    unfold Q
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,
      show U.val.det * (∏ i, Complex.ofReal (v i)) * U.valᴴ.det =
        (U.valᴴ.det * U.val.det)*(∏ i, Complex.ofReal (v i)) by ring,
      hU,one_mul,← Complex.ofReal_prod,Complex.ofReal_re]
  have hp (i : I) : 0<1+x i := by
    have h := (abs_le.mp (hs i)).1
    change -(1/2:ℝ)≤x i at h
    linarith
  have hA : (1:M)+H=Q (fun i ↦ 1+x i) := by rw [hAdd,hOne,hQ]
  have hInv : ((1:M)+H)⁻¹=Q (fun i ↦ (1+x i)⁻¹) := by
    apply Matrix.inv_eq_left_inv
    rw [hA,hProd]
    simp only [inv_mul_cancel₀ (hp _).ne',hOne]
  have hLog : Real.log ((1:M)+H).det.re=∑ i, Real.log (1+x i) := by
    rw [hA,hDet,Real.log_prod (fun i _ ↦ (hp i).ne')]
  have hTrInv : (((1:M)+H)⁻¹-1).trace.re=∑ i, ((1+x i)⁻¹-1) := by
    rw [hInv,Matrix.trace_sub,Complex.sub_re,hTrace,← hOne,hTrace,Finset.sum_sub_distrib]
  have hTrH : H.trace.re=∑ i, x i := hQ ▸ hTrace x
  have hTrSq : (H*H).trace.re=∑ i, x i^2 := by
    rw [← hQ,hProd,hTrace]
    simp [pow_two]
  have hTrCube : (H*H*H).trace.re=∑ i, x i^3 := by
    rw [← hQ, hProd, hProd, hTrace]
    simp [pow_succ]
  exact ⟨hLog,hTrInv,hTrH,hTrSq,hTrCube⟩

theorem abs_ginibrePositiveLogTrace_sub_quadratic (H : M) (hH : H.IsHermitian)
    {q : ℝ} (hq : 0≤q) (hq' : q≤1)
    (hs : ∀ i, |hH.eigenvalues i|≤1/2) :
    |Real.log ((1:M)+H).det.re + q*(((1:M)+H)⁻¹-1).trace.re -
        ((1-q)*H.trace.re + (q-1/2)*(H*H).trace.re)| ≤
      4*∑ i, |hH.eigenvalues i|^3 := by
  obtain ⟨hLog,hTrInv,hTrH,hTrSq,_⟩ := ginibrePositiveLogTrace_spectral H hH hs
  rw [hLog,hTrInv,hTrH,hTrSq]
  simp only [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact Finset.sum_le_sum fun i _ ↦ abs_ginibrePositiveScalarAction_sub_quadratic hq hq' (hs i)

theorem abs_ginibrePositiveLogTrace_sub_cubic (H : M) (hH : H.IsHermitian)
    {q : ℝ} (hq : 0≤q) (hq' : q≤1)
    (hs : ∀ i, |hH.eigenvalues i|≤1/2) :
    |Real.log ((1:M)+H).det.re + q*(((1:M)+H)⁻¹-1).trace.re -
        ((1-q)*H.trace.re + (q-1/2)*(H*H).trace.re + (1/3-q)*(H*H*H).trace.re)| ≤
      4*∑ i, |hH.eigenvalues i|^4 := by
  obtain ⟨hLog,hTrInv,hTrH,hTrSq,hTrCube⟩ := ginibrePositiveLogTrace_spectral H hH hs
  rw [hLog,hTrInv,hTrH,hTrSq,hTrCube]
  simp only [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact Finset.sum_le_sum fun i _ ↦ abs_ginibrePositiveScalarAction_sub_cubic hq hq' (hs i)

end NHBandPoisson
