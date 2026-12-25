module

public import NHBandPoisson.Energy
public import NHBandPoisson.KernelTransferReference

/-! Interior transfer factors built from the local residuals in Appendix D. -/

@[expose] public section

open scoped Matrix

namespace NHBandPoisson

/-- The interior transfer factor from the left and right log increments.
The two edge weights are attached to the outgoing plus and minus choices. -/
noncomputable def kernelInteriorTransfer (q a bPlus bMinus x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let D := neighborhoodRatio x y
  let pL := Real.exp (-x) / D
  let pR := Real.exp y / D
  let c := 3 * q / a * (1 / D) - 1
  let L := Real.exp (-x/2) * (1 + c*pL)
  let R := Real.exp (y/2) * (1 + c*pR)
  let B := Real.exp ((y-x)/2) * (1 + c*(pL+pR))
  !![bPlus*R, bMinus; bPlus*B, bMinus*L]

theorem kernelInteriorTransfer_flat (q : ℝ) :
    kernelInteriorTransfer q (1-q) ((1-q)/3) ((1-q)/3) 0 0 = kernelReferenceTransfer q := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [kernelInteriorTransfer, kernelReferenceTransfer, neighborhoodRatio] <;> ring_nf <;> simp

private theorem hasDerivAt_kernelInteriorDenom_flat :
    HasDerivAt (fun t : ℝ ↦ neighborhoodRatio t t) 0 0 := by
  have hL : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).neg.exp)
  have hR : HasDerivAt Real.exp 1 0 := by
    simpa using Real.hasDerivAt_exp 0
  have h := (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add hL).add hR)
  convert h using 1
  · rfl
  · norm_num

/-- Directional derivatives of the transfer entries at flat masses. -/
theorem hasDerivAt_kernelInteriorTransfer_flat (q : ℝ) (i j : Fin 2) :
    HasDerivAt (fun t : ℝ ↦ kernelInteriorTransfer q (1-q) ((1-q)/3) ((1-q)/3) t t i j)
      (kernelReferenceDerivative q i j) 0 := by
  let a := 1-q
  let b := (1-q)/3
  let D (t : ℝ) := neighborhoodRatio t t
  let pL (t : ℝ) := Real.exp (-t) / D t
  let pR (t : ℝ) := Real.exp t / D t
  let c (t : ℝ) := 3*q/a * (1/D t) - 1
  have hd₀ : D 0 = 3 := by norm_num [D, neighborhoodRatio]
  have hD : HasDerivAt D 0 0 := hasDerivAt_kernelInteriorDenom_flat
  have hDn : D 0 ≠ 0 := by rw [hd₀]; norm_num
  have hL : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).neg.exp)
  have hR : HasDerivAt Real.exp 1 0 := by simpa using Real.hasDerivAt_exp 0
  have hpL : HasDerivAt pL (-(1/3)) 0 := by
    convert hL.div hD hDn using 1
    norm_num [hd₀]
  have hpR : HasDerivAt pR (1/3) 0 := by
    convert hR.div hD hDn using 1
    norm_num [hd₀]
  have hc : HasDerivAt c 0 0 := by
    have h := (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).div hD hDn).const_mul (3*q/a)).sub_const 1
    simpa [c, hd₀] using h
  have hEl : HasDerivAt (fun t : ℝ ↦ Real.exp (-t/2)) (-(1/2)) 0 := by
    convert ((((hasDerivAt_id (0 : ℝ)).neg).div_const 2).exp) using 1
    · funext t
      rfl
    · change -(1/2 : ℝ) = Real.exp (-(0 : ℝ)/2) * (-1/2)
      norm_num
  have hEr : HasDerivAt (fun t : ℝ ↦ Real.exp (t/2)) (1/2) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).div_const 2).exp)
  have hLeft : HasDerivAt (fun t : ℝ ↦ Real.exp (-t/2) * (1+c t*pL t)) (-(q/a/2)) 0 := by
    convert hEl.mul ((hc.mul hpL).const_add 1) using 1
    norm_num [pL, c, hd₀]
    ring
  have hRight : HasDerivAt (fun t : ℝ ↦ Real.exp (t/2) * (1+c t*pR t)) (q/a/2) 0 := by
    convert hEr.mul ((hc.mul hpR).const_add 1) using 1
    norm_num [pR, c, hd₀]
    ring
  have hBoth : HasDerivAt (fun t : ℝ ↦ Real.exp ((t-t)/2) * (1+c t*(pL t+pR t))) 0 0 := by
    have h := (hc.mul (hpL.add hpR)).const_add 1
    simpa using h
  fin_cases i <;> fin_cases j
  · exact hRight.const_mul b
  · exact hasDerivAt_const _ _
  · change HasDerivAt (fun t : ℝ ↦ b * (Real.exp ((t-t)/2) * (1+c t*(pL t+pR t)))) 0 0
    simpa only [mul_zero] using hBoth.const_mul b
  · change HasDerivAt (fun t : ℝ ↦ b * (Real.exp (-t/2) * (1+c t*pL t))) (-b*(q/a/2)) 0
    rw [neg_mul, ← mul_neg]
    exact hLeft.const_mul b

end NHBandPoisson
