module

public import NHBandPoisson.KernelInteriorTransfer

/-! The interior transfer derivative away from flat masses. -/

@[expose] public section

open scoped Matrix

namespace NHBandPoisson

/-- Directional derivative when both adjacent increments are shifted by
the same scalar. -/
noncomputable def kernelInteriorDirectional (q a bPlus bMinus x y : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  let EL := Real.exp (-x)
  let ER := Real.exp y
  let D := neighborhoodRatio x y
  let Dp := ER - EL
  let pL := EL/D
  let pR := ER/D
  let pLp := ((-EL)*D - EL*Dp)/D^2
  let pRp := (ER*D - ER*Dp)/D^2
  let c := 3*q/a*(1/D)-1
  let cp := 3*q/a*(-Dp/D^2)
  let Lp := (Real.exp (-x/2)*(-(1/2))) * (1+c*pL) +
    Real.exp (-x/2) * (cp*pL + c*pLp)
  let Rp := (Real.exp (y/2)*(1/2)) * (1+c*pR) +
    Real.exp (y/2) * (cp*pR + c*pRp)
  let Bp := Real.exp ((y-x)/2) * (cp*(pL+pR) + c*(pLp+pRp))
  !![bPlus*Rp, 0; bPlus*Bp, bMinus*Lp]

theorem hasDerivAt_kernelInteriorTransfer (q a bPlus bMinus x y : ℝ) (i j : Fin 2) :
    HasDerivAt (fun t : ℝ ↦ kernelInteriorTransfer q a bPlus bMinus (x+t) (y+t) i j)
      (kernelInteriorDirectional q a bPlus bMinus x y i j) 0 := by
  let l (t : ℝ) := Real.exp (-(x+t))
  let r (t : ℝ) := Real.exp (y+t)
  let D (t : ℝ) := neighborhoodRatio (x+t) (y+t)
  let d := neighborhoodRatio x y
  let E := Real.exp (-x)
  let F := Real.exp y
  let dp := F - E
  let pL (t : ℝ) := l t / D t
  let pR (t : ℝ) := r t / D t
  let pLp := ((-E)*d - E*dp)/d^2
  let pRp := (F*d - F*dp)/d^2
  let c (t : ℝ) := 3*q/a*(1/D t)-1
  let cp := 3*q/a*(-dp/d^2)
  have hD0 : D 0 = d := by simp [D,d]
  have hL0 : l 0 = E := by simp [l,E]
  have hR0 : r 0 = F := by simp [r,F]
  have hd : d ≠ 0 := (neighborhoodRatio_pos x y).ne'
  have hDne : D 0 ≠ 0 := hD0.symm ▸ hd
  have hx : HasDerivAt (fun t : ℝ ↦ x+t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add x
  have hy : HasDerivAt (fun t : ℝ ↦ y+t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add y
  have hl : HasDerivAt l (-E) 0 := by
    convert hx.neg.exp using 1
    change -E = Real.exp (-(x+0))*(-1)
    simp [E]
  have hr : HasDerivAt r F 0 := by
    convert hy.exp using 1
    simp [F]
  have hD : HasDerivAt D dp 0 := by
    have h := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add hl).add hr
    convert h using 1
    · rfl
    · dsimp only [dp]
      ring
  have hPL : HasDerivAt pL pLp 0 := by
    convert hl.div hD hDne using 1
    rw [hD0,hL0]
  have hPR : HasDerivAt pR pRp 0 := by
    convert hr.div hD hDne using 1
    rw [hD0,hR0]
  have hc : HasDerivAt c cp 0 := by
    have h := (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).div hD hDne).const_mul (3*q/a)).sub_const 1
    convert h using 1
    rw [hD0]
    unfold cp
    ring
  have hExpL : HasDerivAt (fun t : ℝ ↦ Real.exp (-(x+t)/2))
      (Real.exp (-x/2)*(-(1/2))) 0 := by
    convert ((hx.neg).div_const 2).exp using 1
    change Real.exp (-x/2)*(-(1/2)) = Real.exp (-(x+0)/2)*(-1/2)
    rw [add_zero]
    ring
  have hExpR : HasDerivAt (fun t : ℝ ↦ Real.exp ((y+t)/2))
      (Real.exp (y/2)*(1/2)) 0 := by
    convert (hy.div_const 2).exp using 1
    change Real.exp (y/2)*(1/2) = Real.exp ((y+0)/2)*(1/2)
    rw [add_zero]
  have hExpB : HasDerivAt (fun t : ℝ ↦ Real.exp (((y+t)-(x+t))/2)) 0 0 := by
    have he : (fun t : ℝ ↦ Real.exp (((y+t)-(x+t))/2)) = fun _ ↦ Real.exp ((y-x)/2) := by
      funext t
      congr 1
      ring
    rw [he]
    exact hasDerivAt_const _ _
  have hLC := hExpL.fun_mul ((hc.fun_mul hPL).const_add 1)
  have hRC := hExpR.fun_mul ((hc.fun_mul hPR).const_add 1)
  have hBC := hExpB.fun_mul ((hc.fun_mul (hPL.fun_add hPR)).const_add 1)
  let c₀ := 3*q/a*(1/d)-1
  have hc₀ : c 0 = c₀ := by dsimp only [c,c₀]; rw [hD0]
  have hpL₀ : pL 0 = E/d := by dsimp only [pL]; rw [hL0,hD0]
  have hpR₀ : pR 0 = F/d := by dsimp only [pR]; rw [hR0,hD0]
  fin_cases i <;> fin_cases j
  · change HasDerivAt (fun t : ℝ ↦ bPlus * (Real.exp ((y+t)/2) * (1+c t*pR t)))
      (bPlus * (Real.exp (y/2)*(1/2)*(1+c₀*(F/d)) + Real.exp (y/2)*(cp*(F/d)+c₀*pRp))) 0
    simpa only [add_zero, hc₀, hpR₀] using hRC.const_mul bPlus
  · exact hasDerivAt_const _ _
  · change HasDerivAt (fun t : ℝ ↦ bPlus *
      (Real.exp (((y+t)-(x+t))/2) * (1+c t*(pL t+pR t))))
      (bPlus * (Real.exp ((y-x)/2)*(cp*(E/d+F/d)+c₀*(pLp+pRp)))) 0
    simpa only [add_zero, zero_add, zero_mul, hc₀, hpL₀, hpR₀] using hBC.const_mul bPlus
  · change HasDerivAt (fun t : ℝ ↦ bMinus * (Real.exp (-(x+t)/2) * (1+c t*pL t)))
      (bMinus * (Real.exp (-x/2)*(-(1/2))*(1+c₀*(E/d)) + Real.exp (-x/2)*(cp*(E/d)+c₀*pLp))) 0
    simpa only [add_zero, hc₀, hpL₀] using hLC.const_mul bMinus

theorem kernelInteriorDirectional_flat (q : ℝ) :
    kernelInteriorDirectional q (1-q) ((1-q)/3) ((1-q)/3) 0 0 =
      kernelReferenceDerivative q := by
  ext i j
  have h := hasDerivAt_kernelInteriorTransfer q (1-q) ((1-q)/3) ((1-q)/3) 0 0 i j
  simp only [zero_add] at h
  exact h.unique (hasDerivAt_kernelInteriorTransfer_flat q i j)

end NHBandPoisson
