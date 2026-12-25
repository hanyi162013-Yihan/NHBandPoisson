module

public import NHBandPoisson.CrossoverSourcePositiveDefectLocalAction
public import NHBandPoisson.CrossoverSourcePositiveTaperedCrossSum

/-! Blending the retained expansion and the rough off-chart action
keeps the full scalar action away from the collar and strict energy on
the whole ring. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {I J : Type*} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J]
local notation "M" => Matrix I I ℂ
local notation "G" => frameMassGram
local notation "g" => frameMassIncrement
local notation "S" => frameMassThreePointAverage
local notation "X" => crossoverSourcePositiveSiteCost
local notation "c" => schurScalarCoercivityConstant
local notation "K" => (48*(Fintype.card I:ℝ))

set_option maxHeartbeats 9000000 in
theorem crossoverSourcePositive_tapered_action_le
    (e : Equiv.Perm J) (H : J → Mˣ) (a : ℂ) (C : M) (hC : C.trace=0) {q δ θ : ℝ}
    (hq : 0≤q) (hδ : 0≤δ) (hBulk : q≤1-δ) (hBulk' : ‖a‖^2≤1-δ) (ha : ‖a‖≤1)
    (hDet : ‖(a • (1:M)+C).det‖^2=q^Fintype.card I)
    (hθ : 0≤θ) (hθ' : θ≤1/2) (hθGap : 2*θ*(1+2/(3*c))≤δ/2)
    (r w : J → ℝ) (hw : ∀ j, w j ∈ Set.Icc (0:ℝ) 1) (hr : ∀ j, 0≤r j)
    (hGood : ∀ j, (0 < w j ∨ 0 < w (e j)) → r j ≤ 1/20 ∧
      ‖(g e H j:M)-1‖ ≤ r j ∧ ‖((g e H j)⁻¹:Mˣ).val-1‖ ≤ r j) :
    let J₀ := crossoverSourcePositiveLocalGap e H
    let v := crossoverSourcePositiveLocalVolume e H
    let ψ := crossoverSourcePositiveScalarLocalAction e H (‖a‖^2)
    let M₁ := ∑ i, if w i=1 then ψ i else (δ/2)*J₀ i
    let M₂ := θ*∑ i, X e H C i
    let E₁ := 2*θ*((14/3:ℝ)*(Fintype.card I:ℝ))*(∑ i, (1-w i))
    let E₂ := 12*K^2*((∑ i, (r i)^4)+∑ i, (r i)^2*crossoverSourcePositiveTaperPrice (w i) (w (e i)))
    let E₃ := (‖a‖^2-q)*∑ i, w i*((Fintype.card I:ℝ)-v i)
    M₁+M₂-E₁-E₂+E₃ ≤ ∑ i, crossoverSourcePositiveLocalAction e H (a • (1:M)+C) q i := by
  intro J₀ v ψ M₁ M₂ E₁ E₂ E₃
  let F := G ∘ H
  let T := S e F
  let L (i : J) := (Cᴴ*(F i*(T i)⁻¹-1)).trace
  let D (i : J) := 2*(a*L i).re
  let P := crossoverSourcePositiveLocalAction e H (a • (1:M)+C) q
  let x := X e H C
  let R := 2*θ*((14/3:ℝ)*(Fintype.card I:ℝ))
  let d := ‖a‖^2-q
  have hPoint (i : J) : (if w i=1 then ψ i else (δ/2)*J₀ i) +
      (w i*x i+(1-w i)*(θ*x i)) + w i*D i + d*(w i*((Fintype.card I:ℝ)-v i))-R*(1-w i) ≤ P i := by
    have hψ : (δ/2)*J₀ i ≤ ψ i :=
      (mul_le_mul_of_nonneg_right (by linarith only [hδ,hBulk'])
        (crossoverSourcePositiveLocalGap_nonneg e H i)).trans
        (crossoverSourcePositiveScalarLocalAction_lower_gap e H (sq_nonneg _) i)
    have hBlend : (if w i=1 then ψ i else (δ/2)*J₀ i) ≤ w i*ψ i+(1-w i)*((δ/2)*J₀ i) := by
      by_cases h : w i=1
      · rw [ite_eq_left h,h,one_mul,sub_self,zero_mul,add_zero]
      · rw [ite_eq_right h]
        exact (show _ ≤ w i*((δ/2)*J₀ i)+(1-w i)*((δ/2)*J₀ i) by ring_nf; rfl).trans
          (add_le_add (mul_le_mul_of_nonneg_left hψ (hw i).1) le_rfl)
    have hR : (δ/2)*J₀ i+θ*x i-R ≤ P i := crossoverSourcePositiveLocalAction_lower_strict_energy e H
      a C ha hq hδ hBulk hDet hθ hθ' hθGap i
    have hRet : P i=ψ i+x i+D i+d*((Fintype.card I:ℝ)-v i) :=
      crossoverSourcePositiveLocalAction_add_scalar e H a C hC q i
    have hCo := add_le_add (mul_le_mul_of_nonneg_left hRet.symm.le (hw i).1)
      (mul_le_mul_of_nonneg_left hR (sub_nonneg.mpr (hw i).2))
    linarith only [hCo,hBlend]
  have hSum := Finset.sum_le_sum (s := (Finset.univ : Finset J)) fun i _ ↦ hPoint i
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum,← Finset.mul_sum] at hSum
  change M₁+(∑ i, (w i*x i+(1-w i)*(θ*x i)))+(∑ i, w i*D i)+E₃-E₁ ≤ ∑ i, P i at hSum
  have hEnergy : M₂+(∑ i, w i*x i)/2 ≤ ∑ i, (w i*x i+(1-w i)*(θ*x i)) := by
    have h (i : J) := mul_nonneg (sub_nonneg.mpr hθ')
      (mul_nonneg (hw i).1 (crossoverSourcePositiveSiteCost_nonneg e H C i))
    have hPoint' (i : J) : θ*x i+w i*x i/2 ≤ w i*x i+(1-w i)*(θ*x i) := by
      linarith only [h i]
    have hI := Finset.sum_le_sum (s := (Finset.univ : Finset J)) fun i _ ↦ hPoint' i
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_div] at hI
    exact hI
  have hCross : -(∑ i, w i*x i)/2-E₂ ≤ ∑ i, w i*D i := by
    have h := abs_crossoverSourcePositive_tapered_cross_le e H C a ha r w hw hr hGood
    let B := ∑ i, (w i:ℂ)*L i
    change |2*(a*B).re| ≤ (∑ i, w i*x i)/2+E₂ at h
    have hEq : (∑ i, w i*D i)=2*(a*B).re := by
      have h' (i : J) : w i*D i = 2*(a*((w i:ℂ)*L i)).re := by
        unfold D
        rw [← mul_left_comm (w i:ℂ)]
        simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
        ring
      simp_rw [h']
      rw [← Finset.mul_sum,← Complex.re_sum,← Finset.mul_sum]
    rw [hEq]
    linarith only [h,neg_abs_le (2*(a*B).re)]
  linarith only [hSum,hEnergy,hCross]

end NHBandPoisson
