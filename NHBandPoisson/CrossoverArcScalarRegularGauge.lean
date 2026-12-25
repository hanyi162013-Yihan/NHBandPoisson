module

public import NHBandPoisson.CrossoverArcScalarRegularOrdinary

/-! After the arc gauge, the regular-chart ordinary product and pin
exponential leave the finite arc occupation in the limit. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)

theorem norm_crossoverArcScalarRegularGauge_sub_exp_le
    (hL : 3≤l+1) (n W : ℕ) (hn : n≤W) (A : Finset J) (a : J→ℂ) (w ε : ℂ)
    (s r y : J→ℝ) (hs : ∀ i,0<s i) (m : ℤ) (hy₀ : (∑ i,y i)=2*Real.pi*(m:ℝ))
    {B δ ρ θ : ℝ} (hε : (W:ℝ)*(l+1:ℝ)*‖ε‖^2=1) (hB : ∀ i,‖a i‖≤B)
    (hb : ∀ i,|logMassIncrements (Real.log ∘ s) i|≤δ)
    (hr : ∀ i,|r i-1|≤ρ) (hy : ∀ i,|y i|≤θ) :
    let D := ρ+(1+ρ)*(2*θ/3)
    let χ := 2*D
    let B' := B+‖w‖
    let t := ‖ε‖^2
    let E := 2*t*((1+χ)*B'^2)^2+χ*B'^2+((W:ℝ)-(n:ℝ))*t*(l+1:ℝ)*B'^2+
      (Real.exp δ-Real.exp (-δ))*B^2
    let c (i : J) := a i+(if i∈A then w else 0)
    let F (u : ℂ) (i : J) := ginibreRingOrdinaryRedistributedFactor (fun _ : Fin 1 ↦ u)
      (fun j ↦ crossoverRankOneScalarMatrix (r j:ℂ)) (crossoverRankOneAngularFrame y) i
    let q := ((A.card:ℝ)/(l+1:ℝ))*‖w‖^2
    let G := 2*(w*conj ((∑ i∈A,a i)/(l+1:ℂ))).re
    D≤1/2 → t*((1+χ)*B'^2)≤1/2 → E≤1 →
    ‖(∏ i : J,(F (ε*c i) i/F 0 i)^n)*
      Complex.exp (-(crossoverArcSpatialBlockPinAction W (fun i ↦ ε*a i) s:ℂ)-(G:ℂ))-
      Complex.exp (q:ℂ)‖≤Real.exp q*(2*E) := by
  intro D χ B' t E c F q G hD hSmall hE
  let κ := crossoverArcScalarRegularCoefficient r y
  have hT : 0≤t := sq_nonneg _
  have hχ (i : J) : ‖κ i-1‖≤χ :=
    (crossoverArcScalarRegularCoefficient_bounds r y hr hy hD i).2
  have hB' (i : J) : ‖c i‖≤B' := by
    unfold c B'
    split_ifs
    · exact (norm_add_le _ _).trans (add_le_add_left (hB i) _)
    · rw [add_zero]
      exact (hB i).trans (le_add_of_nonneg_right (norm_nonneg _))
  have hQ (i : J) : ‖(t:ℂ) • crossoverArcScalarOrdinarySource κ c i‖≤1/2 :=
    (norm_crossoverArcScalarOrdinarySource_smul_le κ c hT hχ hB' i).trans hSmall
  have hd (i : J) :
      crossoverRankOneAngularFactor (y ((finRotate (l+1)).symm i)) (y i)*(r i:ℂ)≠0 :=
    (crossoverArcScalarRegularCoefficient_bounds r y hr hy hD i).1
  have hProd := prod_crossoverArcScalarOrdinaryRatio_eq_exp hL n c ε r y m hy₀ hd hQ
  change (∏ i : J,(F (ε*c i) i/F 0 i)^n)=Complex.exp (crossoverArcScalarOrdinaryLog n t κ c) at hProd
  have hLog := norm_crossoverArcScalar_gaugedLog_sub_quadratic_le n W A a κ w ε s hs hε hB hb hQ
  let L := crossoverArcScalarOrdinaryLog n t κ c
  let P := (crossoverArcSpatialBlockPinAction W (fun i ↦ ε*a i) s:ℂ)
  change ‖L-P-(G:ℂ)-(q:ℂ)‖≤_ at hLog
  have hε' : (W:ℝ)*t*(l+1:ℝ)=1 := by simpa only [t,mul_assoc,mul_comm,mul_left_comm] using hε
  have hErr : ‖L-P-(G:ℂ)-(q:ℂ)‖≤E :=
    hLog.trans (add_le_add (crossoverArcScalarOrdinaryLogError_le n W hn hT hε' κ c hχ hB') le_rfl)
  have hDiff : Complex.exp L*Complex.exp (-P-(G:ℂ))-Complex.exp (q:ℂ)=
      Complex.exp (q:ℂ)*(Complex.exp (L-P-(G:ℂ)-(q:ℂ))-1) := by
    rw [mul_sub,mul_one,← Complex.exp_add,← Complex.exp_add]
    congr 2
    ring
  rw [hProd]
  change ‖Complex.exp L*Complex.exp (-P-(G:ℂ))-Complex.exp (q:ℂ)‖≤_
  rw [hDiff,norm_mul,Complex.norm_exp,Complex.ofReal_re]
  exact mul_le_mul_of_nonneg_left ((Complex.norm_exp_sub_one_le (hErr.trans hE)).trans
    (mul_le_mul_of_nonneg_left hErr (by norm_num))) (Real.exp_nonneg _)

end NHBandPoisson
