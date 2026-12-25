module

public import NHBandPoisson.CrossoverRankOneRegularRadialTrace
public import NHBandPoisson.CrossoverRankOneWindingPhase
public import NHBandPoisson.GinibreRingScalarDeterminantExpansion

/-! At regular rank-one increments the normalized site-edge
determinant has the winding sign and an extensive quadratic
envelope, after the exact radial means are substituted. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator BigOperators

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "M" => Matrix (Fin 1) (Fin 1) ℂ
local notation "U" => ComplexUnitary (Fin 1)

set_option maxHeartbeats 5400000 in
theorem exists_crossoverRankOneRegularDeterminant_exp_error {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) :
    ∃ η ε r C : ℝ, 0<η ∧ 0<ε ∧ 0<r ∧ r<1 ∧ 0<C ∧ ∃ N : ℕ,
    ∀ n≥N, ∀ l : ℕ, 3≤l+1 → ∀ a : ℂ, δ≤1-‖a‖^2 →
      ∀ (y : J[l] → ℝ) (m : ℤ), (∑ i, y i)=2*Real.pi*(m:ℝ) →
      (∀ i, |y ((finRotate (l+1)).symm i)|+|y i|≤η) →
      let q := ‖a‖^2
      let W := (n+1:ℝ)
      let T (i : J[l]) := crossoverRankOneAngularFactor (y ((finRotate (l+1)).symm i)) (y i)
      let R (i : J[l]) := (crossoverRankOneRadialMoment n 1 W (q:ℂ) (T i)/
        crossoverRankOneRadialMoment n 0 W (q:ℂ) (T i)) • (1:M)
      let Ξ (i : J[l]) := (y i:ℂ) • (1:M)
      ∀ (g h : J[l] → M) (u : J[l] → U) (d : J[l] → ℝ),
      ∀ hΞ : ∀ i, (Ξ i).IsHermitian,
      (∀ i, u (finRotate (l+1) i)=u i*ginibreHermitianExponential (Ξ i) (hΞ i)) →
      (∀ i, 0≤d i ∧ d i≤ε) →
      (∀ i, ‖g i-1‖≤d i ∧ ‖h i-1‖≤d i ∧
        ‖g (finRotate (l+1) i)-1‖≤d i ∧ ‖h (finRotate (l+1) i)-1‖≤d i ∧
        ‖R i-((1-q:ℝ):ℂ) • (1:M)‖≤d i ∧ ginibreMatrixOperatorNorm (Ξ i)≤d i) →
      let B (i : J[l]) := ginibreSpecialLinearFrameBlocks (g i-1) (h i-1)
      ∀ E : ℝ, 0≤E →
      (‖∑ i, (B i).leftMean.trace‖≤E ∧ ‖∑ i, (B i).rightMean.trace‖≤E ∧
        ‖∑ i, (B i).topLeft.trace‖≤E ∧ ‖∑ i, (B i).topRight.trace‖≤E ∧
        ‖∑ i, (B i).bottomLeft.trace‖≤E ∧ ‖∑ i, (B i).bottomRight.trace‖≤E) →
      ∃ e : ℂ, (ginibreRingGaugedAugmented g h R u a).det=
        (ginibreRingGaugedAugmentedFlat l 1 a).det*(-1:ℂ)^m*Complex.exp e ∧
        ‖e‖≤C*((∑ i, (d i)^2)+E+(∑ i, (y i)^2)+(l+1:ℝ)*r^(n+1)) := by
  obtain ⟨η,r,hη,hr,hr',N,Hr⟩ := exists_crossoverRankOne_meanRadialTrace_le
    (q₀:=1-δ) (sub_nonneg.mpr hδ') (by linarith)
  obtain ⟨ε,c,hε,hc,H⟩ := exists_ginibreRingScalarDeterminant_log_error (k:=1) (by decide) hδ
  let K := (2+(2/3)*δ⁻¹)^2*(δ⁻¹+9/2)
  have hK : 0<K := by unfold K; positivity
  refine ⟨η,ε,r,c+2*K,hη,hε,hr,hr',by positivity,N,?_⟩
  intro n hn l hl a ha y m hy hChart q W T R Ξ g h u d hΞ hu hd hSize B E hE hFrame
  obtain ⟨w,hw,hTrace⟩ := H l hl a ha g h R Ξ u d hΞ hu hd hSize E hE hFrame
  let G := ginibreFlatAugmentedSiteEdge (l+1) a
  let ω := ginibreFlatAngularTraceCoefficient l 1 a*((-Complex.I)*(∑ i, (Ξ i).trace))
  let r₁ := ∑ i, (R i-((1-q:ℝ):ℂ) • (1:M)).trace
  let b := (1:ℂ)*G⁻¹ (.inl 0) (.inl 0)
  have hG := (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le l a hδ ha).1
  have hΞtrace (i : J[l]) : (Ξ i).trace=(y i:ℂ) := by simp [Ξ,Matrix.trace_smul,Matrix.trace_one]
  have hPhase : Complex.exp ω=(-1:ℂ)^m := by
    unfold ω
    simp_rw [hΞtrace,← mul_assoc]
    exact crossoverRankOne_linearWindingPhase a hG y m hy
  have hr₁ : ‖r₁‖≤2*(∑ i, (y i)^2)+(l+1:ℝ)*2*r^(n+1) := by
    unfold r₁
    simp only [R,Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_one,Fintype.card_fin,Nat.cast_one,
      smul_eq_mul,mul_one,Complex.ofReal_sub,Complex.ofReal_one]
    simpa only [Fintype.card_fin,Nat.cast_add,Nat.cast_one] using Hr n hn
      (sq_nonneg ‖a‖) (show q≤1-δ by unfold q; linarith only [ha]) (finRotate (l+1)).symm y hChart
  have hb : ‖b‖≤K := by
    have h := norm_ginibreFlatRadialTraceCoefficient_le (k:=1) (l:=l) a hδ ha
    simpa only [Nat.cast_one,one_mul,K,b,G] using h
  let e := w-ω
  refine ⟨e,?_,?_⟩
  · rw [hw,← hPhase, mul_assoc,← Complex.exp_add]
    congr 2
    unfold e
    abel
  · have hTrace' : ‖w-b*r₁-ω‖≤c*((∑ i, (d i)^2)+E) := by
      simpa only [b,r₁,ω,G,q,Nat.cast_one] using hTrace
    have hZ : e=(w-b*r₁-ω)+b*r₁ := by unfold e; abel
    rw [hZ]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    apply (add_le_add hTrace' (mul_le_mul hb hr₁ (norm_nonneg _) hK.le)).trans
    have hd₀ : 0≤∑ i, (d i)^2 := Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
    have hy₀ : 0≤∑ i, (y i)^2 := Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
    have hL : 0≤(l+1:ℝ)*r^(n+1) := by positivity
    nlinarith only [mul_nonneg hc.le hy₀,mul_nonneg hc.le hL,
      mul_nonneg hK.le hd₀,mul_nonneg hK.le hE]

end NHBandPoisson
