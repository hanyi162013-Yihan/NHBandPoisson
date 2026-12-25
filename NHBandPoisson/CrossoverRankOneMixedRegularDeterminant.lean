module

public import NHBandPoisson.CrossoverRankOneMixedRadialComparison
public import NHBandPoisson.CrossoverRankOneRegularDeterminantWindingExpansion
public import NHBandPoisson.CrossoverRankOneQuadraticWindingShift

/-! In flat units the mixed regular base retains the quadratic
winding bound and the extensive energy-difference cost. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

set_option maxHeartbeats 2000000 in
theorem exists_norm_crossoverRankOneMixedRegularDeterminant_ratio_le
    {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) :
    ∃ ε d r C : ℝ, 0<ε ∧ 0<d ∧ 0<r ∧ r<1 ∧ 0<C ∧ ∃ N : ℕ,
      ∀ k≥N, ∀ l : ℕ, 3≤l+1 → ∀ a z : ℂ, δ≤1-‖a‖^2 → δ≤1-‖z‖^2 →
      |‖z‖^2-‖a‖^2|≤d → ∀ (b y : Fin (l+1)→ℝ) (m : ℤ),
      (∑ i,b i)=0 → (∑ i,y i)=2*Real.pi*(m:ℝ) →
      (∀ i, |b i|≤ε ∧ |y i|≤ε) →
      let D := crossoverRankOneRegularSiteEdge b y (crossoverRankOneFiniteRegularMean k z y) a
      let D₀ := ginibreFlatAugmentedSiteEdge (l+1) a
      ‖D.det/D₀.det‖≤Real.exp (C*((∑ i, ((b i)^2+(y i)^2))+
        ((l+1:ℕ):ℝ)*(|‖z‖^2-‖a‖^2|+r^(k+1)))) := by
  obtain ⟨ε₁,d,r,C₁,K,hε₁,hd,hr,hr',hC₁,hK,N,H₁⟩ :=
    exists_crossoverRankOneRegularSiteEdge_mixed_radial_log_error hδ hδ₁
  obtain ⟨C₂,ε₂,hC₂,hε₂,H₂⟩ := exists_crossoverRankOneRegularQuadraticDeterminant hδ
  obtain ⟨C₃,hC₃,H₃⟩ := exists_norm_crossoverRankOneRegularQuadraticTrace_le hδ
  let ε := min (min ε₁ ε₂) 1
  have hε : 0<ε := lt_min (lt_min hε₁ hε₂) zero_lt_one
  have hεa : ε≤ε₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hεb : ε≤ε₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hεc : ε≤1 := min_le_right _ _
  let C := C₁+C₂+3*C₃
  have hC : 0<C := by unfold C; positivity
  refine ⟨ε,d,r,C,hε,hd,hr,hr',hC,N,?_⟩
  intro k hk l hL a z ha hz hGap b y m hb hy hLocal D D₀
  let A := crossoverRankOneRegularSiteEdge b y (crossoverRankOneRegularMean a y) a
  let B := crossoverRankOneRegularLinearMatrix a b y
  let U := crossoverRankOneRegularQuadraticMatrix a b y
  let L := (D₀⁻¹*B).trace
  let Q := crossoverRankOneRegularQuadraticTrace a b y
  let E := ∑ i, ((b i)^2+(y i)^2)
  let F := ((l+1:ℕ):ℝ)*(|‖z‖^2-‖a‖^2|+r^(k+1))
  have hE : 0≤E := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hF : 0≤F := by unfold F; positivity
  obtain ⟨_,_,ζ,hD,hζ⟩ := H₁ k hk l hL a z ha hz hGap b y
    (fun i ↦ ⟨(hLocal i).1.trans hεa,(hLocal i).2.trans hεa⟩)
  change D.det=A.det*Complex.exp ζ at hD
  have hζF : ‖ζ‖≤C₁*F := by simpa only [F, mul_assoc] using hζ
  obtain ⟨w,hA,hw⟩ := H₂ l hL a ha b y hε.le hεb hLocal
  change A.det=D₀.det*Complex.exp w at hA
  have hTr : (D₀⁻¹*(B+U)).trace-((D₀⁻¹*B)*(D₀⁻¹*B)).trace/2=L+Q := by
    unfold L Q crossoverRankOneRegularQuadraticTrace
    change (D₀⁻¹*(B+U)).trace-((D₀⁻¹*B)*(D₀⁻¹*B)).trace/2 =
      (D₀⁻¹*B).trace+((D₀⁻¹*U).trace-((D₀⁻¹*B)*(D₀⁻¹*B)).trace/2)
    rw [Matrix.mul_add,Matrix.trace_add]
    ring
  change ‖w-((D₀⁻¹*(B+U)).trace-((D₀⁻¹*B)*(D₀⁻¹*B)).trace/2)‖≤C₂*ε*E at hw
  rw [hTr] at hw
  have hQ : ‖Q‖≤3*C₃*E :=
    (H₃ l a ha b y).trans <| (mul_le_mul_of_nonneg_left
      (sum_sq_norm_crossoverRankOneLocalIncrement_le b y) hC₃).trans_eq (by unfold E; ring)
  have hD₀ : IsUnit D₀.det :=
    (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le l a hδ ha).1
  have hS : Complex.exp L=(-1:ℂ)^m :=
    exp_trace_crossoverRankOneRegularLinearMatrix_of_winding a hD₀ b y m hb hy
  rw [hD,hA]
  have hProd : D₀.det*Complex.exp w*Complex.exp ζ/D₀.det=Complex.exp (w+ζ) := by
    rw [Complex.exp_add,mul_assoc,mul_comm D₀.det,mul_div_cancel_right₀ _ hD₀.ne_zero]
  rw [hProd,show w+ζ=L+(Q+(w-(L+Q))+ζ) by ring,Complex.exp_add,hS,norm_mul,
    norm_zpow,norm_neg,norm_one,_root_.one_zpow,one_mul,Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  refine (Complex.re_le_norm _).trans ((norm_add_le _ _).trans ?_)
  refine (add_le_add ((norm_add_le _ _).trans (add_le_add hQ hw)) hζF).trans ?_
  unfold C
  have hh : C₂*ε*E≤C₂*E :=
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC₂ hεc) hE)
  nlinarith only [hh,hE,hF,hC₁,hC₂,hC₃,mul_nonneg hC₁.le hE,mul_nonneg hC₂ hF,
    mul_nonneg hC₃ hF]

end NHBandPoisson
