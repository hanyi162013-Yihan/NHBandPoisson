module

public import NHBandPoisson.CrossoverArcCenteredRadialCancellation
public import NHBandPoisson.CrossoverRankOneMixedReferenceEnergy

/-! The centered site determinant on a regular winding chart is bounded
by an exponential of the quadratic increment energy alone. -/

@[expose] public noncomputable section

open MeasureTheory Set Matrix

namespace NHBandPoisson

theorem exists_norm_crossoverArcCenteredDeterminant_le_exp_energy :
    ∃ r C : ℝ, 0<r ∧ 0<C ∧ ∀ l : ℕ, 3≤l+1 → ∀ (b y : Fin (l+1)→ℝ) (m : ℤ),
      (∑ i,b i)=0 → (∑ i,y i)=2*Real.pi*(m:ℝ) → (∀ i, |b i|+|y i|≤r) →
      ‖(crossoverRankOneRegularSiteEdge b y 1 0).det/(ginibreFlatAugmentedSiteEdge (l+1) 0).det‖ ≤
        Real.exp (C*(∑ i, ((b i)^2+(y i)^2))) := by
  obtain ⟨A,η,hA,hη,H⟩ := exists_crossoverRankOneRegularQuadraticDeterminant (δ:=1) zero_lt_one
  obtain ⟨K,hK,HQ⟩ := exists_norm_crossoverRankOneRegularQuadraticTrace_le (δ:=1) zero_lt_one
  let r := min η 1
  let C := 1+A+3*K
  have hr : 0<r := lt_min hη zero_lt_one
  refine ⟨r,C,hr,by unfold C; positivity,?_⟩
  intro l hl b y m hb hy hstep
  let D := ginibreFlatAugmentedSiteEdge (l+1) 0
  let B := crossoverRankOneRegularLinearMatrix 0 b y
  let U := crossoverRankOneRegularQuadraticMatrix 0 b y
  let Q := crossoverRankOneRegularQuadraticTrace 0 b y
  let L := (D⁻¹*B).trace
  let E := ∑ i, ((b i)^2+(y i)^2)
  have hbulk : (1:ℝ)≤1-‖(0:ℂ)‖^2 := by norm_num
  have hE : 0≤E := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hD := (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le l 0 zero_lt_one hbulk).1
  obtain ⟨z,hdet,hz⟩ := H l hl 0 hbulk b y hr.le (min_le_left _ _) (fun i ↦
    ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans (hstep i),(le_add_of_nonneg_left (abs_nonneg _)).trans (hstep i)⟩)
  have hmean : crossoverRankOneRegularMean (0:ℂ) y=1 := by ext; simp [crossoverRankOneRegularMean]
  have hde : (crossoverRankOneRegularSiteEdge b y 1 0).det=D.det*Complex.exp z := by
    simpa only [hmean] using hdet
  have htr : (D⁻¹*(B+U)).trace-((D⁻¹*B)*(D⁻¹*B)).trace/2=L+Q := by
    unfold L Q crossoverRankOneRegularQuadraticTrace
    dsimp only
    rw [Matrix.mul_add,Matrix.trace_add]
    ring
  change ‖z-((D⁻¹*(B+U)).trace-((D⁻¹*B)*(D⁻¹*B)).trace/2)‖≤A*r*E at hz
  rw [htr] at hz
  have hQ : ‖Q‖≤3*K*E :=
    (HQ l 0 hbulk b y).trans ((mul_le_mul_of_nonneg_left
      (sum_sq_norm_crossoverRankOneLocalIncrement_le b y) hK).trans_eq (by unfold E; ring))
  have hphase := exp_trace_crossoverRankOneRegularLinearMatrix_of_winding (0:ℂ) hD b y m hb hy
  change Complex.exp L=(-1:ℂ)^m at hphase
  have htotal : (crossoverRankOneRegularSiteEdge b y 1 0).det/D.det =
      (-1:ℂ)^m*Complex.exp (Q+(z-(L+Q))) := by
    rw [← hphase,← Complex.exp_add,show L+(Q+(z-(L+Q)))=z by ring,hde]
    have hn : D.det≠0 := hD.ne_zero
    field_simp [hn]
  rw [htotal,norm_mul,norm_zpow,norm_neg,norm_one,_root_.one_zpow,one_mul,Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  apply (Complex.re_le_norm _).trans ((norm_add_le _ _).trans ((add_le_add hQ hz).trans ?_))
  have hAr : A*r≤A := mul_le_of_le_one_right hA (min_le_right _ _)
  change _ ≤ C*E
  unfold C
  linarith only [mul_le_mul_of_nonneg_right hAr hE,hE]

end NHBandPoisson
