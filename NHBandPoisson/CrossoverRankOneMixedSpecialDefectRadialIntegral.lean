module

public import NHBandPoisson.CrossoverRankOneMixedDefectDeterminant
public import NHBandPoisson.CrossoverRankOneMixedDefectRadialIntegral

/-! Each damaged-site radial integration keeps the test energy and
the Gaussian angular penalty in the actual mixed determinant. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "X" => Fin 1 × Fin 1
local notation "P" => X × Fin l
local notation "prev" => Equiv.symm (finRotate (l+1))

def crossoverRankOneMixedSpecialDefectRadialIntegral (D : Finset J) (w : ℕ) (a z : ℂ)
    (b y : J→ℝ) (Q : Matrix (P⊕X) P ℂ) : ℝ≥0∞ :=
  let q := ‖z‖^2
  let T (i : J) := crossoverRankOneAngularFactor (y (prev i)) (y i)
  let E := crossoverRankOneRadialDefectSites D
  ∫⁻ R : E→ℝ,
    let r := crossoverRankOneReplaceRadials E (fun i ↦ (R i:ℂ)) 0
    let M := crossoverRankOneMixedRadialField D w q y r
    (∏ i : E, ENNReal.ofReal (‖(q:ℂ)+T i.val*(R i:ℂ)‖^w)) *
      ENNReal.ofReal ‖crossoverRankOneMixedSiteDeterminant b y a z Q M‖
        ∂Measure.pi (fun _ : E ↦ expMeasure (w+1))

set_option maxHeartbeats 2600000 in
theorem exists_crossoverRankOneMixedSpecialDefectRadialIntegral_le
    {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) :
    ∃ ε d r A B C K c C₁ : ℝ, 0<ε ∧ 0<d ∧ 0<r ∧ r<1 ∧
      0<A ∧ 0<B ∧ 0<C ∧ 0<K ∧ 0<c ∧ 0<C₁ ∧ ∃ N : ℕ,
      ∀ w≥N, ∀ l : ℕ, 3≤l+1 → ∀ a z : ℂ, δ≤1-‖a‖^2 → δ≤1-‖z‖^2 →
      |‖z‖^2-‖a‖^2|≤d →
      ∀ (x : Fin l→ℝ) (y : Fin (l+1)→ℝ) (m : ℤ) (D : Finset (Fin (l+1))),
      let b := Fin.snoc (α:=fun _ ↦ ℝ) x (-∑ i,x i)
      (∑ i,y i)=2*Real.pi*(m:ℝ) → (∀ i∉D, |b i|≤ε ∧ |y i|≤ε) → (∀ i, |y i|≤Real.pi) →
      let X₀ := Fin 1 × Fin 1
      let I₀ := X₀ × Fin l
      ∀ Q : Matrix (I₀⊕X₀) I₀ ℂ,
      Matrix.fromCols Q (ginibreCycleFrameAdjoint l (crossoverRankOnePhysicalFrame b)*
        ginibreCycleNormalColumns l)∈Matrix.unitaryGroup (I₀⊕X₀) ℂ →
      let L := ((l+1:ℕ):ℝ)
      let W := (w+1:ℝ)
      let b₀ := crossoverCutScalarIncrements D b
      let y₀ := crossoverCutScalarIncrements D y
      let Γ := C*((∑ i∈D,|b i|)+(∑ i,(b₀ i)^2)+(∑ i,(y₀ i)^2)+
        L*(|‖z‖^2-‖a‖^2|+r^(w+1)))
      crossoverRankOneMixedSpecialDefectRadialIntegral D w a z b y Q ≤
        ENNReal.ofReal (A*L^2*‖(ginibreFlatAugmentedSiteEdge (l+1) a).det‖*(K*L)^(6*D.card)*
          Real.exp (Γ+4*(∑ i,|b i|)+4*(∑ i∈D,|b i|)+B*L*‖z-a‖)) *
        (∏ i ∈ crossoverRankOneRadialDefectSites D,
          ENNReal.ofReal (C₁*crossoverRadialGammaConstant w W (‖z‖^2)*
            Real.exp (-c*W*((y ((finRotate (l+1)).symm i))^2+(y i)^2)))) := by
  obtain ⟨ε,d,r,A,B₀,C,K,hε,hd,hr,hr',hA,hB,hC,hK,N₀,H⟩ :=
    exists_norm_crossoverRankOneMixedSiteDeterminant_defect_le hδ hδ₁
  obtain ⟨c,C₁,hc,hC₁,H₁⟩ := exists_crossoverRankOneRadialAngularDefect_le hδ hδ₁ 2
  refine ⟨ε,d,r,A,B₀,C,K,c,C₁,hε,hd,hr,hr',hA,hB,hC,hK,hc,hC₁,max N₀ 4,?_⟩
  intro w hw l hl a z ha hz hGap x y m D b hy hGood hyPi X₀ I₀ Q hQ L W b₀ y₀ Γ
  let q := ‖z‖^2
  let T (i : Fin (l+1)) := crossoverRankOneAngularFactor (y ((finRotate (l+1)).symm i)) (y i)
  let E := crossoverRankOneRadialDefectSites D
  let B := A*L^2*‖(ginibreFlatAugmentedSiteEdge (l+1) a).det‖*(K*L)^(6*D.card)*
    Real.exp (Γ+4*(∑ i,|b i|)+4*(∑ i∈D,|b i|)+B₀*L*‖z-a‖)
  let μ (_ : E) := expMeasure W
  have hW : 0<W := by unfold W; positivity
  have hB : 0≤B := by unfold B; positivity
  let F (i : E) := crossoverRankOneDefectRadialDensity w q (T i.val)
  let r (R : E → ℝ) := crossoverRankOneReplaceRadials E (fun i ↦ (R i:ℂ)) 0
  let M (R : E → ℝ) := crossoverRankOneMixedRadialField D w q y (r R)
  have hR (R : E → ℝ) (i : E) : (r R) i.val=(R i:ℂ) := by
    simp only [r,crossoverRankOneReplaceRadials,i.property,dite_true]
  have hProd (R : E → ℝ) :
      ENNReal.ofReal ((∏ i ∈ E, (1+‖(r R) i‖))^2) =
        ∏ i : E, ENNReal.ofReal ((1+|R i|)^2) := by
    have hP' : (∏ i ∈ E, (1+‖(r R) i‖)) = ∏ i : E, (1+|R i|) := by
      rw [← Finset.prod_attach E]
      simp only [hR,Complex.norm_real,Real.norm_eq_abs]
      rw [show E.attach=Finset.univ by ext; simp]
    rw [hP',← Finset.prod_pow,ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  have hPoint (R : E → ℝ) :
      (∏ i : E, ENNReal.ofReal (‖(q:ℂ)+T i.val*(R i:ℂ)‖^w)) *
        ENNReal.ofReal ‖crossoverRankOneMixedSiteDeterminant b y a z Q (M R)‖ ≤
        ENNReal.ofReal B*(∏ i : E, F i (R i)) := by
    have h := H w ((le_max_left _ _).trans hw) l hl a z ha hz hGap x y m D (r R) hy hGood Q hQ
    change ‖crossoverRankOneMixedSiteDeterminant b y a z Q (M R)‖ ≤
      B*(∏ i ∈ E, (1+‖(r R) i‖))^2 at h
    refine (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal h)).trans_eq ?_
    rw [ENNReal.ofReal_mul hB,hProd,← mul_assoc,mul_comm (∏ i : E, _) (ENNReal.ofReal B),
      mul_assoc,← Finset.prod_mul_distrib]
    refine congrArg (ENNReal.ofReal B*·) (Finset.prod_congr rfl fun i _ ↦ ?_)
    unfold F crossoverRankOneDefectRadialDensity
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  change (∫⁻ R : E → ℝ, (∏ i : E, ENNReal.ofReal (‖(q:ℂ)+T i.val*(R i:ℂ)‖^w)) *
    ENNReal.ofReal ‖crossoverRankOneMixedSiteDeterminant b y a z Q (M R)‖ ∂Measure.pi μ) ≤ _
  refine (lintegral_mono hPoint).trans ?_
  have hF (i : E) : Measurable (F i) := measurable_crossoverRankOneDefectRadialDensity _ _ _
  have hPF : Measurable (fun R : E → ℝ ↦ ∏ i, F i (R i)) :=
    Finset.measurable_fun_prod _ fun i _ ↦ (hF i).comp (measurable_pi_apply i)
  have hInt : (∫⁻ R : E → ℝ, ∏ i, F i (R i) ∂Measure.pi μ) =
      ∏ i : E, ∫⁻ z, F i z ∂μ i := by
    let : MeasureSpace ℝ := { toMeasurableSpace := inferInstance, volume := expMeasure W }
    let : IsProbabilityMeasure (volume : Measure ℝ) := isProbabilityMeasure_expMeasure hW
    exact lintegral_pi_prod F hF
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,hInt]
  refine mul_le_mul' le_rfl ?_
  rw [← Finset.prod_attach E]
  apply Finset.prod_le_prod fun i _ ↦ ?_
  change (∫⁻ R, crossoverRankOneDefectRadialDensity w q (T i.val) R ∂expMeasure W) ≤ _
  rw [lintegral_crossoverRankOneDefectRadialDensity _ _ _ _ hW]
  have hw₄ : 4≤w := (le_max_right _ _).trans hw
  exact H₁ w (by omega) (by omega) (sq_nonneg _) (by unfold q; linarith only [hz])
    (hyPi ((finRotate (l+1)).symm i.val)) (hyPi i.val)

end NHBandPoisson
