module

public import NHBandPoisson.CrossoverRankOneMixedBorderBound
public import NHBandPoisson.CrossoverRankOneRadialDefect

/-! The independent unresolved radials in the mixed determinant
pay the angular penalty of Section 16, including their quadratic
polynomial weights. -/

@[expose] public noncomputable section

open MeasureTheory Matrix ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace NHBandPoisson

def crossoverRankOneDefectRadialDensity (n : ℕ) (q : ℝ) (T : ℂ) (r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((1+|r|)^2*‖(q:ℂ)+T*(r:ℂ)‖^n)

theorem measurable_crossoverRankOneDefectRadialDensity (n : ℕ) (q : ℝ) (T : ℂ) :
    Measurable (crossoverRankOneDefectRadialDensity n q T) := by
  unfold crossoverRankOneDefectRadialDensity
  fun_prop

theorem lintegral_crossoverRankOneDefectRadialDensity (n : ℕ) (q W : ℝ) (T : ℂ)
    (hW : 0 < W) :
    (∫⁻ r, crossoverRankOneDefectRadialDensity n q T r ∂expMeasure W) =
      ∫⁻ r in Ici (0:ℝ), ENNReal.ofReal
        (W*Real.exp (-W*r)*(1+r)^2*‖(q:ℂ)+T*(r:ℂ)‖^n) := by
  let F := crossoverRankOneDefectRadialDensity n q T
  have hF : Measurable F := measurable_crossoverRankOneDefectRadialDensity _ _ _
  have hD : Measurable (exponentialPDF W) := (measurable_exponentialPDFReal W).ennreal_ofReal
  change (∫⁻ r, F r ∂volume.withDensity (exponentialPDF W)) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ hD hF]
  change (∫⁻ r, exponentialPDF W r*F r) = _
  rw [← lintegral_add_compl (μ := volume) (s := Ici (0:ℝ)) _ measurableSet_Ici]
  have hOut : (∫⁻ r in (Ici (0:ℝ))ᶜ, exponentialPDF W r*F r) = 0 := by
    refine (setLIntegral_congr_fun (g := fun _ ↦ 0) measurableSet_Ici.compl
      (fun r hr ↦ ?_)).trans (by simp)
    rw [exponentialPDF_of_neg (lt_of_not_ge hr),zero_mul]
  rw [hOut,add_zero]
  refine setLIntegral_congr_fun measurableSet_Ici fun r hr ↦ ?_
  rw [exponentialPDF_of_nonneg hr]
  unfold F crossoverRankOneDefectRadialDensity
  rw [abs_of_nonneg hr,← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "I" => (J × (Fin 1 × Fin 1))
local notation "S" => (I ⊕ I)
local notation "prev" => Equiv.symm (finRotate (l+1))

def crossoverRankOneTwoEnergyDefectRadialIntegral (D : Finset J) (n : ℕ) (a z : ℂ)
    (b y : J → ℝ) (P : Matrix S (Fin 2) ℂ) (Q : Matrix (Fin 2) S ℂ) : ℝ≥0∞ :=
  let q := ‖z‖^2
  let T (i : J) := crossoverRankOneAngularFactor (y (prev i)) (y i)
  let E := crossoverRankOneRadialDefectSites D
  ∫⁻ R : E → ℝ,
    let r := crossoverRankOneReplaceRadials E (fun i ↦ (R i:ℂ)) 0
    let M := crossoverRankOneMixedRadialField D n q y r
    (∏ i : E, ENNReal.ofReal (‖(q:ℂ)+T i.val*(R i:ℂ)‖^n)) *
      ENNReal.ofReal ‖(crossoverRankOneLocalBorder b y M a P Q).det‖
        ∂Measure.pi (fun _ : E ↦ expMeasure (n+1))

def crossoverRankOneMixedDefectRadialIntegral (D : Finset J) (n : ℕ) (a : ℂ)
    (b y : J → ℝ) (P : Matrix S (Fin 2) ℂ) (Q : Matrix (Fin 2) S ℂ) : ℝ≥0∞ :=
  crossoverRankOneTwoEnergyDefectRadialIntegral D n a a b y P Q

theorem exists_crossoverRankOneTwoEnergyDefectRadialIntegral_le {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) :
    ∃ ε d C K₀ ρ c C₁ : ℝ, 0<ε ∧ 0<d ∧ 0<C ∧ 0<K₀ ∧ 0<ρ ∧ ρ<1 ∧ 0<c ∧ 0<C₁ ∧ ∃ W₀ : ℕ,
      ∀ w≥W₀, ∀ l : ℕ, 3≤l+1 → ∀ a z : ℂ, δ≤1-‖a‖^2 → δ≤1-‖z‖^2 →
      |‖z‖^2-‖a‖^2|≤d →
      ∀ (b y : Fin (l+1) → ℝ) (D : Finset (Fin (l+1))),
      (∑ i, b i)=0 → (∀ i ∉ D, |b i|≤ε ∧ |y i|≤ε) → (∀ i, |y i|≤Real.pi) →
      let I₀ := Fin (l+1) × (Fin 1 × Fin 1)
      ∀ (P : Matrix (I₀ ⊕ I₀) (Fin 2) ℂ) (Q : Matrix (Fin 2) (I₀ ⊕ I₀) ℂ),
      Pᴴ*P=1 → Q*Qᴴ=1 →
      let b₀ := crossoverCutScalarIncrements D b
      let y₀ := crossoverCutScalarIncrements D y
      let W := (w+1:ℝ)
      let E := crossoverRankOneRadialDefectSites D
      crossoverRankOneTwoEnergyDefectRadialIntegral D w a z b y P Q ≤
        ENNReal.ofReal (C*K₀^D.card*‖(ginibreRingGaugedAugmentedFlat l 1 a).det‖*
          Real.exp (C*((∑ i ∈ D, |b i|)+(∑ i, (b₀ i)^2)+(∑ i, (y₀ i)^2)+
            ((l+1:ℕ):ℝ)*(|‖z‖^2-‖a‖^2|+ρ^(w+1))))) *
          (∏ i ∈ E, ENNReal.ofReal (C₁*crossoverRadialGammaConstant w W (‖z‖^2)*
            Real.exp (-c*W*((y ((finRotate (l+1)).symm i))^2+(y i)^2)))) := by
  obtain ⟨ε,d,C,K₀,ρ,hε,hd,hC,hK₀,hρ,hρ₁,W₀,H⟩ :=
    exists_crossoverRankOneTwoEnergyDefectBorder_abs_le hδ hδ₁
  obtain ⟨c,C₁,hc,hC₁,H₁⟩ := exists_crossoverRankOneRadialAngularDefect_le hδ hδ₁ 2
  refine ⟨ε,d,C,K₀,ρ,c,C₁,hε,hd,hC,hK₀,hρ,hρ₁,hc,hC₁,max W₀ 4,?_⟩
  intro w hw l hl a z ha hz hGap b y D hb hGood hy I₀ P Q hP hQ b₀ y₀ W E
  let q := ‖z‖^2
  let T (i : Fin (l+1)) := crossoverRankOneAngularFactor (y ((finRotate (l+1)).symm i)) (y i)
  let B := C*K₀^D.card*‖(ginibreRingGaugedAugmentedFlat l 1 a).det‖*
    Real.exp (C*((∑ i ∈ D, |b i|)+(∑ i, (b₀ i)^2)+(∑ i, (y₀ i)^2)+((l+1:ℕ):ℝ)*(|‖z‖^2-‖a‖^2|+ρ^(w+1))))
  let μ (_ : E) := expMeasure W
  have hW : 0 < W := by unfold W; positivity
  have hB : 0 ≤ B := by unfold B; positivity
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
        ENNReal.ofReal ‖(crossoverRankOneLocalBorder b y (M R) a P Q).det‖ ≤
        ENNReal.ofReal B*(∏ i : E, F i (R i)) := by
    have h := H w ((le_max_left _ _).trans hw) l hl a z ha hz hGap b y D (r R) hb hGood P Q hP hQ
    change ‖(crossoverRankOneLocalBorder b y (M R) a P Q).det‖ ≤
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
    ENNReal.ofReal ‖(crossoverRankOneLocalBorder b y (M R) a P Q).det‖ ∂Measure.pi μ) ≤ _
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
    (hy ((finRotate (l+1)).symm i.val)) (hy i.val)

theorem exists_crossoverRankOneMixedDefectRadialIntegral_le {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) :
    ∃ ε C K₀ ρ c C₁ : ℝ, 0<ε ∧ 0<C ∧ 0<K₀ ∧ 0<ρ ∧ ρ<1 ∧ 0<c ∧ 0<C₁ ∧ ∃ W₀ : ℕ,
      ∀ w≥W₀, ∀ l : ℕ, 3≤l+1 → ∀ a : ℂ, δ≤1-‖a‖^2 →
      ∀ (b y : Fin (l+1) → ℝ) (D : Finset (Fin (l+1))),
      (∑ i, b i)=0 → (∀ i ∉ D, |b i|≤ε ∧ |y i|≤ε) → (∀ i, |y i|≤Real.pi) →
      let I₀ := Fin (l+1) × (Fin 1 × Fin 1)
      ∀ (P : Matrix (I₀ ⊕ I₀) (Fin 2) ℂ) (Q : Matrix (Fin 2) (I₀ ⊕ I₀) ℂ),
      Pᴴ*P=1 → Q*Qᴴ=1 →
      let b₀ := crossoverCutScalarIncrements D b
      let y₀ := crossoverCutScalarIncrements D y
      let W := (w+1:ℝ)
      let E := crossoverRankOneRadialDefectSites D
      crossoverRankOneMixedDefectRadialIntegral D w a b y P Q ≤
        ENNReal.ofReal (C*K₀^D.card*‖(ginibreRingGaugedAugmentedFlat l 1 a).det‖*
          Real.exp (C*((∑ i ∈ D, |b i|)+(∑ i, (b₀ i)^2)+(∑ i, (y₀ i)^2)+
            ((l+1:ℕ):ℝ)*ρ^(w+1)))) *
          (∏ i ∈ E, ENNReal.ofReal (C₁*crossoverRadialGammaConstant w W (‖a‖^2)*
            Real.exp (-c*W*((y ((finRotate (l+1)).symm i))^2+(y i)^2)))) := by
  obtain ⟨ε,d,C,K₀,ρ,c,C₁,hε,hd,hC,hK₀,hρ,hρ',hc,hC₁,N,H⟩ :=
    exists_crossoverRankOneTwoEnergyDefectRadialIntegral_le hδ hδ₁
  refine ⟨ε,C,K₀,ρ,c,C₁,hε,hC,hK₀,hρ,hρ',hc,hC₁,N,?_⟩
  intro w hw l hl a ha b y D hb hGood hy
  have hGap : |‖a‖^2-‖a‖^2|≤d := by simpa only [sub_self,abs_zero] using hd.le
  simpa only [crossoverRankOneMixedDefectRadialIntegral,sub_self,abs_zero,zero_add] using
    H w hw l hl a a ha ha hGap b y D hb hGood hy

end NHBandPoisson
