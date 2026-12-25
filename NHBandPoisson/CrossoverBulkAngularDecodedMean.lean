module

public import NHBandPoisson.CrossoverBulkAngularDecodedReference
public import NHBandPoisson.CrossoverCenterPhysicalDeterminantMeasurable
public import NHBandPoisson.CrossoverSourceCompactLinearContraction

/-! The fixed-lag heat limits persist in the actual decoded left
logarithms. Fourth moments promote the comparisons to mean limits. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory
open scoped BigOperators Topology ENNReal Matrix.Norms.L2Operator Fin.CommRing Fin.IntCast

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J[" l "]" => Fin (l+1)
local notation "G" => ComplexUnitary (Fin (k+1))
local notation "M" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ
local notation "V[" l "]" => (J[l]×(Fin (k+1)×Fin (k+1))→ℝ)

theorem norm_crossoverCenterPhysicalAngularLog_eq (a : G) (Z : V[l]) (i : J[l]) :
    ‖crossoverCenterPhysicalAngularLog a Z i‖=‖ginibreCyclicCoordinateMatrix Z i‖ := by
  let u := ginibreClosedHeightReadout a (crossoverCompactDecodedChartIncrements Z) i
  change ‖u.val*ginibreCyclicCoordinateMatrix Z i*(star u).val‖=_
  rw [CStarRing.norm_mul_coe_unitary,CStarRing.norm_coe_unitary_mul]

set_option maxHeartbeats 7900000 in
theorem tendsto_integral_norm_crossoverBulkDecodedLeftLag_sub
    {δ T b C : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hT : 0<T)
    (hb : 0≤b) (hb' : b<1) (hC : 0≤C)
    (q : ℕ→ℝ) (hBulk : ∀ᶠ n in atTop,0≤q n ∧ q n≤1-δ)
    (l : ℕ→ℕ) (hl : Tendsto l atTop atTop)
    (t : ℕ→ℝ) (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0))
    (hTime : Tendsto (fun n ↦ (l n+1:ℝ)*t n) atTop (𝓝 T))
    (ζ : G→M) (hζ : Measurable ζ) {D F : ℝ} (hD : 0≤D) (hF : 0≤F)
    (hMom₄ : open scoped Matrix.Norms.Operator in
      ∀ v : ℝ,0<v → v≤1 →
        let η := (complexUnitaryHaar (Fin (k+1))).withDensity (ginibreSpectralHeatKernel (k+1) v)
        MemLp ζ 4 η ∧ eLpNorm ζ 4 η≤ENNReal.ofReal (D*Real.sqrt v))
    (hMom₄₀ : open scoped Matrix.Norms.Operator in
      ∀ v : ℝ,0<v → v≤1 →
        let η := (complexUnitaryHaar (Fin (k+1))).withDensity (ginibreSpectralHeatKernel (k+1) v)
        MemLp ζ 40 η ∧ eLpNorm ζ 40 η≤ENNReal.ofReal (F*Real.sqrt v))
    (Z : ∀ n,(J[l n]→G)→V[l n]) (hZ : ∀ n,Measurable (Z n))
    (a : ∀ n,(J[l n]→G)→G) (ha : ∀ n,Measurable (a n))
    (hTr : ∀ᶠ n in atTop,∀ x,
      let w := ginibreAngularIncrementWeight (q n)
      ginibreCyclicIncrementTransfer (finRotate (l n+1)).symm w (1-w)
        (ginibreCyclicCoordinateMatrix (Z n x))=ζ ∘ x)
    (hMem : ∀ᶠ n in atTop,∀ x i,
      ginibreMatrixOperatorNorm (ginibreCyclicCoordinateMatrix (Z n x) i)≤C*
        ginibreGeometricMemory (finRotate (l n+1)).symm b (fun j ↦ ginibreMatrixOperatorNorm (ζ (x j))) i) :
    let ν n := ginibreSpectralHeatBridge (k+1) (t n) (l n)
    let L n (x : J[l n]→G) := crossoverCenterPhysicalAngularLog (a n x) (Z n x)
    let Y n (x : J[l n]→G) := crossoverBulkAngularFilteredLog (q n) ζ x
    Tendsto (fun n ↦ (ν n).real {x | ginibreOrderedFinProduct
      (crossoverCompactDecodedChartIncrements (Z n x))≠1}) atTop (𝓝 0) →
    (∃ B : ℝ,0≤B ∧ ∀ᶠ n in atTop,∀ d, Integrable (fun x ↦ crossoverBulkCompactTraceLag (L n x) d) (ν n) ∧
      (∫ x,‖crossoverBulkCompactTraceLag (L n x) d‖ ∂ν n)≤B) ∧
    ∀ j : ℤ,Tendsto (fun n ↦ ∫ x,
      ‖crossoverBulkCompactTraceLag (L n x) (Int.cast j)-crossoverBulkCompactTraceLag (Y n x) (Int.cast j)‖ ∂ν n)
      atTop (𝓝 0) := by
  intro ν L Y hClosed
  let X n (x : J[l n]→G) := ginibreCyclicCoordinateMatrix (Z n x)
  let : ∀ n,IsProbabilityMeasure (ν n) := fun n ↦ isProbabilityMeasure_ginibreSpectralHeatBridge _ (ht n) _
  have hX (n : ℕ) : Measurable (X n) := by
    change Measurable (fun x : J[l n]→G ↦ ginibreCyclicCoordinateMatrix (Z n x))
    exact measurable_crossoverCenterAngularChartMatrix (k:=k+1) (l:=l n) (hZ n)
  have hL (n : ℕ) : Measurable (L n) := by
    let g (p : G×V[l n]) := crossoverCenterPhysicalAngularLog p.1 p.2
    have hg : Measurable g := measurable_crossoverCenterPhysicalAngularLog (k:=k) (l:=l n)
    let u (x : J[l n]→G) : G×V[l n] := (a n x,Z n x)
    have hu : Measurable u := (ha n).prodMk (hZ n)
    change Measurable (g ∘ u)
    exact hg.comp hu
  have hY (n : ℕ) : Measurable (Y n) := measurable_crossoverBulkAngularFilteredLog (k:=k) (l:=l n) (q n) ζ hζ
  obtain ⟨B₁,hB₁,hX₄⟩ := exists_eventually_integral_crossoverBulkAngularDecodedFourthEnergy_le
    hT hb hb' hC l hl t ht ht₀ hTime ζ hD hMom₄ X hX hMem
  obtain ⟨B₂,hB₂,hY₄⟩ := exists_eventually_integral_crossoverBulkAngularHeatFourthEnergy_le
    hδ hδ₁ hT q hBulk l hl t ht ht₀ hTime ζ hζ hD hMom₄
  have hL₄ : ∀ᶠ n in atTop,Integrable (fun x ↦ ∑ i, ‖L n x i‖^4) (ν n) ∧
      (∫ x,∑ i,‖L n x i‖^4 ∂ν n)≤B₁*(l n+1:ℝ)*(t n)^2 := by
    filter_upwards [hX₄] with n hn
    simpa only [L,norm_crossoverCenterPhysicalAngularLog_eq] using hn
  let B := (B₁+B₂)*(T+1)^2
  have hB : 0≤B := by unfold B; positivity
  have hFourth : ∀ᶠ n in atTop,Integrable (fun x ↦ ∑ i,‖L n x i‖^4) (ν n) ∧
      Integrable (fun x ↦ ∑ i,‖Y n x i‖^4) (ν n) ∧
      (l n+1:ℝ)*((∫ x,∑ i,‖L n x i‖^4 ∂ν n)+(∫ x,∑ i,‖Y n x i‖^4 ∂ν n))≤B := by
    filter_upwards [hL₄,hY₄,hTime.eventually_le_const (show T<T+1 by linarith)] with n h₁ h₂ hTimeₙ
    refine ⟨h₁.1,h₂.1,(mul_le_mul_of_nonneg_left (add_le_add h₁.2 h₂.2) (by positivity)).trans ?_⟩
    calc
      _ = (B₁+B₂)*((l n+1:ℝ)*t n)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (by positivity) (ht n).le) hTimeₙ 2) (by positivity)
  refine ⟨?_,?_⟩
  · let K := 2*(k+1:ℝ)^2*B
    have hK : 0≤K := by unfold K; positivity
    refine ⟨K+1,by positivity,?_⟩
    filter_upwards [hFourth] with n hn d
    have hz : Integrable (fun (_ : J[l n]→G) ↦ ∑ _ : J[l n],‖(0:M)‖^4) (ν n) := by simp
    have h := integrable_sq_and_integral_sq_crossoverBulkCompactTraceLag_sub_le (ν n) (L n)
      (fun _ ↦ 0) (hL n) measurable_const hn.1 hz d
    simp only [Pi.zero_apply,norm_zero,zero_pow (by decide : (4:ℕ) ≠ 0),Finset.sum_const_zero,
      integral_zero,add_zero,crossoverBulkCompactTraceLag,zero_mul,trace_zero,sub_zero] at h
    let f (x : J[l n]→G) := crossoverBulkCompactTraceLag (L n x) d
    have hSq : Integrable (fun x ↦ ‖f x‖^2) (ν n) := h.1
    have hI : Integrable f (ν n) := (memLp_two_iff_integrable_sq_norm
      (measurable_crossoverBulkCompactTraceLag (L n) (hL n) d).aestronglyMeasurable).mpr hSq |>.integrable (by norm_num)
    have hR : (l n+1:ℝ)*(∫ x,∑ i,‖L n x i‖^4 ∂ν n)≤B :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (integral_nonneg fun _ ↦
        Finset.sum_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _)) (by positivity)).trans hn.2.2
    refine ⟨hI,(integral_mono hI.norm (hSq.add (integrable_const (1:ℝ))) (fun x ↦ by
      change ‖f x‖≤‖f x‖^2+1
      nlinarith only [sq_nonneg (‖f x‖-1)])).trans ?_⟩
    change (∫ x,‖f x‖^2+1 ∂ν n)≤K+1
    rw [integral_add hSq (integrable_const _),integral_const,probReal_univ,one_smul]
    have hSecond : (∫ x,‖f x‖^2 ∂ν n)≤K := by
      refine h.2.trans ?_
      change 2*(k+1:ℝ)^2*(l n+1:ℝ)*(∫ x,∑ i,‖L n x i‖^4 ∂ν n)≤K
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hR (by positivity)
    linarith only [hSecond]
  · intro j
    refine tendsto_integral_norm_crossoverBulkCompactTraceLag_sub_of_probability ν l L Y hL hY hB hFourth
      (fun n ↦ Int.cast j) ?_
    let C' := (k+1:ℝ)*C
    have hC' : 0≤C' := by unfold C'; positivity
    have hMem' : ∀ᶠ n in atTop,∀ x i,
        ‖ginibreCyclicCoordinateMatrix (Z n x) i‖≤C'*
          ginibreGeometricMemory (finRotate (l n+1)).symm b (fun j ↦ ginibreMatrixOperatorNorm (ζ (x j))) i := by
      filter_upwards [hMem] with n hn x i
      exact (l2_norm_le_rank_mul_ginibreMatrixOperatorNorm _).trans
        ((mul_le_mul_of_nonneg_left (hn x i) (by positivity)).trans_eq (by unfold C'; ring))
    have hLD := tendsto_measureReal_crossoverBulkCompactTraceLag_leftLog_sub
      hT hb hb' hC' l t ht ht₀ hTime hl ζ hF hMom₄₀ Z a hMem' hClosed j
    have hDL := open scoped Matrix.Norms.Operator in
      tendsto_measureReal_crossoverBulkCompactTraceLag_decoded_sub hT (show 0≤1-δ by linarith)
        (show 1-δ<1 by linarith) hb hb' hC q hBulk l t ht ht₀ hTime hl ζ hF hMom₄₀ X hTr hMem
    have hDR (ε : ℝ) (hε : 0<ε) : Tendsto (fun n ↦ (ν n).real {x |
        ε<‖crossoverBulkCompactTraceLag (X n x) (Int.cast j)-crossoverBulkCompactTraceLag (Y n x) (Int.cast j)‖})
        atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono ?_ (measure_ne_top _ _)) (hDL ε hε)
      exact fun x hx ↦ ⟨Int.cast j,hx⟩
    let D₁ (n : ℕ) (x : J[l n]→G) :=
      crossoverBulkCompactTraceLag (L n x) (Int.cast j)-crossoverBulkCompactTraceLag (X n x) (Int.cast j)
    let D₂ (n : ℕ) (x : J[l n]→G) :=
      crossoverBulkCompactTraceLag (X n x) (Int.cast j)-crossoverBulkCompactTraceLag (Y n x) (Int.cast j)
    intro ε hε
    have h := tendsto_measureReal_norm_crossoverSource_linearCombination_gt ν D₁ D₂
      (fun _ ↦ 1) (fun _ ↦ 1) (C:=1) zero_le_one (Eventually.of_forall fun _ ↦ by simp) hLD hDR ε hε
    simpa only [D₁,D₂,one_mul,sub_add_sub_cancel] using h

end NHBandPoisson
