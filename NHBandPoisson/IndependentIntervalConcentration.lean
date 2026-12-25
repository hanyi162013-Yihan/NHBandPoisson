module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Interval concentration is preserved by independent addition.
For a nonnegative independent increment it also bounds the
increase in exceedance probability by the mean increment. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace NHBandPoisson

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X Y : Ω → ℝ} {C : ℝ}

theorem measure_map_add_Ioc_le_of_indepFun
    (hX : Measurable X) (hY : Measurable Y) (hInd : IndepFun X Y μ)
    (hConc : ∀ x ε : ℝ, 0 ≤ ε → μ.map X (Ioc x (x+ε)) ≤ ENNReal.ofReal (C*ε))
    (x : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.map (fun ω ↦ X ω+Y ω) (Ioc x (x+ε)) ≤ ENNReal.ofReal (C*ε) := by
  let P (ω : Ω) := (X ω,Y ω)
  let F (p : ℝ × ℝ) := p.1+p.2
  let S := F ⁻¹' Ioc x (x+ε)
  have hP : Measurable P := hX.prodMk hY
  have hF : Measurable F := measurable_fst.add measurable_snd
  have hS : MeasurableSet S := hF measurableSet_Ioc
  have hMap : μ.map P = (μ.map X).prod (μ.map Y) :=
    hInd.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable
  change μ.map (F ∘ P) (Ioc x (x+ε)) ≤ _
  rw [← Measure.map_map hF hP,hMap,Measure.map_apply hF measurableSet_Ioc,Measure.prod_apply_symm hS]
  have hSection (y : ℝ) : (fun t ↦ (t,y)) ⁻¹' S = Ioc (x-y) (x-y+ε) := by
    ext t
    change (x < t+y ∧ t+y ≤ x+ε) ↔ (x-y < t ∧ t ≤ x-y+ε)
    constructor <;> rintro ⟨h₁,h₂⟩ <;> exact ⟨by linarith,by linarith⟩
  have hProb : IsProbabilityMeasure (μ.map Y) :=
    ⟨by rw [Measure.map_apply hY MeasurableSet.univ,preimage_univ,measure_univ]⟩
  calc
    _ ≤ ∫⁻ _y, ENNReal.ofReal (C*ε) ∂(μ.map Y) :=
      lintegral_mono fun y ↦ hSection y ▸ hConc (x-y) ε hε
    _ = _ := by rw [lintegral_const,measure_univ,mul_one]

theorem measureReal_exceedance_sub_le_of_indepFun
    (hX : Measurable X) (hY : Measurable Y) (hInd : IndepFun X Y μ)
    (hC : 0 ≤ C) (hY₀ : ∀ ω, 0 ≤ Y ω) (hI : Integrable Y μ)
    (hConc : ∀ x ε : ℝ, 0 ≤ ε → μ.map X (Ioc x (x+ε)) ≤ ENNReal.ofReal (C*ε)) (x : ℝ) :
    let A := (μ.map fun ω ↦ X ω+Y ω).real (Ioi x)
    let B := (μ.map X).real (Ioi x)
    0 ≤ A-B ∧ A-B ≤ C*(∫ ω, Y ω ∂μ) := by
  let P (ω : Ω) := (X ω,Y ω)
  let S : Set (ℝ × ℝ) := {p | x < p.1+p.2 ∧ p.1 ≤ x}
  have hP : Measurable P := hX.prodMk hY
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_const (measurable_fst.add measurable_snd)).inter
      (measurableSet_le measurable_fst measurable_const)
  have hMap : μ.map P = (μ.map X).prod (μ.map Y) :=
    hInd.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable
  have hSection (y : ℝ) : (fun t ↦ (t,y)) ⁻¹' S = Ioc (x-y) x := by
    ext t
    change (x < t+y ∧ t ≤ x) ↔ (x-y < t ∧ t ≤ x)
    rw [sub_lt_iff_lt_add]
  have hBound (y : ℝ) : μ.map X (Ioc (x-y) x) ≤ ENNReal.ofReal (C*y) := by
    by_cases hy : 0 ≤ y
    · simpa only [sub_add_cancel] using hConc (x-y) y hy
    · rw [Ioc_eq_empty (by linarith),measure_empty]
      exact zero_le
  have hM : Measurable (fun y : ℝ ↦ ENNReal.ofReal (C*y)) :=
    (measurable_id.const_mul C).ennreal_ofReal
  have hLin : (∫⁻ y, μ.map X (Ioc (x-y) x) ∂(μ.map Y)) ≤
      ENNReal.ofReal (C*(∫ ω, Y ω ∂μ)) := by
    calc
      _ ≤ ∫⁻ y, ENNReal.ofReal (C*y) ∂(μ.map Y) := lintegral_mono hBound
      _ = _ := by
        rw [lintegral_map hM hY,← ofReal_integral_eq_lintegral_ofReal (hI.const_mul C)
          (ae_of_all _ fun ω ↦ mul_nonneg hC (hY₀ ω)),integral_const_mul]
  have hMass : μ.real (P ⁻¹' S) ≤ C*(∫ ω, Y ω ∂μ) := by
    rw [measureReal_def,← Measure.map_apply hP hS,hMap,Measure.prod_apply_symm hS]
    simp_rw [hSection]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hLin).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hC (integral_nonneg hY₀)))
  dsimp only
  have hAdd : Measurable (fun ω ↦ X ω+Y ω) := hX.add hY
  simp only [measureReal_def,Measure.map_apply hX measurableSet_Ioi,Measure.map_apply hAdd measurableSet_Ioi]
  change 0 ≤ μ.real {ω | x < X ω+Y ω}-μ.real {ω | x < X ω} ∧ _
  constructor
  · exact sub_nonneg.mpr (measureReal_mono fun ω h ↦
      (show x < X ω from h).trans_le (le_add_of_nonneg_right (hY₀ ω)))
  · change μ.real {ω | x < X ω+Y ω}-μ.real {ω | x < X ω} ≤ C*(∫ ω, Y ω ∂μ)
    apply sub_le_iff_le_add.mpr
    have hSub : {ω | x < X ω+Y ω} ⊆ {ω | x < X ω} ∪ P ⁻¹' S := by
      intro ω hω
      rcases lt_or_ge x (X ω) with hx | hx
      · exact Or.inl hx
      · exact Or.inr ⟨hω,hx⟩
    have h := (measureReal_mono (μ:=μ) hSub).trans (measureReal_union_le _ _)
    linarith

end NHBandPoisson
