module

public import NHBandPoisson.CrossoverSchurPinPhysicalOrbitalBound
public import NHBandPoisson.CrossoverSchurPinTruePartition
public import NHBandPoisson.CrossoverTrueFrameHeightTight
public import NHBandPoisson.CrossoverPositiveFrameActionLimit

/-! Finite-volume tail of the unnormalized true positive Schur pin,
including all physical frames. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set Filter
open scoped ENNReal Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {l : ℕ}
local notation "I" => Fin 2
local notation "M" => Matrix I I ℂ
local notation "U" => ComplexUnitary I
local notation "X" => (GinibreHermitianComponent 2 → RingIncrements (l+1))

def crossoverSchurPinTrueDensity (l W : ℕ) (q : ℝ) (z w v : ℂ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (Real.exp (-crossoverSourcePositiveFiniteCost W !![z,v;0,w] x))
    ∂ginibreFrameNormalizedTrueTangentMeasure 1 l W q

theorem continuous_crossoverSchurPinUpperMarks (z w : ℂ) :
    Continuous (fun v : ℂ ↦ (!![z,v;0,w]:M)) := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> first | exact continuous_const | exact continuous_id

theorem measurable_crossoverSourcePositiveFiniteWeight (W : ℕ) (hW : 0<W) :
    Measurable (fun p : X × M ↦ ENNReal.ofReal (Real.exp (-crossoverSourcePositiveFiniteCost W p.2 p.1))) := by
  have hw : 0<(W:ℝ) := by exact_mod_cast hW
  simp_rw [crossoverSourcePositiveFiniteCost_eq_physical_mean hw]
  exact (measurable_ginibreRingPhysicalSchurCost.div_const _).neg.exp.ennreal_ofReal

theorem measurable_crossoverSchurPinFiniteWeight (l W : ℕ) (hW : 0 < W) (z w : ℂ) :
    Measurable (fun p : ℂ × (GinibreHermitianComponent 2 → RingIncrements (l+1)) ↦
      ENNReal.ofReal (Real.exp (-crossoverSourcePositiveFiniteCost W !![z,p.1;0,w] p.2))) := by
  let f (p : ℂ × (GinibreHermitianComponent 2 → RingIncrements (l+1))) :=
    ENNReal.ofReal (Real.exp (-crossoverSourcePositiveFiniteCost W !![z,p.1;0,w] p.2))
  have h₁ : Measurable (fun p : ℂ × (GinibreHermitianComponent 2 → RingIncrements (l+1)) ↦ (p.2,(!![z,p.1;0,w]:M))) :=
    measurable_snd.prodMk ((continuous_crossoverSchurPinUpperMarks z w).measurable.comp measurable_fst)
  have h : Measurable f := Measurable.comp
    (g:=fun p : (GinibreHermitianComponent 2 → RingIncrements (l+1)) × M ↦
      ENNReal.ofReal (Real.exp (-crossoverSourcePositiveFiniteCost W p.2 p.1)))
    (f:=fun p : ℂ × (GinibreHermitianComponent 2 → RingIncrements (l+1)) ↦ (p.2,(!![z,p.1;0,w]:M)))
    (measurable_crossoverSourcePositiveFiniteWeight W hW) h₁
  exact h

theorem measurable_crossoverSchurPinTrueDensity (l W : ℕ) (hW : 0<W) (q : ℝ) (z w : ℂ) :
    Measurable (crossoverSchurPinTrueDensity l W q z w) := by
  let μ := ginibreFrameNormalizedTrueTangentMeasure 1 l W q
  let _ : IsFiniteMeasure μ := ⟨(ginibreFrameNormalizedTrueTangentMeasure_univ_le_one _ _ _ _).trans_lt ENNReal.one_lt_top⟩
  have h := measurable_crossoverSchurPinFiniteWeight l W hW z w
  exact h.lintegral_prod_right' (ν:=μ)

theorem crossoverSchurPinTrueDensity_le_one (l W : ℕ) (q : ℝ) (z w v : ℂ) :
    crossoverSchurPinTrueDensity l W q z w v ≤ 1 := by
  let μ := ginibreFrameNormalizedTrueTangentMeasure 1 l W q
  calc
    _ ≤ ∫⁻ _x, (1:ℝ≥0∞) ∂μ := lintegral_mono (fun x ↦
      (ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
        (crossoverSourcePositiveFiniteCost_nonneg (Nat.cast_nonneg W) !![z,v;0,w] x)))).trans_eq ENNReal.ofReal_one)
    _ ≤ _ := by rw [lintegral_const,one_mul]; exact ginibreFrameNormalizedTrueTangentMeasure_univ_le_one _ _ _ _

set_option maxHeartbeats 750000 in
theorem setLIntegral_crossoverSchurPinTrueDensity_le (W : ℕ) {q δ : ℝ}
    (hq : 0 ≤ q) (hδ : 0<δ) (hδ' : δ≤1) (hBulk : q≤1-δ) (hW : 0<W) (hL : 3≤l+1)
    (z w : ℂ) (D : Set ℂ) {B : ℝ} (hB : 0<B) :
    let μ := ginibreFrameNormalizedTrueTangentMeasure 1 l W q
    let E := {x : X | ∃ i, B < ‖ginibreFramePhysicalPrefix x i‖}
    (∫⁻ v in D, crossoverSchurPinTrueDensity l W q z w v) ≤
      (∫⁻ v : ℂ in D, ENNReal.ofReal (Real.exp (-((B^2)⁻¹*‖v‖^2)))) +
      ENNReal.ofReal Real.pi * (μ E + ∫⁻ x, ENNReal.ofReal
        (Real.exp (crossoverPositivePhysicalFrameAction x/(2*(l+1:ℝ)))-1) ∂μ) := by
  intro μ E
  let _ : IsFiniteMeasure μ := ⟨(ginibreFrameNormalizedTrueTangentMeasure_univ_le_one _ _ _ _).trans_lt ENNReal.one_lt_top⟩
  let ν := (volume : Measure ℂ).restrict D
  let H (p : (U × ℂ) × X) := ENNReal.ofReal (Real.exp (-crossoverSourcePositiveFiniteCost W
    (crossoverSchurPinRotatedSource p.1.1 z w p.1.2) p.2))
  let G (x : X) := ∫⁻ u : U, ∫⁻ v, H ((u,v),x) ∂ν ∂complexUnitaryHaar I
  let A (x : X) := crossoverPositivePhysicalFrameAction x/(2*(l+1:ℝ))
  let a (x : X) := ENNReal.ofReal (Real.exp (A x)-1)
  let K := ∫⁻ v : ℂ, ENNReal.ofReal (Real.exp (-((B^2)⁻¹*‖v‖^2))) ∂ν
  have hw : 0<(W:ℝ) := by exact_mod_cast hW
  have hR : Measurable (fun p : (U × ℂ) × X ↦ (p.2,crossoverSchurPinRotatedSource p.1.1 z w p.1.2)) :=
    measurable_snd.prodMk ((continuous_crossoverSchurPinRotatedSource z w).measurable.comp measurable_fst)
  have hH : Measurable H := Measurable.comp (g:=fun p : X × M ↦
    ENNReal.ofReal (Real.exp (-crossoverSourcePositiveFiniteCost W p.2 p.1)))
    (f:=fun p : (U × ℂ) × X ↦ (p.2,crossoverSchurPinRotatedSource p.1.1 z w p.1.2))
    (measurable_crossoverSourcePositiveFiniteWeight W hW) hR
  have hEq : (∫⁻ v in D, crossoverSchurPinTrueDensity l W q z w v) = ∫⁻ x, G x ∂μ :=
    lintegral_eq_common_unitary_average (complexUnitaryHaar I) ν μ
      (fun p : ℂ × X ↦ ENNReal.ofReal (Real.exp (-crossoverSourcePositiveFiniteCost W !![z,p.1;0,w] p.2)))
      H hH (fun u v ↦ lintegral_crossoverSourcePositiveFiniteCost_unitary (k:=1) W hq hδ hδ' hBulk hW hL u !![z,v;0,w])
  have hE : MeasurableSet E := by
    change MeasurableSet {x : X | ∃ i, B < ‖ginibreFramePhysicalPrefix x i‖}
    simp only [ofPred_exists]
    exact MeasurableSet.iUnion (fun i ↦ measurableSet_lt measurable_const (measurable_ginibreFramePhysicalPrefix i).norm)
  have hGood (x : X) (hx : x∉E) : G x ≤ K := by
    have h (i) : ‖ginibreFramePhysicalPrefix x i‖ ≤ B := le_of_not_gt fun h' ↦ hx ⟨i,h'⟩
    calc
      _ ≤ ∫⁻ _u : U, K ∂complexUnitaryHaar I := by
        apply lintegral_mono
        intro u
        exact lintegral_mono (fun v ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg
          (crossoverSourcePositiveFiniteCost_rotatedSource_lower_height hw hB x h u z w v))))
      _ = K := by rw [lintegral_const,measure_univ,mul_one]
  have hAll x : G x ≤ ENNReal.ofReal Real.pi * (1+a x) := by
    have hn : 1 ≤ Real.exp (A x) := Real.one_le_exp (div_nonneg (crossoverPositivePhysicalFrameAction_nonneg x) (by positivity))
    calc
      _ ≤ ∫⁻ u : U, (∫⁻ v : ℂ, H ((u,v),x)) ∂complexUnitaryHaar I :=
        lintegral_mono (fun u ↦ lintegral_mono' Measure.restrict_le_self (fun _ ↦ le_rfl))
      _ ≤ _ := (lintegral_haar_pin_crossoverSourcePositiveFiniteCost hw x z w).trans_eq (by
        rw [ENNReal.ofReal_mul Real.pi_pos.le,← ENNReal.ofReal_one,← ENNReal.ofReal_add zero_le_one (sub_nonneg.mpr hn)]
        congr 2
        change _ = 1+(Real.exp (A x)-1)
        ring)
  rw [hEq,← lintegral_add_compl G hE,add_comm]
  apply add_le_add
  · calc
      _ ≤ ∫⁻ _x in Eᶜ, K ∂μ := lintegral_mono_ae (ae_restrict_mem hE.compl |>.mono (fun x hx ↦ hGood x hx))
      _ ≤ K := by
        rw [lintegral_const,Measure.restrict_apply_univ]
        exact (mul_le_mul' le_rfl ((measure_mono (subset_univ _)).trans
          (ginibreFrameNormalizedTrueTangentMeasure_univ_le_one _ _ _ _))).trans_eq (mul_one _)
  · refine (lintegral_mono (μ:=μ.restrict E) hAll).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_left measurable_const,lintegral_const,one_mul,Measure.restrict_apply_univ]
    exact mul_le_mul' le_rfl (add_le_add le_rfl (lintegral_mono' (f:=a) Measure.restrict_le_self fun _ ↦ le_rfl))

end NHBandPoisson
