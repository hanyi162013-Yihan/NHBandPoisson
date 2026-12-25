module

public import NHBandPoisson.GinibreFrameQuadraticLawIdentification
public import NHBandPoisson.GinibreFrameTransferDensityMoments
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! The closing likelihood transfers the interval concentration to the
quadratic frame measure in additive coordinates. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

variable {k n : ℕ}
local notation "X" => (Fin n → HermitianMatrixCoordinates (k+1))
local notation "U" => (GinibreHermitianComponent (k+1) → RingIncrements (n+1))

def ginibreFrameTangentDisjointTransferLog (j : ℕ) (x : U) : ℝ :=
  ginibreFrameClosedDisjointTransferLog j (ginibreFrameQuadraticReadout x)

theorem measurable_ginibreFrameTangentDisjointTransferLog (j : ℕ) :
    Measurable (ginibreFrameTangentDisjointTransferLog (k:=k) (n:=n) j) :=
  (measurable_ginibreFrameClosedDisjointTransferLog j).comp measurable_ginibreFrameQuadraticReadout

theorem ginibreLIntegral_mul_le_sq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {f g : Ω → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    (∫⁻ x, f x*g x ∂μ)≤(∫⁻ x, f x^2 ∂μ)^(1/2:ℝ)*(∫⁻ x, g x^2 ∂μ)^(1/2:ℝ) := by
  have hConj : (2:ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
  have htwo (r : ℝ≥0∞) : r^(2:ℝ)=r^(2:ℕ) := ENNReal.rpow_natCast _ 2
  simpa only [Pi.mul_apply,htwo] using
    ENNReal.lintegral_mul_le_Lp_mul_Lq μ hConj hf hg

theorem ginibreOfReal_exp_rpow_half (a : ℝ) :
    (ENNReal.ofReal (Real.exp a))^(1/2:ℝ)=ENNReal.ofReal (Real.exp (a/2)) := by
  calc
    _ = ENNReal.ofReal ((Real.exp a)^(1/2:ℝ)) :=
      ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg _) (by norm_num : (0:ℝ)≤1/2)
    _ = _ := by rw [← Real.exp_mul,show a*(1/2)=a/2 by ring]

theorem exists_lintegral_exp_ginibreFrameQuadraticTransfer_le
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (k : ℕ) :
    ∃ (C : ℝ≥0∞) (A B : ℝ), C≠⊤ ∧ 0<A ∧ 0<B ∧
      ∀ {n : ℕ} {q W : ℝ} (_hq : 0≤q) (_hBulk : q≤1-δ) (_hW : 0<W), (n+1:ℝ)/W≤1 →
        ∀ (j : ℕ) {t : ℝ}, 0≤t →
          let h := (n+1:ℝ)/W
          (∫⁻ x, ENNReal.ofReal (Real.exp (t*ginibreFrameTangentDisjointTransferLog j x))
            ∂ginibreFrameQuadraticTangentMeasure k n q W)≤
              C*ENNReal.ofReal (Real.exp (A*t*j*Real.sqrt h+B*t^2*h)) := by
  obtain ⟨C,hC,hD⟩ := exists_lintegral_pow_ginibreFrameHierarchicalDensity_le hδ hδ' (k+1) 2
  obtain ⟨A,B,hA,hB,hG⟩ := exists_lintegral_exp_ginibreFrameHierarchicalTransfer_le hδ hδ' (k+1)
  refine ⟨C^(1/2:ℝ),A,2*B,ENNReal.rpow_ne_top_of_nonneg (by norm_num) hC,hA,by positivity,?_⟩
  intro n q W hq hBulk hW hh j t ht h
  let hK := (ginibreCyclicComplexRowCovariance_bounds hq hδ hBulk hW n).1
  let μ := ginibreFrameHierarchicalLaw n q W hK (k+1)
  let ν := ginibreFrameQuadraticTangentMeasure k n q W
  let D := ginibreFrameHierarchicalDensity n q W (k+1)
  let F (x : Fin n → HermitianMatrixCoordinates (k+1)) :=
    ENNReal.ofReal (Real.exp (t*ginibreFrameClosedDisjointTransferLog j x))
  have hDmeas : Measurable D := measurable_ginibreFrameHierarchicalDensity q W (k+1)
  have hF : Measurable F := (Real.measurable_exp.comp
    ((measurable_ginibreFrameClosedDisjointTransferLog j).const_mul t)).ennreal_ofReal
  change (∫⁻ x, F (ginibreFrameQuadraticReadout x) ∂ν)≤_
  rw [← lintegral_map hF measurable_ginibreFrameQuadraticReadout,
    map_ginibreFrameQuadraticTangentMeasure_eq_hierarchical hq hδ hδ' hBulk hW,
    lintegral_withDensity_eq_lintegral_mul _ hDmeas hF]
  change (∫⁻ x, D x*F x ∂μ)≤_
  have hF₂ : (∫⁻ x, F x^2 ∂μ)≤
      ENNReal.ofReal (Real.exp (A*(2*t)*j*Real.sqrt h+B*(2*t)^2*h)) := by
    have hSq (x : Fin n → HermitianMatrixCoordinates (k+1)) : F x^2=ENNReal.ofReal
        (Real.exp ((2*t)*ginibreFrameClosedDisjointTransferLog j x)) := by
      unfold F
      rw [← ENNReal.ofReal_pow (Real.exp_nonneg _),← Real.exp_nat_mul]
      norm_num
      congr 2
      ring
    simp only [hSq]
    exact hG hq hBulk hW j (by positivity)
  refine (ginibreLIntegral_mul_le_sq μ hDmeas.aemeasurable hF.aemeasurable).trans
    ((mul_le_mul' (ENNReal.rpow_le_rpow (hD hq hBulk hW hh) (by norm_num))
      (ENNReal.rpow_le_rpow hF₂ (by norm_num))).trans_eq ?_)
  rw [ginibreOfReal_exp_rpow_half]
  congr 3
  ring

theorem ginibreMeasure_ge_of_exp_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {H : Ω → ℝ} (hH : Measurable H) {C : ℝ≥0∞} {a b : ℝ} (hb : 0<b)
    (hM : ∀ {t : ℝ}, 0≤t → (∫⁻ x, ENNReal.ofReal (Real.exp (t*H x)) ∂μ)≤
      C*ENNReal.ofReal (Real.exp (a*t+b*t^2))) {s : ℝ} (hs : 0≤s) :
    μ {x | a+s≤H x}≤C*ENNReal.ofReal (Real.exp (-(s^2/(4*b)))) := by
  let t := s/(2*b)
  have ht : 0≤t := by unfold t; positivity
  let F (x : Ω) := ENNReal.ofReal (Real.exp (t*H x))
  let r := ENNReal.ofReal (Real.exp (t*(a+s)))
  have hF : Measurable F := (Real.measurable_exp.comp (hH.const_mul t)).ennreal_ofReal
  have hr : r≠0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hSub : {x | a+s≤H x}⊆{x | r≤F x} := fun x hx ↦
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx ht))
  refine (measure_mono hSub).trans ((meas_ge_le_lintegral_div hF.aemeasurable hr ENNReal.ofReal_ne_top).trans ?_)
  calc
    _ ≤ (C*ENNReal.ofReal (Real.exp (a*t+b*t^2)))/r := by
      rw [div_eq_mul_inv,div_eq_mul_inv]
      exact mul_le_mul' (hM ht) le_rfl
    _ = _ := by
      unfold r
      rw [div_eq_mul_inv,mul_assoc,← ENNReal.ofReal_inv_of_pos (Real.exp_pos _),
        ← Real.exp_neg,← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
      congr 3
      unfold t
      field_simp
      ring

theorem exists_ginibreFrameQuadraticTransfer_tail
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (k : ℕ) :
    ∃ (C : ℝ≥0∞) (A B : ℝ), C≠⊤ ∧ 0<A ∧ 0<B ∧
      ∀ {n : ℕ} {q W : ℝ} (_hq : 0≤q) (_hBulk : q≤1-δ) (_hW : 0<W), (n+1:ℝ)/W≤1 →
        ∀ (j : ℕ) {s : ℝ}, 0≤s →
          let h := (n+1:ℝ)/W
          ginibreFrameQuadraticTangentMeasure k n q W
            {x | A*j*Real.sqrt h+s≤ginibreFrameTangentDisjointTransferLog j x}≤
              C*ENNReal.ofReal (Real.exp (-(s^2/(B*h)))) := by
  obtain ⟨C,A,B,hC,hA,hB,hExp⟩ := exists_lintegral_exp_ginibreFrameQuadraticTransfer_le hδ hδ' k
  refine ⟨C,A,4*B,hC,hA,by positivity,?_⟩
  intro n q W hq hBulk hW hh j s hs h
  have hb : 0<B*h := by unfold h; positivity
  have h := ginibreMeasure_ge_of_exp_bound (ginibreFrameQuadraticTangentMeasure k n q W)
    (measurable_ginibreFrameTangentDisjointTransferLog j) (C:=C) (a:=A*j*Real.sqrt h) hb
    (fun ht ↦ (hExp hq hBulk hW hh j ht).trans_eq (by congr 3; ring)) hs
  simpa only [mul_assoc] using h

end NHBandPoisson
