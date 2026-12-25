module

public import NHBandPoisson.HermitianConeTraceBounds
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! A finite bound for a single relative positive-cone increment. -/

@[expose] public noncomputable section

open Matrix MeasureTheory MeasureTheory.Measure
open scoped ENNReal ComplexOrder BigOperators Matrix.Norms.Elementwise

namespace NHBandPoisson

def hermitianConePairAverage {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℂ) :
    Matrix (Fin k) (Fin k) ℂ := (1/3 : ℂ) • (A + (2 : ℂ) • B)

theorem hermitianConePairAverage_posDef {k : ℕ} {A B : Matrix (Fin k) (Fin k) ℂ}
    (hA : A.PosDef) (hB : B.PosDef) : (hermitianConePairAverage A B).PosDef :=
  (hA.add (hB.smul (Complex.pos_iff.mpr ⟨by norm_num,by norm_num⟩))).smul
    (Complex.pos_iff.mpr ⟨by norm_num,by norm_num⟩)

def hermitianConePairWeight {k : ℕ} (w : ℕ) (A B : Matrix (Fin k) (Fin k) ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal ((A.det.re * B.det.re^2 / (hermitianConePairAverage A B).det.re^3)^w)

theorem measurable_hermitianConePairWeight {k : ℕ} (w : ℕ) :
    Measurable (fun p : Matrix (Fin k) (Fin k) ℂ × Matrix (Fin k) (Fin k) ℂ ↦
      hermitianConePairWeight w p.1 p.2) := by
  let X := Matrix (Fin k) (Fin k) ℂ
  have h (i j : Fin k) : Measurable (fun A : X ↦ A i j) :=
    (measurable_pi_apply j).comp (measurable_pi_apply i)
  have hD : Measurable (fun A : X ↦ A.det.re) :=
    (Complex.continuous_re.comp (continuous_id.matrix_det :
      Continuous (fun A : Matrix (Fin k) (Fin k) ℂ ↦ A.det))).measurable
  have hP : Measurable (fun p : X × X ↦ hermitianConePairAverage p.1 p.2) := by
    apply measurable_pi_iff.mpr
    intro i
    apply measurable_pi_iff.mpr
    intro j
    change Measurable (fun p : X × X ↦ (1/3:ℂ)*(p.1 i j+2*p.2 i j))
    exact (((h i j).comp measurable_fst).add
      (((h i j).comp measurable_snd).const_mul 2)).const_mul (1/3:ℂ)
  have h₁ : Measurable (fun p : X × X ↦ p.1.det.re) := hD.comp measurable_fst
  have h₂ : Measurable (fun p : X × X ↦ p.2.det.re) := hD.comp measurable_snd
  have h₃ : Measurable (fun p : X × X ↦ (hermitianConePairAverage p.1 p.2).det.re) := hD.comp hP
  exact (((h₁.mul (h₂.pow_const 2)).div (h₃.pow_const 3)).pow_const w).ennreal_ofReal

private theorem det_re_hermitianConePairAverage_one {k : ℕ}
    (A : Matrix (Fin k) (Fin k) ℂ) :
    (hermitianConePairAverage 1 A).det.re = (3:ℝ)⁻¹^k * (1+(2:ℂ) • A).det.re := by
  unfold hermitianConePairAverage
  rw [Matrix.det_smul,Fintype.card_fin]
  have h : (1/3 : ℂ)^k = (((3:ℝ)⁻¹)^k : ℝ) := by
    simp [Complex.ofReal_pow,Complex.ofReal_inv,one_div]
  rw [h,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

private theorem hermitianConePairWeight_one_bound {k w : ℕ} (hw : k ≤ 2*w)
    (x : HermitianMatrixCoordinates k) :
    hermitianConeWeight x * hermitianConePairWeight w 1 (hermitianMatrixOfCoordinates x) ≤
      ENNReal.ofReal ((3:ℝ)^(k*(3*w))) *
        ENNReal.ofReal ((1+‖x‖)^(-((w+k:ℕ):ℝ))) := by
  classical
  let A := hermitianMatrixOfCoordinates x
  let a := A.det.re
  let d := (1+(2:ℂ) • A).det.re
  by_cases hp : A.PosDef
  · have ha : 0 < a := (Complex.pos_iff.mp hp.det_pos).1
    have h₀ : 0 < 1+‖x‖ := by positivity
    have hNorm : 1+‖x‖ ≤ d := (add_le_add_right (norm_hermitianMatrixCoordinates_le_trace x hp) 1).trans
      (one_add_trace_le_det_re_one_add_two_smul hp)
    have hd : 0 < d := h₀.trans_le hNorm
    have hda : a ≤ d := det_re_le_det_re_one_add_two_smul hp
    let c : ℝ := 3^(k*(3*w))
    have hc : 0 ≤ c := by positivity
    have hScale : ((3:ℝ)⁻¹^k*d)^(3*w) = c⁻¹*d^(3*w) := by
      rw [mul_pow,← pow_mul,inv_pow]
    have hPow : a^(2*w-k) * a^k = a^(2*w) := by rw [← pow_add,Nat.sub_add_cancel hw]
    have hCancel : d^(2*w-k) * d^(w+k) = d^(3*w) := by
      rw [← pow_add,show 2*w-k+(w+k) = 3*w by omega]
    unfold hermitianConeWeight hermitianConePairWeight
    dsimp only
    rw [ite_eq_left hp,Matrix.det_one,Complex.one_re,one_mul,det_re_hermitianConePairAverage_one,
      div_pow,← pow_mul a,← pow_mul ((3:ℝ)⁻¹^k*d)]
    change ENNReal.ofReal ((a^k)⁻¹) * ENNReal.ofReal (a^(2*w) / ((3:ℝ)⁻¹^k*d)^(3*w)) ≤ _
    rw [hScale,← ENNReal.ofReal_mul (by positivity)]
    have he : (a^k)⁻¹ * (a^(2*w) / (c⁻¹*d^(3*w))) =
        c * (a^(2*w-k) / d^(3*w)) := by
      rw [← hPow]
      have hc₀ : c ≠ 0 := by unfold c; positivity
      field_simp [ha.ne',hd.ne',hc₀]
    rw [he,← ENNReal.ofReal_mul hc]
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ hc
    calc
      _ ≤ d^(2*w-k) / d^(3*w) := div_le_div_of_nonneg_right
        (pow_le_pow_left₀ ha.le hda _) (by positivity)
      _ = (d^(w+k))⁻¹ := by
        rw [← hCancel,div_eq_mul_inv,_root_.mul_inv_rev]
        rw [mul_left_comm,mul_inv_cancel₀ (pow_ne_zero _ hd.ne'),mul_one]
      _ ≤ ((1+‖x‖)^(w+k))⁻¹ :=
        (inv_le_inv₀ (by positivity : 0 < d^(w+k)) (by positivity : 0 < (1+‖x‖)^(w+k))).mpr
          (pow_le_pow_left₀ h₀.le hNorm _)
      _ = (1+‖x‖)^(-((w+k:ℕ):ℝ)) := by
        rw [Real.rpow_neg h₀.le,Real.rpow_natCast]
  · have h : hermitianConeWeight x = 0 := by unfold hermitianConeWeight; exact ite_eq_right hp
    rw [h,zero_mul]
    exact zero_le

set_option maxHeartbeats 1000000 in
/-- The increments have finite mass whenever the determinant power dominates
the real dimension of the Hermitian coordinates. -/
theorem lintegral_hermitianConePairWeight_one_ne_top {k w : ℕ} (hw : k ≤ 2*w)
    (hSize : Module.finrank ℝ (HermitianMatrixCoordinates k) < w+k) :
    (∫⁻ x, hermitianConePairWeight w 1 (hermitianMatrixOfCoordinates x) ∂hermitianConeMeasure k) ≠ ⊤ := by
  let X := HermitianMatrixCoordinates k
  let μ : Measure (Fin k → ℝ) := volume
  let ν : Measure (FlagLowerEntry k → ℂ) := volume
  let _ : μ.IsAddHaarMeasure := inferInstanceAs ((volume : Measure (Fin k → ℝ)).IsAddHaarMeasure)
  let _ : ν.IsAddHaarMeasure := inferInstanceAs ((volume : Measure (FlagLowerEntry k → ℂ)).IsAddHaarMeasure)
  let _ : (volume : Measure X).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure μ ν
  let g (x : X) := hermitianConePairWeight w 1 (hermitianMatrixOfCoordinates x)
  let G (x : X) := (1+‖x‖)^(-((w+k:ℕ):ℝ))
  let J (x : X) : Matrix (Fin k) (Fin k) ℂ × Matrix (Fin k) (Fin k) ℂ :=
    (1,hermitianMatrixOfCoordinates x)
  have hJ : Measurable J := measurable_const.prodMk (continuous_hermitianMatrixOfCoordinates k).measurable
  let P (p : Matrix (Fin k) (Fin k) ℂ × Matrix (Fin k) (Fin k) ℂ) := hermitianConePairWeight w p.1 p.2
  have hP : Measurable P := measurable_hermitianConePairWeight w
  have hg : Measurable g := by
    change Measurable (P ∘ J)
    exact hP.comp hJ
  have hG : Integrable G (volume : Measure X) :=
    integrable_one_add_norm (μ := (volume : Measure X)) (by exact_mod_cast hSize)
  have hDom : (∫⁻ x, ENNReal.ofReal ((3:ℝ)^(k*(3*w))) * ENNReal.ofReal (G x)) ≠ ⊤ := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hG.lintegral_lt_top.ne
  unfold hermitianConeMeasure
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_hermitianConeWeight k) hg]
  exact ne_top_of_le_ne_top hDom (lintegral_mono (hermitianConePairWeight_one_bound hw))

end NHBandPoisson
