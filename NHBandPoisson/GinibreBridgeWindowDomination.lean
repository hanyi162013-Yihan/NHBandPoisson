module

public import NHBandPoisson.GinibreNormalizedBridge
public import NHBandPoisson.GinibreBridgeKernelMaximum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Short-time diagonal estimates give a uniform window bound for the closed unitary bridge. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal BigOperators

namespace NHBandPoisson

theorem ginibreBridgePeakRatio_le {q c C r t fR fT : ℝ}
    (hq : 0≤q) (hc : 0<c) (hC : 0≤C) (hr : 0<r) (ht : 0<t)
    (hWindow : t≤3*r) (_hF : 0≤fR) (hUpper : fR≤C/r^q) (hLower : c/t^q≤fT) :
    fR/fT≤(C/c)*3^q := by
  have hRt : 0<r^q := Real.rpow_pos_of_pos hr _
  have hTt : 0<t^q := Real.rpow_pos_of_pos ht _
  have hPos : 0<c/t^q := div_pos hc hTt
  have hFpos : 0<fT := hPos.trans_le hLower
  have hThree : t/r≤3 := (div_le_iff₀ hr).mpr hWindow
  calc
    _ ≤ (C/r^q)/fT := div_le_div_of_nonneg_right hUpper hFpos.le
    _ ≤ (C/r^q)/(c/t^q) := div_le_div_of_nonneg_left (div_nonneg hC hRt.le) hPos hLower
    _ = (C/c)*(t/r)^q := by
      rw [Real.div_rpow ht.le hr.le]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (div_nonneg ht.le hr.le) hThree hq) (div_nonneg hC hc.le)

theorem lintegral_ginibreNormalizedUnitaryBridge_prefix_le_of_peak
    (k : ℕ) (p : ℝ → ComplexUnitary (Fin k) → ℝ≥0∞)
    (hMeas : ∀ t : ℝ, Measurable (p t))
    (hSG : ginibreKernelConvolutionSemigroup (complexUnitaryHaar (Fin k)) p)
    (hSym : ∀ t>0, ∀ a, p t a⁻¹=p t a) (hFinite : ∀ t>0, ∀ a, p t a≠⊤)
    {τ q c C : ℝ} (hτ : 0<τ) (hq : 0≤q) (hc : 0<c) (hC : 0≤C) (m n : ℕ)
    (hWindow : ((m+n:ℕ)+1:ℝ)≤3*(n+1:ℝ))
    (hUpper : (p ((n+1:ℝ)*τ) 1).toReal≤C/(((n+1:ℝ)*τ)^q))
    (hLower : c/((((m+n:ℕ)+1:ℝ)*τ)^q)≤(p (((m+n:ℕ)+1:ℝ)*τ) 1).toReal)
    (g : (Fin m → ComplexUnitary (Fin k)) → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ x, g (fun i : Fin m ↦ x (Fin.castSucc (Fin.castAdd n i)))
      ∂ginibreNormalizedClosedBridge (complexUnitaryHaar (Fin k)) p τ (m+n)) ≤
      ENNReal.ofReal ((C/c)*3^q) *
        ∫⁻ x : Fin m → ComplexUnitary (Fin k), g x*∏ i, p τ (x i)
          ∂Measure.pi (fun _ : Fin m ↦ complexUnitaryHaar (Fin k)) := by
  let r := (n+1:ℝ)*τ
  let t := ((m+n:ℕ)+1:ℝ)*τ
  have hr : 0<r := by dsimp [r]; positivity
  have ht : 0<t := by dsimp [t]; positivity
  have hW : t≤3*r := by
    exact (mul_le_mul_of_nonneg_right hWindow hτ.le).trans_eq (by dsimp only [r]; ring)
  have hP : 0<(p t 1).toReal := (div_pos hc (Real.rpow_pos_of_pos ht _)).trans_le hLower
  have hRatio : p r 1 / p t 1≤ENNReal.ofReal ((C/c)*3^q) := by
    have h := ginibreBridgePeakRatio_le hq hc hC hr ht hW ENNReal.toReal_nonneg hUpper hLower
    have he := ENNReal.ofReal_le_ofReal h
    rw [ENNReal.ofReal_div_of_pos hP,ENNReal.ofReal_toReal (hFinite r hr 1),
      ENNReal.ofReal_toReal (hFinite t ht 1)] at he
    exact he
  have hPrefix := lintegral_ginibreNormalizedClosedBridge_prefix_le (complexUnitaryHaar (Fin k))
    p hMeas hSG hτ m n (ginibreUnitaryKernelConvolutionSemigroup_le_at_one k p hMeas hSG hSym hFinite hr) g hg
  exact hPrefix.trans (mul_le_mul_left hRatio _)

end NHBandPoisson
