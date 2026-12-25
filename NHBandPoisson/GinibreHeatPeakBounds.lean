module

public import NHBandPoisson.GinibreHeatLocalPositive

/-! The kernel peak has short-time order t to the power minus one
half of the real dimension of the unitary group. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

theorem ginibreHeatAngleReadout_zero (k : ℕ) (t : ℝ) :
    ginibreHeatAngleReadout t (0 : Fin k → ℝ) =
      ginibreUnitarySpectralHeat k t (1 : ComplexUnitary (Fin k)) := by
  have h : ginibreAngleDiagonalUnitary (fun _ : Fin k ↦ (0:AddCircle (2*Real.pi))) =
      (1 : ComplexUnitary (Fin k)) := by
    apply Subtype.ext
    change Matrix.diagonal (fun _ : Fin k ↦
      (AddCircle.toCircle (0:AddCircle (2*Real.pi)):ℂ)) = 1
    simp [AddCircle.toCircle_zero,Matrix.diagonal_one]
  unfold ginibreHeatAngleReadout
  exact congrArg (ginibreUnitarySpectralHeat k t) h

theorem exists_ginibreUnitarySpectralHeatPeak_relative (k : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ t : ℝ, 0<t → t≤1 →
      |ginibreUnitarySpectralHeatPeak k t/ginibreHeatAnglePrefactor k t-1| ≤
      C*Real.exp (-1/(2*t)) := by
  obtain ⟨C,hC,h⟩ := exists_norm_ginibreHeatAngleReadout_relative k
  refine ⟨C,hC,fun t ht ht₁ ↦ ?_⟩
  have hθ (i : Fin k) : |(0 : Fin k → ℝ) i|<ginibreHeatChartRadius k := by
    simpa only [Pi.zero_apply,abs_zero] using ginibreHeatChartRadius_pos k
  have hG : ginibreHeatDiagonalGaussian t (0 : Fin k → ℝ)=1 := by
    simp [ginibreHeatDiagonalGaussian]
  have he := h t (0 : Fin k → ℝ) ht ht₁ hθ
  rw [ginibreHeatAngleReadout_zero,ginibreUnitarySpectralHeat_one t ht,
    ginibreUnitaryWrapSinc_zero,hG,mul_one,Complex.ofReal_one,one_mul,
    ← Complex.ofReal_div,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs] at he
  exact he

theorem exists_ginibreUnitarySpectralHeatPeak_short_time (k : ℕ) :
    ∃ t₀ c C : ℝ, 0<t₀ ∧ 0<c ∧ 0<C ∧ ∀ t : ℝ, 0<t → t≤t₀ →
      c/t^((k:ℝ)^2/2) ≤ ginibreUnitarySpectralHeatPeak k t ∧
      ginibreUnitarySpectralHeatPeak k t ≤ C/t^((k:ℝ)^2/2) := by
  obtain ⟨B,hB,hRel⟩ := exists_ginibreUnitarySpectralHeatPeak_relative k
  let E := ginibreWeylZeroEnergy k
  let Q := ginibreFlatCompactVolumeConstant k
  let e := (k:ℝ)^2/2
  let A := (Q*(2*Real.pi)^e)⁻¹
  let T := min 1 (4*B)⁻¹
  have hA : 0<A := by
    unfold A Q ginibreFlatCompactVolumeConstant
    positivity
  have hT : 0<T := lt_min zero_lt_one (by positivity)
  refine ⟨T,A/2,3/2*A*Real.exp (E/2),hT,by positivity,by positivity,fun t ht htT ↦ ?_⟩
  let L := ginibreUnitarySpectralHeatPeak k t
  let R := ginibreHeatAnglePrefactor k t
  let D := t^e
  have hD : 0<D := Real.rpow_pos_of_pos ht _
  have hR : 0<R := ginibreHeatAnglePrefactor_pos k t ht
  have hBnd : t*(4*B)≤1 := (le_div_iff₀ (show 0<4*B by positivity)).mp
    (by simpa only [one_div] using htT.trans (min_le_right (1:ℝ) (4*B)⁻¹))
  have hErr : B*Real.exp (-1/(2*t))≤1/2 := by
    nlinarith [mul_le_mul_of_nonneg_left (ginibreHeat_exp_small_le t ht) hB.le]
  have h := abs_le.mp ((hRel t ht (htT.trans (min_le_left _ _))).trans hErr)
  have hLow : R/2≤L := by
    have he : (1:ℝ)/2≤L/R := by linarith [h.1]
    have hh := (le_div_iff₀ hR).mp he
    linarith
  have hUp : L≤(3/2)*R := by
    apply (div_le_iff₀ hR).mp
    linarith [h.2]
  have hR' : R=(A/D)*Real.exp (t*E/2) := by
    dsimp only [R,ginibreHeatAnglePrefactor]
    rw [ginibreHeatGaussianPrefactor_eq_haarVolume k t ht,
      Real.mul_rpow (by positivity : 0≤2*Real.pi) ht.le,← mul_assoc, mul_inv]
    rfl
  have hE : 0≤E := Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
  have hLower : 1≤Real.exp (t*E/2) := (Real.one_le_exp_iff).mpr (by positivity)
  have hUpper : Real.exp (t*E/2)≤Real.exp (E/2) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right (htT.trans (min_le_left _ _)) hE]
  constructor
  · refine le_trans ?_ hLow
    rw [hR']
    have he := mul_le_mul_of_nonneg_left hLower (div_nonneg hA.le hD.le)
    linarith [show A/2/D=A/D/2 by ring]
  · refine hUp.trans ?_
    rw [hR']
    have he := mul_le_mul_of_nonneg_left hUpper (div_nonneg hA.le hD.le)
    calc
      _ ≤ (3/2)*((A/D)*Real.exp (E/2)) := mul_le_mul_of_nonneg_left he (by norm_num)
      _ = _ := by change _=(3/2*A*Real.exp (E/2))/D; ring

end NHBandPoisson
