module

public import NHBandPoisson.SchurFlagFrameCoercivity

/-! The local Jensen gap controls the absolute log determinant of the
three-point mass in relative coordinates, including on defective edges. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators ComplexOrder

namespace NHBandPoisson

variable {I J : Type*} [Fintype I] [DecidableEq I]
local notation "M" => Matrix I I ℂ
local notation "c" => schurScalarCoercivityConstant

theorem abs_log_det_re_le_rank_add_frameMassLogSpectralCost (A : M) (hA : A.PosDef) :
    |Real.log A.det.re| ≤ (Fintype.card I:ℝ)+frameMassLogSpectralCost A hA := by
  let s (j : I) := Real.log (hA.isHermitian.eigenvalues j)
  have hDet : A.det.re = ∏ j, hA.isHermitian.eigenvalues j := by
    rw [hA.isHermitian.det_eq_prod_eigenvalues]
    change (∏ j, ((hA.isHermitian.eigenvalues j:ℝ):ℂ)).re = _
    rw [← Complex.ofReal_prod,Complex.ofReal_re]
  have hSite (j : I) : |s j| ≤ 1+min ((s j)^2) |s j| := by
    by_cases h : |s j|≤1
    · exact h.trans (le_add_of_nonneg_right (le_min (sq_nonneg _) (abs_nonneg _)))
    · have hSq : |s j| ≤ (s j)^2 := by
        rw [← sq_abs (s j),pow_two]
        exact le_mul_of_one_le_right (abs_nonneg _) (le_of_not_ge h)
      rw [min_eq_right hSq]
      exact le_add_of_nonneg_left zero_le_one
  rw [hDet,Real.log_prod (fun i _ ↦ (hA.eigenvalues_pos i).ne')]
  calc
    |∑ j, s j| ≤ ∑ j, |s j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, (1+min ((s j)^2) |s j|) := Finset.sum_le_sum fun j _ ↦ hSite j
    _ = _ := by simp [frameMassLogSpectralCost,s,Finset.sum_add_distrib]

def crossoverSourcePositiveLocalVolume (e : Equiv.Perm J) (H : J → Mˣ) (i : J) : ℝ :=
  (Real.log (frameMassGram (frameMassIncrement e H (e.symm i))⁻¹).det.re+
    Real.log (frameMassGram (frameMassIncrement e H i)).det.re)/3

def crossoverSourcePositiveLocalGap (e : Equiv.Perm J) (H : J → Mˣ) (i : J) : ℝ :=
  Real.log (frameMassIncrementAverage e H i).det.re-crossoverSourcePositiveLocalVolume e H i

theorem crossoverSourcePositiveLocalGap_nonneg (e : Equiv.Perm J) (H : J → Mˣ) (i : J) :
    0 ≤ crossoverSourcePositiveLocalGap e H i := by
  let A := frameMassGram (frameMassIncrement e H (e.symm i))⁻¹
  let B := frameMassGram (frameMassIncrement e H i)
  have hA : A.PosDef := frameMassGram_posDef _
  have hB : B.PosDef := frameMassGram_posDef _
  have h := frameMassLocalJensenGap_lower A B hA hB
  exact (mul_nonneg (half_pos schurScalarCoercivityConstant_pos).le
    (add_nonneg (Finset.sum_nonneg fun _ _ ↦ le_min (sq_nonneg _) (abs_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ le_min (sq_nonneg _) (abs_nonneg _)))).trans h

theorem abs_log_det_re_frameMassIncrementAverage_le_localGap (e : Equiv.Perm J) (H : J → Mˣ) (i : J) :
    |Real.log (frameMassIncrementAverage e H i).det.re| ≤
      2*(Fintype.card I:ℝ)/3+(1+2/(3*c))*crossoverSourcePositiveLocalGap e H i := by
  let A := frameMassGram (frameMassIncrement e H (e.symm i))⁻¹
  let B := frameMassGram (frameMassIncrement e H i)
  let v := crossoverSourcePositiveLocalVolume e H i
  let J₀ := crossoverSourcePositiveLocalGap e H i
  let G := Real.log (frameMassIncrementAverage e H i).det.re
  have hA : A.PosDef := frameMassGram_posDef _
  have hB : B.PosDef := frameMassGram_posDef _
  have hSum := frameMassLocalJensenGap_lower A B hA hB
  let s := frameMassLogSpectralCost A hA+frameMassLogSpectralCost B hB
  change (c/2)*s ≤ J₀ at hSum
  have hc : 0<c := schurScalarCoercivityConstant_pos
  have hJ : 0≤J₀ := crossoverSourcePositiveLocalGap_nonneg e H i
  have hS : s ≤ 2/c*J₀ := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hc]
    linarith only [hSum]
  have hv : |v| ≤ (2*(Fintype.card I:ℝ)+s)/3 := by
    change |(Real.log A.det.re+Real.log B.det.re)/3| ≤ _
    rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤3)]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    have h := (abs_add_le _ _).trans (add_le_add
      (abs_log_det_re_le_rank_add_frameMassLogSpectralCost A hA)
      (abs_log_det_re_le_rank_add_frameMassLogSpectralCost B hB))
    exact h.trans_eq (by unfold s; ring)
  change |G| ≤ _+_*J₀
  have hG : G=J₀+v := (sub_add_cancel G v).symm
  rw [hG]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg hJ]
  have h := hv.trans (div_le_div_of_nonneg_right (add_le_add le_rfl hS) (by norm_num))
  calc
    _ ≤ J₀+(2*(Fintype.card I:ℝ)+2/c*J₀)/3 := add_le_add_right h _
    _ = _ := by field_simp; ring

end NHBandPoisson
