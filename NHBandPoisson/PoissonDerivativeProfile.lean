module

public import NHBandPoisson.PoissonDerivativeFirstMoment

/-! The deterministic step of Lemma 7.1. At a regular eigenvalue all
pinned right vectors determine the same block mass ratios. Applying
Young's inequality with the sum of square-root ratios costs exactly W
when the reciprocal weights are summed over rows. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}

def probeProfileCost (i : Site W n) (v : BandVector W n) :=
  ∑ b, Real.sqrt (blockMass v b / blockMass v i.1)

theorem measurable_probeProfileCost (i : Site W n) : Measurable (probeProfileCost i) :=
  Finset.measurable_fun_sum _ fun b _ ↦
    ((continuous_blockMass b).measurable.div (continuous_blockMass i.1).measurable).sqrt

theorem probeProfileCost_pos (i : Site W n) (u : ℂ) (X : BandMatrix W n) :
    0 < probeProfileCost i (pinnedRowCandidate X u i) := by
  apply Finset.sum_pos' (fun _ _ ↦ Real.sqrt_nonneg _)
  have h := blockMass_pinnedRowCandidate_pos X u i
  exact ⟨i.1,Finset.mem_univ _,Real.sqrt_pos.mpr (div_pos h h)⟩

theorem probeProfileCost_smul (i : Site W n) (v : BandVector W n) {a : ℂ} (ha : a ≠ 0) :
    probeProfileCost i (a • v) = probeProfileCost i v := by
  have he (b : Fin n) : blockMass (a • v) b = ‖a‖^2 * blockMass v b := by
    simp only [blockMass, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]
  unfold probeProfileCost
  simp_rw [he,mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr ha))]

theorem probeProfileCost_common {X : BandMatrix W n} {u : ℂ} (h : (u,X) ∈ boxSpectralRegularSet W n)
    (i j : Site W n) :
    probeProfileCost i (pinnedRowCandidate X u j) = probeProfileCost i (pinnedRowCandidate X u i) := by
  have hm (k : Site W n) := (eval_principalMinor_charpoly_ne_zero_iff X k u).mp (h.2.2 k)
  have hres : pinnedRowResidual X u j = 0 := by
    have hroot : X.charpoly.eval u = 0 := h.2.1
    rw [eval_charpoly_eq_det_neg_shifted,Matrix.det_neg,
      det_shiftedBandMatrix_eq_residual_mul_minor X u j (hm j)] at hroot
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hroot).resolve_left
      (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))).resolve_right (hm j)
  let v := pinnedRowCandidate X u j
  have he : v = v i • pinnedRowCandidate X u i := by
    apply eq_smul_pinnedRowCandidate_of_retainedEquations X u i (hm i)
    intro k _
    unfold v
    rw [shiftedBandMatrix_mulVec_pinnedRowCandidate X u j (hm j),hres]
    simp
  have hne : v i ≠ 0 := by
    intro hi
    have hh := congrFun he j
    rw [hi,zero_smul] at hh
    simp [v] at hh
  exact (congrArg (probeProfileCost i) he).trans (probeProfileCost_smul _ _ hne)

theorem probeProfileCost_inv_sum {X : BandMatrix W n} {u : ℂ}
    (h : (u,X) ∈ boxSpectralRegularSet W n) (j : Site W n) :
    (∑ i, (probeProfileCost i (pinnedRowCandidate X u i))⁻¹) = (W:ℝ) := by
  let v := pinnedRowCandidate X u j
  let t (b : Fin n) := Real.sqrt (blockMass v b)
  let T := ∑ b, t b
  have ht : 0 < T := Finset.sum_pos' (fun b _ ↦ Real.sqrt_nonneg _)
    ⟨j.1,Finset.mem_univ _,Real.sqrt_pos.mpr (blockMass_pinnedRowCandidate_pos X u j)⟩
  have he (i : Site W n) : (probeProfileCost i (pinnedRowCandidate X u i))⁻¹ = t i.1 / T := by
    rw [← probeProfileCost_common h i j,probeProfileCost]
    have hpos (b : Fin n) : 0 ≤ blockMass v b := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    change (∑ b, Real.sqrt (blockMass v b / blockMass v i.1))⁻¹ = _
    simp_rw [fun b ↦ Real.sqrt_div (hpos b),← Finset.sum_div,inv_div]
    rfl
  simp_rw [he]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← Finset.mul_sum,← Finset.sum_div]
  rw [show (∑ b, t b) = T from rfl,div_self ht.ne',mul_one]

theorem probeRootMarks_le_cost {X : BandMatrix W n} {u : ℂ}
    (h : (u,X) ∈ boxSpectralRegularSet W n) (j : Site W n) :
    (∑ i, ENNReal.ofReal (Real.sqrt (poissonOpenMark X u i))) ≤
      (∑ i, probeRowWeight i u X *
        ENNReal.ofReal (probeProfileCost i (pinnedRowCandidate X u i))) + ENNReal.ofReal W := by
  rw [← probeProfileCost_inv_sum h j,ENNReal.ofReal_sum_of_nonneg (fun i _ ↦
    inv_nonneg.mpr (probeProfileCost_pos i u X).le),← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  let a := poissonOpenMark X u i
  let b := probeProfileCost i (pinnedRowCandidate X u i)
  have ha : 0 ≤ a := poissonOpenMark_nonneg _ _ _
  have hb : 0 < b := probeProfileCost_pos _ _ _
  have hw : probeRowWeight i u X = ENNReal.ofReal a :=
    (ENNReal.ofReal_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)).symm
  rw [hw,← ENNReal.ofReal_mul ha,← ENNReal.ofReal_add (mul_nonneg ha hb.le) (inv_nonneg.mpr hb.le)]
  apply ENNReal.ofReal_le_ofReal
  change Real.sqrt a ≤ a * b + b⁻¹
  apply le_of_mul_le_mul_right _ hb
  rw [add_mul,inv_mul_cancel₀ hb.ne']
  nlinarith [sq_nonneg (Real.sqrt a * b - 1),congrArg (fun x ↦ x * b ^ 2) (Real.sq_sqrt ha)]

end NHBandPoisson

